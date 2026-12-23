//! A join's closing in the node (`docs/spec/recursion.md` §4.2, §4.4),
//! natively, held to `verifier_core`'s (`docs/spec/proof.md` §10.3): over
//! `verifier-core`'s synthetic key and a statement whose execution order
//! interleaves its families and zero windows, its roots set to reconcile,
//! each cut's segments walked from the one pass's boundary states as honest
//! leaves list them. `OPEN(1, BASE)` opens their merge to the values
//! `verifier_core` derives, `CLOSE(1, BASE)` extends the claims chain with
//! the claim `close_segments` answers, and each refuses with closing's
//! classes; the merge sink agrees with `merge_segments`; and the takeover's
//! lists and `PASS` keep the node's chains as a parent's link and the
//! journal's segments chain say. Light: no shard is proved.

#[path = "../../verifier-core/tests/common/mod.rs"]
mod common;
mod drivers;

use common::{memory_zeros, vk, ADD, INIT, PIN, POUT, PUB_VARS, ZERO};
use constants::guest_memory::{ADVICE_ORIGIN, RAM_ORIGIN};
use constants::recursion::seal;
use constants::transcript_tags as tags;
use drivers::open::Runner;
use field::{Fp, Fp2};
use gkr_verify::boundary_factors;
use recursion::builder::LANE_BYTES;
use recursion::node::take::{self, Into, Link, Seg, Take};
use recursion::node::{self, Blob, Layout, Node};
use recursion::programs::frame::{initial_node, native_lanes, Context, Record, BASE};
use recursion::programs::open::run::{plan, Blobs};
use recursion::programs::open::Frame;
use recursion::{Fail, Native};
use transcript::{io_digest, Digest, RATE};
use verifier_core::node::closing;
use verifier_core::{
    claim_link, close_segments, derive_global_phase, fam_digest, global_commit_bounded, key_root,
    memory_slots, merge_segments, runs_of, seal as seal_of, segment_link, string_digest,
    walk_positions, BlockClaim, BoundaryState, ClosingInputs, ProgramIdentity, PublicInputs,
    Segment, VerifyError, VerifyingKey, ZERO_DIGEST,
};

// ---------------------------------------------------------------------------
// The synthetic block and its segments
// ---------------------------------------------------------------------------

/// The synthetic key's statement with three add/sub shards and two zero
/// windows, 5 and 9, interleaved with the window shards.
fn interleaved() -> PublicInputs {
    let mut s = common::statement();
    s.shard_counts = vec![3, 1, 2, 1, 1, 0];
    s.windows = vec![5, 9];
    s.order = vec![ADD, ZERO, ADD, INIT, ZERO, PIN, ADD, POUT];
    s.output = vec![7, 7, 7, 1];
    s.memory_commitments = s
        .order
        .iter()
        .map(|&f| match f {
            ADD => memory_zeros(ADD, 20),
            PIN | POUT => memory_zeros(f, PUB_VARS),
            _ => memory_zeros(f, 16),
        })
        .collect();
    s
}

/// `public`'s roots `[2i + 1, 2i + 2]` at position `i`, the last write root
/// set so that they reconcile under `vk`.
fn roots(vk: &VerifyingKey, public: &PublicInputs) -> Vec<[Fp2; 2]> {
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let n = public.order.len();
    let mut roots: Vec<[Fp2; 2]> = (0..n as u64).map(common::root).collect();
    let (w_b, r_b) = boundary_factors(&memory_slots(&glob.memory), vk.entry_pc, &public.boundary);
    let read = roots.iter().fold(r_b, |p, r| p * r[0]);
    let write = roots[..n - 1].iter().fold(w_b, |p, r| p * r[1]);
    roots[n - 1][1] = read * write.inverse().expect("a nonzero product");
    roots
}

/// The boundary states at every position and at the end.
fn states(vk: &VerifyingKey, public: &PublicInputs) -> Vec<BoundaryState> {
    let (_, b) = global_commit_bounded(vk, public, 0, 1);
    b.starts.into_iter().chain([b.end]).collect()
}

/// The segments of `ranges`, as honest leaves list them.
fn segments(vk: &VerifyingKey, public: &PublicInputs, ranges: &[[u32; 2]]) -> Vec<Segment> {
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let states = states(vk, public);
    let roots = roots(vk, public);
    ranges
        .iter()
        .map(|&[a, b]| {
            let start = &states[a as usize];
            let end = walk_positions(&vk.config, public, start, b).expect("a state in the rate");
            let (a_, b_) = (a as usize, b as usize);
            let rs = &roots[a_..b_];
            let holds = |f: u32| public.order[a_..b_].contains(&f);
            Segment {
                identity: vk.identity,
                kt: key_root(vk),
                glob,
                a,
                b,
                g_a: start.global,
                g_b: end.global,
                w_a: start.seal,
                w_b: end.seal,
                read: rs.iter().fold(Fp2::ONE, |p, r| p * r[0]),
                write: rs.iter().fold(Fp2::ONE, |p, r| p * r[1]),
                input: holds(PIN).then(|| string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
                output: holds(POUT)
                    .then(|| string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
            }
        })
        .collect()
}

/// The segments of `public` cut into runs of `k`, merged in order.
fn merged(vk: &VerifyingKey, public: &PublicInputs, k: u32) -> Segment {
    let segs = segments(vk, public, &runs_of(public.order.len() as u32, k));
    let (first, rest) = segs.split_first().expect("a segment");
    rest.iter().fold(first.clone(), |s, t| {
        merge_segments(&s, t).expect("honest segments merge")
    })
}

// ---------------------------------------------------------------------------
// The ledger
// ---------------------------------------------------------------------------

fn ledger() -> recursion::builder::Ledger {
    Layout::after(RAM_ORIGIN, 64).ledger
}

fn digest(k: u64) -> Digest {
    core::array::from_fn(|j| Fp::from_u64(1000 * k + j as u64 + 1))
}

/// A record over these blobs, each sealed, an empty one 0.
fn record(phase: u64, node: &[Fp], ctx: [&[Fp]; 2]) -> Record<Fp> {
    let s = |kind, lanes: &[Fp]| match lanes.is_empty() {
        true => ZERO_DIGEST,
        false => seal_of(kind, lanes),
    };
    Record {
        phase: Fp::from_u64(phase),
        node: s(seal::NODE, node),
        ctx: [s(seal::CONTEXT, ctx[0]), s(seal::CONTEXT, ctx[1])],
        batch: ZERO_DIGEST,
    }
}

/// A native back end whose `LEDGER_IN` holds `seal(LEDGER, r)`.
fn ledger_at(r: &Record<Fp>) -> Native {
    let mut n = Native::new(recursion::Tape::default());
    let sigma = seal_of(seal::LEDGER, &r.lanes());
    for (j, &x) in sigma.iter().enumerate() {
        n.poke_lane(ledger().input + LANE_BYTES * j as u32, x);
    }
    n
}

/// One call over `data` at `ADVICE_ORIGIN`.
fn call<T>(n: &mut Native, data: &[Fp], body: impl FnOnce(&mut Native) -> T) -> Result<T, Fail> {
    n.tape_mut().advice = data.iter().flat_map(|x| x.to_u64().to_le_bytes()).collect();
    n.call("test", ADVICE_ORIGIN, body)
}

fn class<T>(r: Result<T, Fail>) -> VerifyError {
    match r {
        Err(f) => f.class,
        Ok(_) => panic!("the call was accepted"),
    }
}

/// The lanes of the blob `which` a call left.
fn left_blob(left: &node::Left<Fp2>, which: Blob) -> Vec<Fp> {
    let (_, lanes) = left
        .blobs
        .iter()
        .find(|(b, _)| *b == which)
        .expect("the call rewrote the blob");
    native_lanes(lanes)
}

/// The node blob of a join at layer 2 admitting `admitted`.
fn join_node(admitted: &[ProgramIdentity]) -> Vec<Fp> {
    initial_node(2, &fam_digest(admitted))
}

/// `ctx1` holding `seg`, not opened.
fn holding(seg: &Segment) -> Vec<Fp> {
    let lanes = Context::holding(
        Fp2::from(Fp::from_u64(BASE)),
        Fp2::ZERO,
        Seg::of_segment(seg),
    )
    .lanes();
    native_lanes(&lanes)
}

/// `OPEN(1, BASE)` of `seg`'s block from `inputs` in a join admitting
/// `admitted`: the runner after `OPEN_END`, or the refusal.
fn open(
    vk: &VerifyingKey,
    inputs: &ClosingInputs,
    seg: &Segment,
    admitted: &[ProgramIdentity],
) -> Result<Runner, Fail> {
    let node = join_node(admitted);
    let ctx = holding(seg);
    let r = record(constants::recursion::phase::IDLE, &node, [&[], &ctx]);
    let frame = Frame {
        ledger: ledger(),
        ctx: 1,
    };
    let mut runner = Runner::new(
        frame,
        r,
        Blobs {
            node,
            ctx,
            ..Blobs::default()
        },
    );
    let steps = plan(vk, inputs, admitted, BASE, 0).expect("the header lays out");
    runner.run(&steps)?;
    Ok(runner)
}

/// `CLOSE(1, BASE)` after `runner` opened `ctx1`: the node blob it left, or
/// the refusal. `h_start` where the node has no claim yet.
fn close(runner: &mut Runner, h_start: Option<Digest>) -> Result<Node<Fp>, Fail> {
    let mut data = runner.record.lanes();
    data.extend_from_slice(&runner.blobs.ctx);
    data.extend_from_slice(&runner.blobs.node);
    if let Some(h) = h_start {
        data.extend_from_slice(&h);
    }
    let first = h_start.is_some();
    let l = ledger();
    let left = call(&mut runner.native, &data, |b| node::close(b, &l, first))?;
    Ok(Node::from_lanes(&left_blob(&left, Blob::Node)))
}

fn admitted() -> Vec<ProgramIdentity> {
    vec![ProgramIdentity(digest(7)), ProgramIdentity(digest(8))]
}

// ---------------------------------------------------------------------------
// OPEN and CLOSE
// ---------------------------------------------------------------------------

/// **`OPEN(1, BASE)` opens a block's merged segment to what `verifier_core`
/// derives, and `CLOSE(1, BASE)` chains the claim `close_segments` answers**:
/// at every cut into runs of `K` from 1 to 8, the context holds the key's
/// identity and root, `g_0` and `w_n` the one pass's ends, `n`, `io`, the
/// statement's `glob` and the boundary's factors; and the claim extends the
/// chain from the advice's `h_start` as the node's first, then from its
/// `h_end` as its next.
#[test]
fn open_and_close_a_base_block_as_close_segments_does() {
    let vk = vk();
    let public = interleaved();
    let inputs = ClosingInputs::of(&public);
    let glob = derive_global_phase(&vk, &public, 0).expect("the statement is the key's");
    let states = states(&vk, &public);
    let n = public.order.len();
    let (w_b, r_b) = boundary_factors(&memory_slots(&glob.memory), vk.entry_pc, &public.boundary);
    let d2 = |d: &Digest| d.map(Fp2::from);
    for k in 1..=8 {
        let seg = merged(&vk, &public, k);
        let (claim, _) = close_segments(&admitted(), &vk, &inputs, std::slice::from_ref(&seg))
            .expect("an honest block closes");
        let mut runner = open(&vk, &inputs, &seg, &admitted()).expect("OPEN accepts");
        let ctx = Context::from_lanes(&runner.blobs.ctx);
        assert_eq!(ctx.opened, Fp2::ONE, "K = {k}: opened");
        assert_eq!(ctx.identity, d2(&vk.identity.0), "identity");
        assert_eq!(ctx.kt, d2(&key_root(&vk)), "kt");
        assert_eq!(ctx.n, Fp2::from(Fp::from_u64(n as u64)), "n");
        assert_eq!(ctx.w_n, d2(&states[n].seal), "w_n");
        assert_eq!(
            ctx.g_0[0],
            Fp2::from(Fp::from_u64(states[0].global.at.into()))
        );
        assert_eq!(
            ctx.g_0[1..].to_vec(),
            states[0].global.lanes.map(Fp2::from).to_vec()
        );
        assert_eq!(ctx.io, d2(&io_digest(&public.input, &public.output)), "io");
        let want: Vec<Fp2> = glob.memory.iter().copied().chain([glob.digest]).collect();
        assert_eq!(ctx.glob.to_vec(), want, "glob");
        assert_eq!(ctx.factors, [w_b, r_b], "factors");

        let h = digest(k.into());
        let node = close(&mut runner, Some(h)).expect("CLOSE accepts the first claim");
        assert_eq!(node.h_start, h, "h_start the advice's");
        assert_eq!(node.h_end, claim_link(&h, &claim), "h_end chained");
        assert_eq!(node.nblocks, Fp::ONE);
        assert_eq!(node.items, Fp::ONE);
    }

    // As the node's next claim, from its h_end.
    let seg = merged(&vk, &public, 3);
    let (claim, _) = close_segments(&admitted(), &vk, &inputs, std::slice::from_ref(&seg)).unwrap();
    let mut runner = open(&vk, &inputs, &seg, &admitted()).unwrap();
    let mut node = Node::from_lanes(&runner.blobs.node);
    node.nblocks = Fp::from_u64(4);
    node.h_start = digest(1);
    node.h_end = digest(2);
    runner.blobs.node = node.lanes();
    let r = record(
        constants::recursion::phase::IDLE,
        &runner.blobs.node,
        [&[], &runner.blobs.ctx],
    );
    runner.record = r;
    runner.native = ledger_at(&r);
    let next = close(&mut runner, None).expect("CLOSE accepts the next claim");
    assert_eq!(next.h_start, digest(1));
    assert_eq!(next.h_end, claim_link(&digest(2), &claim));
    assert_eq!(next.nblocks, Fp::from_u64(5));
}

/// **`OPEN(1, BASE)` calls only programs the join's table holds, `ADMIT` at
/// the one position its family count fixes** (`docs/spec/recursion.md`
/// §6.4): each step of a base block's walk named as the native run names it,
/// at the positions its walk blob carries, is among the closing programs of
/// its config; and `ADMIT` runs at `admit_position(m)`, the table's only
/// `ADMIT` of the config.
#[test]
fn open_calls_only_the_join_s_programs_admit_at_its_one_position() {
    use recursion::programs::open::run::{positions, Step};
    use recursion::programs::open::{admit_position, setup_aligned, Circuit};
    use recursion::table::{closing_programs, names};

    let vk = vk();
    let public = interleaved();
    let inputs = ClosingInputs::of(&public);
    let pairs = vk.config.families.clone();
    let m = pairs.len();
    for &(f, h) in &pairs {
        let c = constraints::family_circuit(f, h.trailing_zeros()).expect("registered");
        assert!(
            setup_aligned(&Circuit::of(&c)),
            "({f}, {h}) moves the sponge by 2"
        );
    }
    let held: std::collections::BTreeSet<String> = closing_programs(&pairs, &[(BASE, m)])
        .expect("the closing programs emit")
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    let admits: Vec<&String> = held.iter().filter(|n| n.starts_with("ADMIT")).collect();
    assert_eq!(admits.len(), 1, "one ADMIT a config: {admits:?}");

    let seg = merged(&vk, &public, 3);
    let node = join_node(&admitted());
    let ctx = holding(&seg);
    let r = record(constants::recursion::phase::IDLE, &node, [&[], &ctx]);
    let frame = Frame {
        ledger: ledger(),
        ctx: 1,
    };
    let mut runner = Runner::new(
        frame,
        r,
        Blobs {
            node,
            ctx,
            ..Blobs::default()
        },
    );
    let steps = plan(&vk, &inputs, &admitted(), BASE, 0).expect("the header lays out");
    for step in &steps {
        let name = step.program(1, positions(&runner.blobs.walk));
        assert!(held.contains(&name), "{name} is in the join's table");
        if matches!(step, Step::Admit { .. }) {
            assert_eq!(
                name,
                names::admit(BASE, m, admit_position(m)),
                "ADMIT's position"
            );
        }
        runner.step(step).expect("OPEN accepts");
    }
}

/// **`OPEN` and `CLOSE` refuse with closing's classes**: an identity the node
/// admits (`ADMIT`); a merge without the input (C4, at `GLOBAL`); a merge
/// from past position 0 (C3's range); a final cursor
/// from another `z_n` (C3's end cursor); a merge under another `glob` (C3);
/// and `CLOSE`'s first claim where the node has one, or its next where it
/// has none.
#[test]
fn open_and_close_refuse_with_closing_s_classes() {
    let vk = vk();
    let public = interleaved();
    let inputs = ClosingInputs::of(&public);
    let seg = merged(&vk, &public, 2);

    let refused = open(&vk, &inputs, &seg, &[vk.identity])
        .err()
        .expect("admitted");
    assert_eq!(
        refused.class,
        VerifyError::Statement("the identity is an admitted one")
    );

    // A segment without a string is refused at GLOBAL (C4), one from past
    // 0 at CLOSE (C3).
    let stringless = segments(&vk, &public, &[[0, 4]]).remove(0);
    let refused = open(&vk, &inputs, &stringless, &admitted())
        .err()
        .expect("no input");
    assert_eq!(refused.class, closing::INPUT);
    let late = segments(&vk, &public, &[[2, 8]]).remove(0);
    let mut runner = open(&vk, &inputs, &late, &admitted())
        .expect("OPEN reads the header alone, whatever the range");
    assert_eq!(class(close(&mut runner, Some(digest(1)))), closing::RANGE);

    let mut other = inputs.clone();
    other.last_zero_window += 1;
    let mut runner = open(&vk, &other, &seg, &admitted()).expect("OPEN takes z_n as given");
    assert_eq!(
        class(close(&mut runner, Some(digest(1)))),
        closing::END_CURSOR
    );

    let mut moved = seg.clone();
    moved.glob.digest += Fp2::ONE;
    let mut runner = open(&vk, &inputs, &moved, &admitted()).expect("OPEN");
    assert_eq!(class(close(&mut runner, Some(digest(1)))), closing::GLOB);

    // The first-claim variant where the node has one, the next where none.
    let mut runner = open(&vk, &inputs, &seg, &admitted()).unwrap();
    assert!(close(&mut runner, None).is_err(), "no claim yet: first");
}

/// `OPEN(1, BASE)` then `CLOSE(1, BASE)` of `seg`'s block from `inputs`, as
/// the node runs them: the refusal's class, whichever refuses — the plan,
/// which lays the header's walk out, a program of `OPEN`, or `CLOSE` — or
/// `None` where both accept.
fn node_refusal(vk: &VerifyingKey, inputs: &ClosingInputs, seg: &Segment) -> Option<VerifyError> {
    let admitted = admitted();
    if let Err(e) = plan(vk, inputs, &admitted, BASE, 0) {
        return Some(e);
    }
    match open(vk, inputs, seg, &admitted) {
        Err(f) => Some(f.class),
        Ok(mut runner) => close(&mut runner, Some(digest(1))).err().map(|f| f.class),
    }
}

/// **A tampered header is refused as `close_segments` refuses it** (the
/// header's checks, `docs/spec/recursion.md` §4.2 item 1, held to
/// `docs/spec/proof.md` §10.3): an exit status not 0; a count not the
/// segment's walk; a window family's count past its one shard; and the
/// boundary's finals moved —
/// each refused by the node with the class `close_segments` answers, at the
/// plan, a program of `OPEN` or `CLOSE`.
#[test]
fn a_tampered_header_is_refused_as_close_segments_refuses_it() {
    let vk = vk();
    let public = interleaved();
    let honest = ClosingInputs::of(&public);
    let seg = merged(&vk, &public, 2);
    let at = |family: u32| {
        vk.config
            .families
            .iter()
            .position(|&(f, _)| f == family)
            .expect("a config family")
    };
    let tamper = |edit: &dyn Fn(&mut ClosingInputs)| {
        let mut c = honest.clone();
        edit(&mut c);
        c
    };
    let cases: Vec<(&str, ClosingInputs)> = vec![
        ("an exit status of 1", tamper(&|c| c.exit_status = 1)),
        (
            "a count past the walk",
            tamper(&|c| c.shard_counts[at(ADD)] += 1),
        ),
        (
            "a count short of the walk",
            tamper(&|c| c.shard_counts[at(ADD)] -= 1),
        ),
        (
            "INIT_TEARDOWN twice",
            tamper(&|c| c.shard_counts[at(INIT)] += 1),
        ),
        (
            "PUBLIC_OUTPUT twice",
            tamper(&|c| c.shard_counts[at(POUT)] += 1),
        ),
        // No string: the node reads a block's strings only as the digests
        // its segment carries (C4), never the closing inputs' bytes, which
        // `close_segments` alone holds to the segments.
        (
            "a register's final value",
            tamper(&|c| c.boundary.reg_values[4] += 1),
        ),
        (
            "the pc's final timestamp",
            tamper(&|c| c.boundary.pc_ts += 1),
        ),
    ];
    let admitted = admitted();
    assert_eq!(
        node_refusal(&vk, &honest, &seg),
        None,
        "the honest header opens and closes"
    );
    for (what, inputs) in cases {
        let native = close_segments(&admitted, &vk, &inputs, std::slice::from_ref(&seg))
            .err()
            .unwrap_or_else(|| panic!("{what}: close_segments accepts"));
        let node = node_refusal(&vk, &inputs, &seg).unwrap_or_else(|| {
            panic!("{what}: the node accepts, close_segments refuses {native:?}")
        });
        // A program's class is a constant: an exit status, which no program
        // can name, is `NonzeroExit` of any status.
        match (&node, &native) {
            (VerifyError::NonzeroExit { .. }, VerifyError::NonzeroExit { .. }) => {}
            _ => assert_eq!(node, native, "{what}"),
        }
    }
}

// ---------------------------------------------------------------------------
// The merge
// ---------------------------------------------------------------------------

/// **The merge sink is `merge_segments`**: two honest neighbours merge to
/// its merge; segments that do not agree, do not link, or both carry a
/// string are refused with its classes. A link is the next segment's start
/// at the held one's end in each part: its position `a`, its global state's
/// lanes and absorb position, and its cursor's seal.
#[test]
fn the_merge_sink_is_merge_segments() {
    let vk = vk();
    let public = interleaved();
    let segs = segments(&vk, &public, &[[0, 3], [3, 6], [6, 8]]);
    let run = |s: &Segment, t: &Segment| -> Result<Seg<Fp2>, Fail> {
        let (s, t) = (Seg::of_segment(s), Seg::of_segment(t));
        let mut n = Native::new(recursion::Tape::default());
        n.call("merge", ADVICE_ORIGIN, |b| take::merge_segs(b, &s, &t))
    };
    let want = merge_segments(&segs[0], &segs[1]).unwrap();
    assert_eq!(run(&segs[0], &segs[1]).unwrap().segment(), want);
    let all = merge_segments(&want, &segs[2]).unwrap();
    assert_eq!(run(&want, &segs[2]).unwrap().segment(), all);

    let mut other = segs[1].clone();
    other.kt[0] += Fp::ONE;
    assert_eq!(class(run(&segs[0], &other)), closing::AGREE);
    let mut gap = segs[1].clone();
    gap.a += 1;
    assert_eq!(class(run(&segs[0], &gap)), closing::LINK);
    let mut state = segs[1].clone();
    state.g_a.lanes[3] += Fp::ONE;
    assert_eq!(class(run(&segs[0], &state)), closing::LINK);
    let mut position = segs[1].clone();
    position.g_a.at = (position.g_a.at + 1) % 9;
    assert_eq!(class(run(&segs[0], &position)), closing::LINK);
    let mut cursor = segs[1].clone();
    cursor.w_a[0] += Fp::ONE;
    assert_eq!(class(run(&segs[0], &cursor)), closing::LINK);
    let mut twice = segs[1].clone();
    twice.output = segs[2].output;
    let mut with_output = segs[0].clone();
    with_output.output = segs[2].output;
    assert_eq!(class(run(&with_output, &twice)), closing::TWICE);
}

// ---------------------------------------------------------------------------
// The takeover's lists and PASS
// ---------------------------------------------------------------------------

/// A takeover form at its lists over a child's journal values.
fn form(nblocks: u64, h_start: Digest, h_end: Digest, segs: &[Segment]) -> Take<Fp> {
    let chain = segs.iter().fold(ZERO_DIGEST, |g, s| segment_link(&g, s));
    Take {
        stage: Fp::from_u64(take::stage::LISTS),
        layer: Fp::ONE,
        d_in: digest(30),
        d_out: digest(31),
        claim: digest(32),
        nblocks: Fp::from_u64(nblocks),
        h_start,
        h_end,
        nsegs: Fp::from_u64(segs.len() as u64),
        segs: chain,
        linked: Fp::ZERO,
        taken: Fp::ZERO,
        chain: ZERO_DIGEST,
    }
}

/// A ledger at `IDLE` with the form in `ctx0`, `ctx1` and the node blob.
struct Lists {
    native: Native,
    record: Record<Fp>,
    form: Vec<Fp>,
    ctx1: Vec<Fp>,
    node: Vec<Fp>,
}

impl Lists {
    fn new(form: &Take<Fp>, node: Vec<Fp>) -> Lists {
        let form = form.lanes();
        let record = record(constants::recursion::phase::IDLE, &node, [&form, &[]]);
        Lists {
            native: ledger_at(&record),
            record,
            form,
            ctx1: Vec::new(),
            node,
        }
    }

    /// A program over `R`, the form, then `rest`; its record, form, `ctx1`
    /// and node kept where it rewrote them.
    fn run(
        &mut self,
        rest: &[Fp],
        body: impl FnOnce(&mut Native) -> node::Left<Fp2>,
    ) -> Result<(), Fail> {
        let mut data = self.record.lanes();
        data.extend_from_slice(&self.form);
        data.extend_from_slice(rest);
        let left = call(&mut self.native, &data, body)?;
        let l = ledger();
        for j in 0..RATE as u32 {
            let x = self.native.peek_lane(l.output + LANE_BYTES * j);
            self.native
                .poke_lane(l.input + LANE_BYTES * j, Fp::from_u64(x));
        }
        self.record = left.record.map(|v| v.c0);
        for (blob, lanes) in &left.blobs {
            let lanes = native_lanes(lanes);
            match blob {
                Blob::Ctx(0) => self.form = lanes,
                Blob::Ctx(1) => self.ctx1 = lanes,
                Blob::Node => self.node = lanes,
                _ => {}
            }
        }
        Ok(())
    }

    fn claims(&mut self, link: Link) -> Result<(), Fail> {
        let node = self.node.clone();
        let l = ledger();
        self.run(&node, |b| take::claims(b, &l, link))
    }

    fn segment(&mut self, into: Into, seg: &Segment) -> Result<(), Fail> {
        let mut rest = match into {
            Into::Segs => self.node.clone(),
            Into::First => Vec::new(),
            Into::Next => self.ctx1.clone(),
        };
        rest.extend(seg.lanes());
        let l = ledger();
        self.run(&rest, |b| take::segments(b, &l, into))
    }

    fn end(&mut self) -> Result<(), Fail> {
        let l = ledger();
        self.run(&[], |b| take::take_end(b, &l))
    }

    fn node(&self) -> Node<Fp> {
        Node::from_lanes(&self.node)
    }
}

/// **The takeover's lists keep the node's chains**: a child's link becomes
/// the node's first claims, or continues them where its `h_start` is the
/// node's `h_end`; its segments, each extending the form's chain, sink into
/// `segs`, begin `ctx1` or extend it by the merge; and `TAKE_END` holds them
/// to the journal's count and chain. `PASS` appends `ctx1`'s merge to
/// `segs`. Each out of its order is refused.
#[test]
fn the_takeover_s_lists_keep_the_node_s_chains() {
    let vk = vk();
    let public = interleaved();
    let segs = segments(&vk, &public, &[[0, 3], [3, 6], [6, 8]]);
    let admitted = admitted();

    // A child of three claims and one open segment, then the next child,
    // whose segment continues the block ctx1 holds.
    let (h0, h1, h2) = (digest(40), digest(41), digest(42));
    let mut lists = Lists::new(&form(3, h0, h1, &segs[..1]), join_node(&admitted));
    lists
        .segment(Into::First, &segs[0])
        .expect("a segment begins ctx1");
    lists.claims(Link::First).expect("the node's first claims");
    assert!(lists.claims(Link::None).is_err(), "a link taken once");
    lists.end().expect("the lists are the journal's");
    let node = lists.node();
    assert_eq!((node.h_start, node.h_end), (h0, h1));
    assert_eq!(node.nblocks, Fp::from_u64(3));

    let mut next = Lists::new(&form(2, h1, h2, &segs[1..2]), lists.node.clone());
    next.record.ctx[1] = lists.record.ctx[1];
    next.native = ledger_at(&next.record);
    next.ctx1 = lists.ctx1.clone();
    next.segment(Into::Next, &segs[1])
        .expect("the merge extends ctx1");
    next.claims(Link::Next).expect("the next claims link");
    next.end().expect("the lists are the journal's");
    let node = next.node();
    assert_eq!((node.h_start, node.h_end), (h0, h2));
    assert_eq!(node.nblocks, Fp::from_u64(5));
    let held = Context::from_lanes(&next.ctx1);
    assert_eq!(
        held.seg.segment(),
        merge_segments(&segs[0], &segs[1]).unwrap()
    );

    // PASS: ctx1's merge into segs.
    let mut data = next.record.lanes();
    data.extend_from_slice(&next.ctx1);
    data.extend_from_slice(&next.node);
    let l = ledger();
    let left = call(&mut next.native, &data, |b| take::pass(b, &l)).expect("PASS");
    let node = Node::from_lanes(&left_blob(&left, Blob::Node));
    let merge = merge_segments(&segs[0], &segs[1]).unwrap();
    assert_eq!(node.segs, segment_link(&ZERO_DIGEST, &merge));
    assert_eq!(node.nsegs, Fp::ONE);

    // A link that does not continue the node's chain; segments not the
    // journal's; a link of a child with claims taken as none.
    let mut broken = Lists::new(&form(2, h0, h1, &[]), next.node.clone());
    assert_eq!(class(broken.claims(Link::Next)), take::CLAIMS_LINK);
    let mut none = Lists::new(&form(2, h1, h2, &[]), next.node.clone());
    assert!(none.claims(Link::None).is_err());
    let mut short = Lists::new(
        &form(0, ZERO_DIGEST, ZERO_DIGEST, &segs[..2]),
        join_node(&admitted),
    );
    short.claims(Link::None).unwrap();
    short.segment(Into::Segs, &segs[0]).unwrap();
    assert_eq!(class(short.end()), take::SEGMENTS_COUNT);
    let mut other = Lists::new(
        &form(0, ZERO_DIGEST, ZERO_DIGEST, &segs[..1]),
        join_node(&admitted),
    );
    other.claims(Link::None).unwrap();
    other.segment(Into::Segs, &segs[1]).unwrap();
    assert_eq!(class(other.end()), take::SEGMENTS_CHAIN);

    let _ = BlockClaim {
        identity: vk.identity,
        io: io_digest(&public.input, &public.output),
    };
}

// ---------------------------------------------------------------------------
// TAKE
// ---------------------------------------------------------------------------

/// The words of `bytes`, four bytes each, little-endian.
fn words(bytes: &[u8]) -> Vec<Fp> {
    bytes
        .chunks(4)
        .map(|c| Fp::from_u64(u32::from_le_bytes(c.try_into().unwrap()).into()))
        .collect()
}

/// A child's journal at `layer` under the join's admitted list.
fn journal(layer: u32, admitted: &[ProgramIdentity]) -> verifier_core::NodeJournal {
    verifier_core::NodeJournal {
        layer,
        fam: fam_digest(admitted),
        setup: pcs_verify::SetupClaim {
            rho: core::array::from_fn(|i| Fp2::from(Fp::from_u64(i as u64 + 3))),
            s: Fp2::from(Fp::from_u64(99)),
        },
        nblocks: 4,
        nsegs: 2,
        h_start: digest(50),
        h_end: digest(51),
        segs: digest(52),
    }
}

/// `TAKE` over a form at stage `TAKE` holding the strings' digests of
/// `input` and `journal`'s bytes, at the child's `layer`, in a join of
/// layer 2: the form it left, or the refusal.
fn take_over(
    layer: u32,
    input: &verifier_core::NodeInput,
    j: &verifier_core::NodeJournal,
    admitted: &[ProgramIdentity],
) -> Result<Take<Fp>, Fail> {
    let (ib, jb) = (input.to_bytes(), j.to_bytes());
    let mut t = form(0, ZERO_DIGEST, ZERO_DIGEST, &[]);
    t.stage = Fp::from_u64(take::stage::TAKE);
    t.layer = Fp::from_u64(layer.into());
    t.d_in = string_digest(tags::PUBLIC_INPUT_STREAM, &ib);
    t.d_out = string_digest(tags::PUBLIC_OUTPUT_STREAM, &jb);
    let mut lists = Lists::new(&t, join_node(admitted));
    lists.record.phase = Fp::from_u64(constants::recursion::phase::TAKE);
    lists.native = ledger_at(&lists.record);
    let mut rest = lists.node.clone();
    rest.extend(words(&ib));
    rest.extend(words(&jb));
    let l = ledger();
    lists.run(&rest, |b| take::take(b, &l))?;
    Ok(Take::from_lanes(&lists.form))
}

/// **`TAKE` reads a child's input and journal from their words**: their
/// digests the context's strings', the input's layer the context's and its
/// list the node's, and the journal's claim, counts and chains kept; and
/// refuses another layer, another list, or bytes not the strings'.
#[test]
fn take_reads_a_child_s_input_and_journal() {
    let admitted = admitted();
    let input = verifier_core::NodeInput {
        layer: 1,
        admitted: admitted.clone(),
    };
    let j = journal(1, &admitted);
    let t = take_over(1, &input, &j, &admitted).expect("TAKE accepts its child");
    assert_eq!(t.stage, Fp::from_u64(take::stage::MERGE));
    assert_eq!(t.nblocks, Fp::from_u64(4));
    assert_eq!(t.nsegs, Fp::from_u64(2));
    assert_eq!(
        (t.h_start, t.h_end, t.segs),
        (digest(50), digest(51), digest(52))
    );
    let claim: Vec<Fp> = node::claim_lanes(&j.setup);
    assert_eq!(t.claim, seal_of(seal::CLAIM, &claim));

    // The journal's layer, the input's list, and the layer's room.
    let other = journal(2, &admitted);
    assert_eq!(
        class(take_over(1, &input, &other, &admitted)),
        take::JOURNAL_LAYER
    );
    let elsewhere = verifier_core::NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity(digest(9))],
    };
    assert_eq!(
        class(take_over(1, &elsewhere, &j, &admitted)),
        take::INPUT_FAM
    );
    let level = verifier_core::NodeInput {
        layer: 2,
        admitted: admitted.clone(),
    };
    let j2 = journal(2, &admitted);
    assert_eq!(
        class(take_over(2, &level, &j2, &admitted)),
        take::INPUT_LAYER
    );
}

// ---------------------------------------------------------------------------
// The programs, emitted
// ---------------------------------------------------------------------------

/// **The join's closing programs are RX programs**: every one the join adds
/// — `OPEN` of the synthetic key's config as a base block and as a child's,
/// `IDENTITY` of each of its families, every sponge position, `CLOSE`, the
/// takeover, `PASS` and `BATCH_END(ctx0)` — emits under the leaf class's
/// layout, as the RX compiler admits it (`docs/spec/recursion.md` §6.3).
#[test]
fn the_join_s_closing_programs_emit() {
    let vk = vk();
    let pairs = vk.config.families.clone();
    let m = pairs.len();
    let programs = recursion::table::closing_programs(
        &pairs,
        &[(BASE, m), (recursion::programs::frame::NODE, m)],
    )
    .expect("every closing program emits");
    let names: Vec<&str> = programs.iter().map(|(n, _)| n.as_str()).collect();
    for want in [
        "KEY",
        "PASS",
        "TAKE",
        "TAKE_END",
        "CLOSE(0, NODE)",
        "CLOSE(1, BASE, first)",
    ] {
        assert!(names.contains(&want), "{want} emitted");
    }
    let key = programs.iter().find(|(n, _)| n == "KEY").unwrap().1;
    assert!(key > 0);
    eprintln!(
        "{} closing programs; KEY {key} ops; the largest {:?}",
        programs.len(),
        programs.iter().max_by_key(|(_, ops)| *ops)
    );
}
