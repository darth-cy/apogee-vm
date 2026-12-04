//! Segments, children and closings in the node (`docs/spec/recursion.md`
//! §4.1–§4.4): `BATCH_END(segs)`, `STRING(input, NODE)`, `CLOSE(0, NODE)`,
//! `TAKE`, `TAKE_CLAIMS` and `TAKE_SEGMENTS` on synthetic ledgers, natively,
//! each refusal with its class; the programs emitted under their spec
//! (§6.3); and, `#[ignore]`d with the proving suites, the node's native run
//! held to `verifier_core`'s closing (`docs/spec/proof.md` §10.2, §10.3): a
//! block in four batches, a leaf a batch, its segments `segment_of_batch`'s,
//! closed in a node to `close_segments`'s claim, and a closing join over the
//! leaves as children. `guests/echo` stands in for a leaf's block, as in
//! `verifier`'s `final_proof.rs`: proved at layer 1, its input the leaf's
//! `NodeInput` and its advice, so its journal, the leaf's journal. The same
//! joins run again over leaves proved in `N20` by `recursion::prove_leaf`,
//! a leaf a batch of the block cut under its own profile's shape; and the
//! closing join is proved too, a final proof of the block's claim.
//!
//! **Compiled out** until stage 4b: the takeover of a child under the join's new closing (K-shard stage 3b).
#![cfg(any())]

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::family;
use constants::guest_memory::ADVICE_ORIGIN;
use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use emulator::GuestIo;
use field::{Fp, Fp2};
use loader::load_elf;
use pcs_verify::SetupClaim;
use program::{decode_program, ProgramParams};
use prover::{Program, ProverSetup};
use recursion::builder::{Builder, Lane, LANE_BYTES};
use recursion::class::{Class, Menu};
use recursion::emit;
use recursion::native::{self, Item};
use recursion::node::batch::{self as steps, stage};
use recursion::node::take::{self, Take};
use recursion::node::{self, specs, Blob, Layout, Node, Sink};
use recursion::programs::frame::{self, native_lanes, Context, Record, BASE, NODE};
use recursion::programs::open::{
    self, lanes as w, walk, Frame, INPUT_WORDS, WALK_LANES, WORK_LANES,
};
use recursion::programs::opening::Kind;
use recursion::programs::shard::Batch;
use recursion::{prove_leaf, prove_node, Fail, Native, NodeSetup, Tape};
use transcript::{Digest, RATE, WIDTH};
use verifier_core::node::legacy::closing;
use verifier_core::node::legacy::{
    blocks_chain, blocks_link, close_segments, segment_link, segment_of_batch, segments_chain,
    NodeJournal, NodeLists, Segment,
};
use verifier_core::{
    check_setup_claim, derive_global_phase, seal as seal_of, string_digest, verify_shard_local,
    BlockClaim, BlockProof, GlobalChallenges, NodeInput, Profile, ProgramIdentity, VerifyError,
    VerifyingKey, ZERO_DIGEST,
};

// ---------------------------------------------------------------------------
// Synthetic ledgers
// ---------------------------------------------------------------------------

fn layout() -> Layout {
    Layout::native()
}

fn digest(k: u64) -> Digest {
    core::array::from_fn(|j| Fp::from_u64(1000 * k + j as u64 + 1))
}

fn d2(d: &Digest) -> [Fp2; RATE] {
    d.map(Fp2::from)
}

fn x(k: u64) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(k),
        c1: Fp::from_u64(k + 7),
    }
}

fn base(k: u64) -> Fp2 {
    Fp2::from(Fp::from_u64(k))
}

/// A native back end whose `LEDGER_IN` holds `seal(LEDGER, r)`.
fn ledger_at(r: &Record<Fp>) -> Native {
    let mut n = Native::new(Tape::default());
    let sigma = seal_of(seal::LEDGER, &r.lanes());
    for (j, &x) in sigma.iter().enumerate() {
        n.poke_lane(layout().ledger.input + LANE_BYTES * j as u32, x);
    }
    n
}

/// One call over `R` then `data` at `ADVICE_ORIGIN`, on the ledger of `r`.
fn call<T>(r: &Record<Fp>, data: &[Fp], body: impl FnOnce(&mut Native) -> T) -> Result<T, Fail> {
    let mut n = ledger_at(r);
    let mut lanes = r.lanes();
    lanes.extend_from_slice(data);
    n.tape_mut().advice = lanes
        .iter()
        .flat_map(|x| x.to_u64().to_le_bytes())
        .collect();
    n.call("test", ADVICE_ORIGIN, body)
}

fn class<T>(r: Result<T, Fail>) -> VerifyError {
    match r {
        Err(f) => f.class,
        Ok(_) => panic!("the call was accepted"),
    }
}

/// The node's input: layer 2, admitting three identities.
fn input() -> NodeInput {
    NodeInput {
        layer: 2,
        admitted: (1..=3u64).map(|k| ProgramIdentity(digest(k))).collect(),
    }
}

/// The node blob of [`input`] that took one block and holds a claim.
fn node_lanes() -> Vec<Fp> {
    let i = input();
    let mut n = Node::from_lanes(&frame::initial_node(i.layer, &i.fam()));
    n.items = Fp::ONE;
    n.claim = digest(4);
    n.nblocks = Fp::ONE;
    n.blocks = digest(5);
    n.nsegs = Fp::ONE;
    n.segs = digest(6);
    n.lanes()
}

fn sealed(kind: u64, lanes: &[Fp]) -> Digest {
    match lanes.is_empty() {
        true => ZERO_DIGEST,
        false => seal_of(kind, lanes),
    }
}

fn record(phase: u64, ctx: [&[Fp]; 2], batch: &[Fp]) -> Record<Fp> {
    Record {
        phase: Fp::from_u64(phase),
        node: seal_of(seal::NODE, &node_lanes()),
        ctx: [sealed(seal::CONTEXT, ctx[0]), sealed(seal::CONTEXT, ctx[1])],
        batch: sealed(seal::BATCH, batch),
    }
}

/// The blob `blob` a program left, as lanes.
fn left(l: &node::Left<Fp2>, blob: Blob) -> Vec<Fp> {
    let (_, lanes) = l
        .blobs
        .iter()
        .find(|(b, _)| *b == blob)
        .expect("the program rewrote the blob");
    native_lanes(lanes)
}

/// An open `BASE` context of 5 positions, its cursor at 2, its input seen.
fn context() -> Context<Fp2> {
    Context {
        kind: base(BASE),
        layer: base(0),
        identity: d2(&digest(1)),
        io: d2(&digest(2)),
        glob: core::array::from_fn(|j| x(j as u64)),
        n: base(5),
        h_star: d2(&digest(3)),
        next: base(2),
        chain: d2(&digest(8)),
        products: [base(2), base(2)],
        factors: [base(2), base(3)],
        d_in: d2(&digest(6)),
        d_out: d2(&digest(7)),
        seen: [base(1), base(0)],
        child: [base(0); RATE],
    }
}

fn glob() -> GlobalChallenges {
    GlobalChallenges {
        memory: core::array::from_fn(|j| x(j as u64)),
        digest: x(5),
    }
}

/// The two segments that take [`context`] from 2 to 5: `[2, 4)`, then
/// `[4, 5)` carrying the output.
fn segments() -> Vec<Segment> {
    let s = |a: u32, b: u32, chain_a: Digest, chain_b: Digest| Segment {
        identity: ProgramIdentity(digest(1)),
        glob: glob(),
        a,
        b,
        chain_a,
        chain_b,
        read: Fp2::from(Fp::from_u64(2)),
        write: Fp2::from(Fp::from_u64(3)),
        input: None,
        output: None,
    };
    let mut last = s(4, 5, digest(9), digest(3));
    last.output = Some(digest(7));
    vec![s(2, 4, digest(8), digest(9)), last]
}

// ---------------------------------------------------------------------------
// BATCH_END(segs)
// ---------------------------------------------------------------------------

/// A batch at its end whose segment is `segments()[0]`.
fn ended() -> Batch<Fp2> {
    let s = &segments()[0];
    Batch {
        stage: base(stage::END),
        a: base(s.a.into()),
        b: base(s.b.into()),
        s: base(s.b.into()),
        identity: d2(&s.identity.0),
        glob: core::array::from_fn(|j| x(j as u64)),
        chain_a: d2(&s.chain_a),
        chain: d2(&s.chain_b),
        products: [s.read, s.write],
        claims: d2(&digest(9)),
        totals: [Fp2::ZERO; recursion::programs::opening::generic::RUNNING_LANES],
        strings: [[Fp2::ZERO; 1 + RATE]; 2],
        pending: [Fp2::ZERO; RATE],
        sponge: [Fp2::ZERO; 1 + WIDTH],
    }
}

/// §4.3 item 4: `BATCH_END(segs)` appends the batch's segment to the node's
/// `segs`, its 60 lanes `Segment::lanes`, and counts it in `nsegs` and
/// `items`; the batch closes.
#[test]
fn batch_end_appends_the_segment_to_segs() {
    let b = native_lanes(&ended().lanes());
    let r = record(phase::BATCH, [&[], &[]], &b);
    let mut data = b.clone();
    data.extend(node_lanes());
    let l = call(&r, &data, |bd| steps::batch_end_segs(bd, &layout().ledger)).expect("accepted");
    let n = Node::from_lanes(&left(&l, Blob::Node));
    assert_eq!(n.segs, segment_link(&digest(6), &segments()[0]));
    assert_eq!((n.nsegs, n.items), (Fp::from_u64(2), Fp::from_u64(2)));
    assert_eq!(l.record.batch, [Fp2::ZERO; RATE]);
    assert_eq!(l.record.phase, base(phase::IDLE));
    // A batch not at its end is not taken.
    let mut early = ended();
    early.stage = base(stage::MERGE);
    let b = native_lanes(&early.lanes());
    let r = record(phase::BATCH, [&[], &[]], &b);
    let mut data = b;
    data.extend(node_lanes());
    assert_eq!(
        class(call(&r, &data, |bd| steps::batch_end_segs(
            bd,
            &layout().ledger
        ))),
        frame::ORDER
    );
}

// ---------------------------------------------------------------------------
// STRING(input, NODE)
// ---------------------------------------------------------------------------

/// A child's input: layer 1, [`input`]'s list.
fn child_input() -> NodeInput {
    NodeInput {
        layer: 1,
        ..input()
    }
}

/// `OPEN(0, NODE)`'s walk and work blobs as `ADMIT(m, NODE)` leaves them for
/// the child's input: its layer `layer`, the input's sponge begun.
fn opened(layer: u64) -> (Vec<Fp>, Vec<Fp>) {
    let mut n = Native::new(Tape::default());
    let saved = n
        .call("begin", ADVICE_ORIGIN, |b| {
            let mut sp = b.fresh();
            let len = Lane::Const(Fp::from_u64(1032));
            b.begin(&mut sp, tags::PUBLIC_INPUT_STREAM, len);
            b.save(sp)
        })
        .expect("a sponge begins");
    let mut wk = vec![Fp::ZERO; WORK_LANES];
    wk[w::KIND] = Fp::from_u64(NODE);
    wk[w::LAYER] = Fp::from_u64(layer);
    wk[w::LEN_IN] = Fp::from_u64(1032);
    wk[w::LEN_OUT] = Fp::from_u64(572);
    let mut wb = vec![Fp::ZERO; WALK_LANES];
    wb[walk::STAGE] = Fp::from_u64(open::stage::CHILD_INPUT);
    wb[walk::WORK..walk::WORK + RATE].copy_from_slice(&seal_of(seal::CONTEXT, &wk));
    wb[walk::SP_A] = Fp::from_u64(saved.absorbed.into());
    for (j, v) in saved.lanes.iter().enumerate() {
        wb[walk::SP_A + 1 + j] = v.c0;
    }
    (wb, wk)
}

/// `STRING(input, NODE)` over `words` on the blobs `(walk, work)`, the walk
/// blob in `R.batch` (`docs/spec/recursion.md` §4.2): the two it leaves.
fn string_node((wb, wk): &(Vec<Fp>, Vec<Fp>), words: &[Fp]) -> Result<(Vec<Fp>, Vec<Fp>), Fail> {
    let r = Record {
        phase: Fp::from_u64(phase::OPEN_0),
        node: seal_of(seal::NODE, &node_lanes()),
        ctx: [ZERO_DIGEST; 2],
        batch: seal_of(seal::CONTEXT, wb),
    };
    let mut data = wb.clone();
    data.extend_from_slice(wk);
    data.extend(node_lanes());
    data.extend_from_slice(words);
    let at = open::position(wb, walk::SP_A);
    let ledger = layout().ledger;
    let out = call(&r, &data, |b| open::child_input(b, &ledger, at))?;
    let work = out.work.as_deref().expect("a body rewrites the work blob");
    Ok((native_lanes(&out.walk), native_lanes(work)))
}

/// §4.2 item 4: a child's input, read as its words, is absorbed as
/// `append_bytes` absorbs its bytes — `d_in` is `string_digest`'s — and the
/// walk moves to the output.
#[test]
fn a_childs_input_is_its_bytes_digest() {
    let bytes = child_input().to_bytes();
    let (wb, wk) =
        string_node(&opened(1), &open::run::words(&bytes, INPUT_WORDS)).expect("accepted");
    assert_eq!(
        wk[w::D_IN..w::D_IN + RATE],
        string_digest(tags::PUBLIC_INPUT_STREAM, &bytes)
    );
    assert_eq!(wb[walk::STAGE], Fp::from_u64(open::stage::OUTPUT));
    assert_eq!(
        wb[walk::WORK..walk::WORK + RATE],
        seal_of(seal::CONTEXT, &wk)
    );
}

/// §4.2 item 4, §1.4: a child's input whose layer is not the header's, is
/// 0 or is the node's, whose list is another, or one of whose words is not
/// below `2^32`, is refused.
#[test]
fn a_childs_input_not_the_nodes_is_refused() {
    let words = |i: &NodeInput| open::run::words(&i.to_bytes(), INPUT_WORDS);
    let at_layer = |layer: u32| words(&NodeInput { layer, ..input() });
    assert_eq!(
        class(string_node(&opened(2), &words(&child_input()))),
        open::CHILD_LAYER
    );
    assert_eq!(
        class(string_node(&opened(0), &at_layer(0))),
        open::CHILD_LAYER
    );
    assert_eq!(
        class(string_node(&opened(2), &at_layer(2))),
        open::CHILD_LAYER
    );
    let mut other = child_input();
    other.admitted.pop();
    assert_eq!(
        class(string_node(&opened(1), &words(&other))),
        open::CHILD_FAM
    );
    let mut wide = words(&child_input());
    wide[5] = Fp::from_u64(1 << 32);
    assert_eq!(class(string_node(&opened(1), &wide)), open::CHILD_INPUT);
}

// ---------------------------------------------------------------------------
// CLOSE(0, NODE) and TAKE
// ---------------------------------------------------------------------------

/// A `NODE` context every closing check passes, of a child at layer 1
/// whose journal's digest is `d_out`.
fn closed_child(d_out: Digest) -> Context<Fp2> {
    Context {
        kind: base(NODE),
        layer: base(1),
        next: base(5),
        chain: d2(&digest(3)),
        products: [base(4), base(6)],
        seen: [base(1), base(1)],
        d_out: d2(&d_out),
        ..context()
    }
}

/// §4.4: `CLOSE(0, NODE)` makes the closing checks, counts the child in
/// `items`, and starts the takeover: `ctx0` the form of the child's layer
/// and `d_out` at stage `TAKE`, the phase `TAKE`. A `BASE` context is
/// `CLOSE(0)`'s.
#[test]
fn close_of_a_child_starts_the_takeover() {
    let close = |c: &Context<Fp2>| {
        let c = native_lanes(&c.lanes());
        let r = record(phase::IDLE, [&c, &[]], &[]);
        let mut data = c;
        data.extend(node_lanes());
        call(&r, &data, |b| take::close(b, &layout().ledger))
    };
    let l = close(&closed_child(digest(7))).expect("accepted");
    let t = Take::from_lanes(&left(&l, Blob::Ctx(0)));
    assert_eq!(t.stage, Fp::from_u64(take::stage::TAKE));
    assert_eq!((t.layer, t.d_out), (Fp::ONE, digest(7)));
    assert_eq!(l.record.phase, base(phase::TAKE));
    let n = Node::from_lanes(&left(&l, Blob::Node));
    assert_eq!((n.items, n.nblocks), (Fp::from_u64(2), Fp::ONE));

    let mut open_one = closed_child(digest(7));
    open_one.next = base(4);
    assert_eq!(class(close(&open_one)), closing::RANGE);
    assert_eq!(class(close(&context())), frame::ORDER);
}

/// A journal of `input`'s `fam` at layer 1 listing `claims` and
/// `segments`.
fn journal(i: &NodeInput, claims: &[BlockClaim], segments: &[Segment]) -> NodeJournal {
    NodeJournal {
        fam: i.fam(),
        layer: 1,
        setup: SetupClaim {
            rho: core::array::from_fn(|j| x(10 + j as u64)),
            s: x(40),
        },
        nblocks: claims.len() as u32,
        blocks: blocks_chain(claims),
        nsegs: segments.len() as u32,
        segs: segments_chain(segments),
    }
}

fn claims() -> Vec<BlockClaim> {
    (1..=3u64)
        .map(|k| BlockClaim {
            identity: ProgramIdentity(digest(20 + k)),
            io: digest(30 + k),
        })
        .collect()
}

/// `TAKE` of the journal bytes `bytes` from the form of a child at layer 1
/// whose output's digest is `d_out`: the form it leaves.
fn take_of(bytes: &[u8], d_out: Digest) -> Result<Take<Fp>, Fail> {
    let t = Take {
        stage: Fp::from_u64(take::stage::TAKE),
        layer: Fp::ONE,
        d_out,
        claim: ZERO_DIGEST,
        nblocks: Fp::ZERO,
        blocks: ZERO_DIGEST,
        nsegs: Fp::ZERO,
        segs: ZERO_DIGEST,
        taken: Fp::ZERO,
        chain: ZERO_DIGEST,
    };
    let lanes = t.lanes();
    let r = record(phase::TAKE, [&lanes, &[]], &[]);
    let mut data = lanes;
    data.extend(node_lanes());
    data.extend(open::run::words(bytes, take::JOURNAL_WORDS));
    let l = call(&r, &data, |b| take::take(b, &layout().ledger))?;
    Ok(Take::from_lanes(&left(&l, Blob::Ctx(0))))
}

/// §4.4: `TAKE` reads the child's journal from its words, held to the
/// output's digest, and keeps its claim's seal, its counts and chains.
#[test]
fn take_reads_the_childs_journal() {
    let j = journal(&input(), &claims(), &segments());
    let bytes = j.to_bytes();
    let t = take_of(&bytes, string_digest(tags::PUBLIC_OUTPUT_STREAM, &bytes)).expect("accepted");
    assert_eq!(t.stage, Fp::from_u64(take::stage::MERGE));
    assert_eq!(t.claim, seal_of(seal::CLAIM, &node::claim_lanes(&j.setup)));
    assert_eq!((t.nblocks, t.blocks), (Fp::from_u64(3), j.blocks));
    assert_eq!((t.nsegs, t.segs), (Fp::from_u64(2), j.segs));
}

/// `TAKE` refuses a journal not the output, one of another `fam`, and one of
/// another layer than the child's block.
#[test]
fn take_refuses_a_journal_not_the_childs() {
    let digest_of = |b: &[u8]| string_digest(tags::PUBLIC_OUTPUT_STREAM, b);
    let j = journal(&input(), &claims(), &[]);
    let bytes = j.to_bytes();
    let mut moved = bytes.clone();
    moved[200] ^= 1;
    assert_eq!(class(take_of(&moved, digest_of(&bytes))), take::JOURNAL);
    let mut other = input();
    other.admitted.pop();
    let bytes = journal(&other, &claims(), &[]).to_bytes();
    assert_eq!(class(take_of(&bytes, digest_of(&bytes))), take::JOURNAL_FAM);
    let bytes = NodeJournal { layer: 0, ..j }.to_bytes();
    assert_eq!(
        class(take_of(&bytes, digest_of(&bytes))),
        take::JOURNAL_LAYER
    );
}

// ---------------------------------------------------------------------------
// The walks
// ---------------------------------------------------------------------------

/// The form at stage `stage` holding [`journal`]'s counts and chains.
fn form(stage: u64) -> Take<Fp> {
    let j = journal(&input(), &claims(), &segments());
    Take {
        stage: Fp::from_u64(stage),
        layer: Fp::ONE,
        d_out: digest(7),
        claim: seal_of(seal::CLAIM, &node::claim_lanes(&j.setup)),
        nblocks: Fp::from_u64(j.nblocks.into()),
        blocks: j.blocks,
        nsegs: Fp::from_u64(j.nsegs.into()),
        segs: j.segs,
        taken: Fp::ZERO,
        chain: ZERO_DIGEST,
    }
}

/// `TAKE_CLAIMS(n, last)` over `list` from the claims' stage.
fn take_claims(list: &[BlockClaim], last: bool) -> Result<node::Left<Fp2>, Fail> {
    let t = form(take::stage::CLAIMS).lanes();
    let r = record(phase::TAKE, [&t, &[]], &[]);
    let mut data = t;
    data.extend(node_lanes());
    data.extend(list.iter().flat_map(|c| c.lanes()));
    call(&r, &data, |b| {
        take::claims(b, &layout().ledger, list.len(), last)
    })
}

/// §4.4: the claims' walk appends each claim to the node's `blocks`, and its
/// last call holds the list to the journal's chain and count; a list not
/// the journal's is refused.
#[test]
fn take_claims_takes_exactly_the_journals_claims() {
    let l = take_claims(&claims(), true).expect("accepted");
    let n = Node::from_lanes(&left(&l, Blob::Node));
    let want = claims().iter().fold(digest(5), |b, c| blocks_link(&b, c));
    assert_eq!((n.nblocks, n.blocks), (Fp::from_u64(4), want));
    let t = Take::from_lanes(&left(&l, Blob::Ctx(0)));
    assert_eq!(t.stage, Fp::from_u64(take::stage::SEGMENTS));
    assert_eq!((t.taken, t.chain), (Fp::ZERO, ZERO_DIGEST));
    // Not the last call: nothing is held yet.
    take_claims(&claims()[..1], false).expect("a first piece");

    let mut moved = claims();
    moved[1].io[0] += Fp::ONE;
    assert_eq!(class(take_claims(&moved, true)), take::CLAIMS_CHAIN);
    assert_eq!(class(take_claims(&claims()[..2], true)), take::CLAIMS_COUNT);
}

/// `TAKE_SEGMENTS(n, sink, last)` over `list` from the segments' stage, `ctx1`
/// [`context`].
fn take_segments(list: &[Segment], sink: Sink, last: bool) -> Result<node::Left<Fp2>, Fail> {
    let t = form(take::stage::SEGMENTS).lanes();
    let c = native_lanes(&context().lanes());
    let r = record(phase::TAKE, [&t, &c], &[]);
    let mut data = t;
    match sink {
        Sink::Segs => data.extend(node_lanes()),
        Sink::Ctx(_) => data.extend_from_slice(&c),
    }
    data.extend(list.iter().flat_map(|s| s.lanes()));
    call(&r, &data, |b| {
        take::segments(b, &layout().ledger, list.len(), sink, last)
    })
}

/// §4.4: the segments' walk sinks each segment into `ctx1`, with the
/// per-segment checks, or appends it to `segs`; its last call holds the
/// list to the journal's, clears `ctx0` and returns to `IDLE`.
#[test]
fn take_segments_sinks_into_ctx1_or_segs() {
    let l = take_segments(&segments(), Sink::Ctx(1), true).expect("into ctx1");
    let c = Context::from_lanes(&left(&l, Blob::Ctx(1)));
    assert_eq!((c.next, c.chain), (base(5), d2(&digest(3))));
    assert_eq!(c.seen, [base(1), base(1)]);
    assert_eq!(c.products, [base(8), base(18)]);
    assert_eq!(l.record.ctx[0], [Fp2::ZERO; RATE]);
    assert_eq!(l.record.phase, base(phase::IDLE));

    let l = take_segments(&segments(), Sink::Segs, true).expect("into segs");
    let n = Node::from_lanes(&left(&l, Blob::Node));
    let want = segments()
        .iter()
        .fold(digest(6), |g, s| segment_link(&g, s));
    assert_eq!((n.nsegs, n.segs), (Fp::from_u64(3), want));
}

/// A segment routed into a context it is not of is refused with closing's
/// per-segment classes (C2, C3, C4); a list not the journal's, at the last
/// call, with the walk's.
#[test]
fn take_segments_refuses_a_segment_ctx1_does_not_take_and_a_list_not_the_journals() {
    type Edit = fn(&mut Vec<Segment>);
    let cases: [(Edit, VerifyError); 6] = [
        (
            |s| s[0].identity = ProgramIdentity(digest(2)),
            closing::IDENTITY,
        ),
        (|s| s[0].glob.digest += Fp2::ONE, closing::GLOB),
        (|s| s.swap(0, 1), closing::RANGE),
        (|s| s[1].chain_a = digest(10), closing::CHAIN),
        (|s| s[0].input = Some(digest(6)), closing::INPUT_ONCE),
        (|s| s[1].output = Some(digest(8)), closing::OUTPUT),
    ];
    for (edit, want) in cases {
        let mut s = segments();
        edit(&mut s);
        assert_eq!(class(take_segments(&s, Sink::Ctx(1), true)), want);
    }
    let mut s = segments();
    s[1].read += Fp2::ONE;
    assert_eq!(
        class(take_segments(&s, Sink::Segs, true)),
        take::SEGMENTS_CHAIN
    );
    assert_eq!(
        class(take_segments(&segments()[..1], Sink::Segs, true)),
        take::SEGMENTS_COUNT
    );
}

// ---------------------------------------------------------------------------
// The RX back end
// ---------------------------------------------------------------------------

/// §6.3, L2–L5: every program here is admitted under the phase programs'
/// spec, each variant of its parameters.
#[test]
fn the_take_programs_are_admitted_under_their_spec() {
    let ledger = layout().ledger;
    let spec = specs::phase(&ledger);
    let fr = Frame { ledger, ctx: 0 };
    let ok = |name: &str, r: Result<emit::Program, emit::EmitError>| {
        r.unwrap_or_else(|e| panic!("{name}: {e:?}"));
    };
    ok(
        "BATCH_END(segs)",
        emit::program("BATCH_END(segs)", &spec, |b| {
            steps::batch_end_segs(b, &ledger);
        }),
    );
    ok(
        "CLOSE(0, NODE)",
        emit::program("CLOSE(0, NODE)", &spec, |b| {
            take::close(b, &ledger);
        }),
    );
    ok(
        "TAKE",
        emit::program("TAKE", &spec, |b| {
            take::take(b, &ledger);
        }),
    );
    for first in [true, false] {
        ok(
            "MERGE(take)",
            emit::program("MERGE(take)", &spec, |b| {
                take::merge(b, &ledger, first);
            }),
        );
    }
    for last in [true, false] {
        ok(
            "TAKE_CLAIMS",
            emit::program("TAKE_CLAIMS", &spec, |b| {
                take::claims(b, &ledger, 3, last);
            }),
        );
        for sink in [Sink::Ctx(1), Sink::Segs] {
            ok(
                "TAKE_SEGMENTS",
                emit::program("TAKE_SEGMENTS", &spec, |b| {
                    take::segments(b, &ledger, 2, sink, last);
                }),
            );
        }
    }
    ok(
        "HEADER(NODE)",
        emit::program("HEADER(NODE)", &spec, |b| {
            open::header(b, &fr, NODE, 15);
        }),
    );
    ok(
        "ADMIT(NODE)",
        emit::program("ADMIT(NODE)", &spec, |b| {
            open::admit(b, &ledger, NODE, 15, 2);
        }),
    );
    ok(
        "STRING(input, NODE)",
        emit::program("STRING(input, NODE)", &spec, |b| {
            open::child_input(b, &ledger, 2);
        }),
    );
}

// ---------------------------------------------------------------------------
// The native run against verifier_core's closing, on proved blocks
// ---------------------------------------------------------------------------

/// The add/sub statement in runs of one, four batches, each its shard
/// alone; and the menu of the fixed order's leaf class, a shape a kind of the
/// statement (`docs/spec/recursion.md` §5.1), which the K-shard stage 3
/// replaces with the generic opening.
fn four_batches(setup: &ProverSetup) -> (BlockProof, Vec<Vec<Kind>>) {
    let mut menu: Vec<Vec<Kind>> = Vec::new();
    for kind in common::statement_kinds(setup, &common::empty_io()) {
        if !menu.contains(&vec![kind]) {
            menu.push(vec![kind]);
        }
    }
    let block = common::streamed_k(setup, &common::empty_io(), common::ALONE);
    assert_eq!(block.openings.len(), 4, "a block in four batches");
    (block, menu)
}

/// Each batch's segment and setup claim, natively (`docs/spec/proof.md`
/// §10.2).
fn native_segments(vk: &VerifyingKey, block: &BlockProof) -> Vec<(Segment, SetupClaim)> {
    let public = block.statement();
    let global = derive_global_phase(vk, public, 0).expect("the statement");
    let roots = common::roots_of(block);
    block
        .openings
        .iter()
        .map(|batch| {
            let shards = &block.shards[batch.start as usize..batch.end as usize];
            let claims: Vec<_> = shards
                .iter()
                .map(|s| verify_shard_local(vk, &global, s, public).expect("the shard"))
                .collect();
            segment_of_batch(vk, &global, public, &roots, shards, &claims, batch)
                .expect("the batch")
        })
        .collect()
}

/// **A block in four batches, natively**: a leaf a batch lists one
/// segment, `segment_of_batch`'s, with its batch's setup claim; and one
/// node verifying the four batches into `ctx1`, opened from the statement
/// and the key, closes them to `close_segments`' claim, as `verify_block`
/// accepts the block.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement, 3.9 GB"]
fn a_block_in_four_batches_closes_from_its_segments() {
    let setup = common::setup();
    let vk = &setup.vk;
    let (block, menu) = four_batches(&setup);
    let want = native_segments(vk, &block);
    let leaf = NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity(digest(1))],
    };
    for (k, (segment, claim)) in want.iter().enumerate() {
        let item = Item::batch_of(vk, &block, k).expect("the batch's item");
        let run = native::run(&leaf, &menu, &[item]).unwrap_or_else(|e| panic!("leaf {k}: {e:?}"));
        assert_eq!(
            run.lists.segments,
            std::slice::from_ref(segment),
            "leaf {k}"
        );
        assert!(run.lists.claims.is_empty());
        let j = &run.journal;
        assert_eq!(
            (j.nsegs, j.segs),
            (1, segments_chain(std::slice::from_ref(segment)))
        );
        assert_eq!((j.nblocks, j.setup), (0, *claim));
    }

    let segments: Vec<Segment> = want.iter().map(|(s, _)| s.clone()).collect();
    let claim = close_segments(
        &leaf.admitted,
        vk,
        block.statement(),
        &common::roots_of(&block),
        &segments,
    )
    .expect("closes");
    let mut items = vec![Item::Open {
        vk,
        public: block.statement(),
    }];
    for k in 0..4 {
        items.push(Item::batch_of(vk, &block, k).expect("the batch's item"));
    }
    items.push(Item::Close);
    let run = native::run(&leaf, &menu, &items).expect("the node closes the block");
    assert_eq!(run.lists.claims, [claim]);
    assert!(run.lists.segments.is_empty());
    assert_eq!(run.journal.nsegs, 0);
    check_setup_claim(vk, &run.journal.setup).expect("the node's claim holds");
    let names: Vec<&str> = run.calls.iter().map(|c| c.program.as_str()).collect();
    assert_eq!(names.iter().filter(|n| **n == "BATCH_END(1)").count(), 4);
    assert_eq!(names.iter().filter(|n| **n == "CLOSE(1)").count(), 1);

    // A batch left out, or sunk into segs, leaves ctx1 open short of n.
    let short: Vec<Item> = items
        .iter()
        .copied()
        .filter(|i| !matches!(i, Item::Batch { batch, .. } if batch.start == 2))
        .collect();
    assert_eq!(
        native::verdict(&native::run(&leaf, &menu, &short)),
        Err(closing::RANGE)
    );
    let mut away = items.clone();
    if let Item::Batch { sink, .. } = &mut away[3] {
        *sink = Some(Sink::Segs);
    }
    assert_eq!(
        native::verdict(&native::run(&leaf, &menu, &away)),
        Err(closing::RANGE)
    );
}

/// `guests/echo`, decoded as `verifier`'s `final_proof.rs` decodes it.
fn echo_setup() -> ProverSetup {
    let image = load_elf(&common::fixture("echo")).expect("echo loads");
    let mut heights = [1 << common::WINDOW_VARS; family::COUNT as usize];
    for f in [
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::BITWISE,
        family::MUL_DIV,
        family::MEM_WORD,
        family::MEM_SUBWORD,
        family::ATOMICS,
    ] {
        heights[f as usize] = 1 << common::ADD_VARS;
    }
    let params = ProgramParams {
        heights,
        ..ProgramParams::defaults()
    };
    let (tables, config) = decode_program(&image, &params).expect("echo decodes");
    ProverSetup::new(Program {
        image,
        tables,
        config,
    })
    .expect("echo registers")
}

/// A leaf's stand-in proof: `guests/echo` at the leaf's layer, its input
/// the leaf's and its journal the leaf's, one batch, `K` its statement's
/// length, as a node is proved (`docs/spec/orchestration.md` §1.1); and its
/// statement's kinds.
fn stand_in(
    echo: &ProverSetup,
    input: &NodeInput,
    journal: &NodeJournal,
) -> (BlockProof, Vec<Kind>) {
    let io = GuestIo {
        input: input.to_bytes(),
        advice: journal.to_bytes(),
    };
    let shape = common::statement_kinds(echo, &io);
    let block = common::streamed_k_at(echo, &io, shape.len() as u32, input.layer);
    assert_eq!(block.statement.output, journal.to_bytes());
    (block, shape)
}

/// The four leaves of [`four_batches`] in nodes admitting `admitted` of a
/// class of `menu`, each a child for a join: its stand-in block and its
/// lists; and the menu of a join that takes them, their shapes.
fn leaves(
    vk: &VerifyingKey,
    block: &BlockProof,
    menu: &[Vec<Kind>],
    echo: &ProverSetup,
    admitted: &[ProgramIdentity],
) -> (Vec<(BlockProof, NodeLists)>, Vec<Vec<Kind>>) {
    let leaf = NodeInput {
        layer: 1,
        admitted: admitted.to_vec(),
    };
    let mut joins: Vec<Vec<Kind>> = Vec::new();
    let children = (0..4)
        .map(|k| {
            let item = Item::batch_of(vk, block, k).expect("the batch's item");
            let run = native::run(&leaf, menu, &[item]).expect("the leaf");
            let (proof, shape) = stand_in(echo, &leaf, &run.journal);
            if !joins.contains(&shape) {
                joins.push(shape);
            }
            (proof, run.lists)
        })
        .collect();
    (children, joins)
}

/// A child's item: its stand-in block under `vk`, its lists, its sinks.
fn child<'a>(
    vk: &'a VerifyingKey,
    block: &'a BlockProof,
    lists: &'a NodeLists,
    sinks: Option<&'a [Sink]>,
) -> Item<'a> {
    Item::Child {
        vk,
        block,
        lists,
        sinks,
    }
}

/// **A closing join**: a node at layer 2 opens `ctx1` from the statement
/// and the key, takes the four leaves over as children, routing their
/// segments into `ctx1`, and closes the block to `close_segments`' claim,
/// no segment open, its setup claim the merge of every opening's below.
/// **A join of two pairs of leaves**, without the statement, carries the
/// four segments up, open, in order.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement and guests/echo four times"]
fn a_closing_join_takes_the_leaves_and_closes_the_block() {
    let setup = common::setup();
    let vk = &setup.vk;
    let (block, menu) = four_batches(&setup);
    let echo = echo_setup();
    let admitted = vec![echo.vk.identity];
    let (children, joins) = leaves(vk, &block, &menu, &echo, &admitted);
    let join = NodeInput {
        layer: 2,
        admitted: admitted.clone(),
    };
    let segments: Vec<Segment> = native_segments(vk, &block)
        .into_iter()
        .map(|(s, _)| s)
        .collect();
    let claim = close_segments(
        &admitted,
        vk,
        block.statement(),
        &common::roots_of(&block),
        &segments,
    )
    .expect("closes");

    let mut items = vec![Item::Open {
        vk,
        public: block.statement(),
    }];
    items.extend(children.iter().map(|c| child(&echo.vk, &c.0, &c.1, None)));
    items.push(Item::Close);
    let run = native::run(&join, &joins, &items).expect("the join closes the block");
    assert_eq!(run.lists.claims, [claim]);
    assert!(run.lists.segments.is_empty());
    let j = &run.journal;
    assert_eq!((j.layer, j.nblocks, j.nsegs), (2, 1, 0));
    assert_eq!(j.blocks, blocks_chain(&[claim]));
    check_setup_claim(vk, &j.setup).expect("the join's claim holds");

    // Without the statement the join carries the segments up, open.
    let items: Vec<Item> = children
        .iter()
        .map(|c| child(&echo.vk, &c.0, &c.1, None))
        .collect();
    let run = native::run(&join, &joins, &items).expect("the join carries the segments");
    assert_eq!(run.lists.segments, segments);
    assert_eq!(
        (run.journal.nsegs, run.journal.segs),
        (4, segments_chain(&segments))
    );
}

/// **A join's refusals**: a child not admitted; a child at the node's
/// layer; a child admitting another list; a segment routed away from the
/// context it closes; a child's list not its journal's chain.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement and guests/echo eight times"]
fn a_join_refuses_children_it_cannot_take() {
    let setup = common::setup();
    let vk = &setup.vk;
    let (block, menu) = four_batches(&setup);
    let echo = echo_setup();
    let admitted = vec![echo.vk.identity];
    let (children, mut joins) = leaves(vk, &block, &menu, &echo, &admitted);
    let first = &children[0];
    let at = |layer: u32, admitted: &[ProgramIdentity]| NodeInput {
        layer,
        admitted: admitted.to_vec(),
    };

    // Not admitted: leaves and join admit another identity alone.
    let other = vec![ProgramIdentity(digest(1))];
    let (strangers, theirs) = leaves(vk, &block, &menu, &echo, &other);
    joins.extend(theirs);
    let run = |join: &NodeInput, items: &[Item]| native::verdict(&native::run(join, &joins, items));
    let stranger = Item::Child {
        vk: &echo.vk,
        block: &strangers[0].0,
        lists: &strangers[0].1,
        sinks: None,
    };
    assert_eq!(run(&at(2, &other), &[stranger]), Err(open::NOT_ADMITTED));
    // At the child's layer.
    let item = child(&echo.vk, &first.0, &first.1, None);
    assert_eq!(run(&at(1, &admitted), &[item]), Err(open::CHILD_LAYER));
    // Another list: the join admits one more.
    let wider = vec![echo.vk.identity, ProgramIdentity(digest(1))];
    assert_eq!(run(&at(2, &wider), &[item]), Err(open::CHILD_FAM));
    // A segment of the block ctx1 holds, routed into segs.
    let open_item = Item::Open {
        vk,
        public: block.statement(),
    };
    let away = [Sink::Segs];
    let items = [
        open_item,
        child(&echo.vk, &first.0, &first.1, Some(&away)),
        Item::Close,
    ];
    assert_eq!(run(&at(2, &admitted), &items), Err(closing::RANGE));
    // A list not its chain.
    let mut moved = first.1.clone();
    moved.segments[0].read += Fp2::ONE;
    let item = child(&echo.vk, &first.0, &moved, None);
    assert_eq!(run(&at(2, &admitted), &[item]), Err(take::SEGMENTS_CHAIN));
    // The child unaltered carries its segment up.
    let item = child(&echo.vk, &first.0, &first.1, None);
    assert!(native::run(&at(2, &admitted), &joins, &[item]).is_ok());
}

// ---------------------------------------------------------------------------
// The joins over proved leaves (`recursion::prove_leaf`)
// ---------------------------------------------------------------------------

/// The add/sub statement's profile, every family of its config at its count
/// (`Profile::of`), and the statement in runs of one: four batches, each its
/// shard alone, unpadded, as blocks now open (`docs/spec/proof.md` §5.1).
fn padded_batches(setup: &ProverSetup) -> (BlockProof, Profile) {
    let io = common::empty_io();
    let archive = common::archive_of(&setup.program, &io);
    let counts = prover::statement_inputs(setup, &archive)
        .expect("the statement")
        .shard_counts;
    let profile = Profile::of(&setup.vk.config, &counts);
    let block = common::streamed_k(setup, &io, common::ALONE);
    assert_eq!(block.openings.len(), 4, "a block in four batches");
    (block, profile)
}

/// The class the leaves and the joins over them are proved in: `N20`, a join
/// of 7 in `docs/spec/orchestration.md` §1's table, its menu its node shape
/// and `profile`, so one image's table holds the leaves' programs, a join's
/// over their proofs, and `ctx1`'s, which closes the block.
fn leaf_node(profile: &Profile) -> NodeSetup {
    let menu = Menu::new(&[Class::N20], std::slice::from_ref(profile));
    let t = recursion::table(Class::N20, &menu).unwrap_or_else(|e| panic!("N20's table: {e}"));
    NodeSetup::new(t).unwrap_or_else(|e| panic!("N20's image: {e}"))
}

/// Batch `k`'s leaf, proved by `prove_leaf` in `node` admitting `admitted`
/// and verified at layer 1.
fn proved_leaf(
    node: &NodeSetup,
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &BlockProof,
    k: usize,
) -> recursion::NodeProof {
    let item = Item::batch_of(vk, block, k).expect("the batch's item");
    prove_leaf(node, admitted, &[item], common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("leaf {k}: {e}"))
}

/// The four leaves of [`padded_batches`]' block, proved in `node` admitting
/// `admitted`, each a child for a join: its block and its lists, its one
/// segment `segment_of_batch`'s and its journal's setup claim the batch's.
fn proved_leaves(
    node: &NodeSetup,
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &BlockProof,
) -> Vec<(BlockProof, NodeLists)> {
    let want = native_segments(vk, block);
    (0..4)
        .map(|k| {
            let leaf = proved_leaf(node, admitted, vk, block, k);
            assert_eq!(
                leaf.lists.segments,
                std::slice::from_ref(&want[k].0),
                "leaf {k}'s segment"
            );
            assert!(leaf.lists.claims.is_empty(), "leaf {k} closes nothing");
            assert_eq!(leaf.journal.setup, want[k].1, "leaf {k}'s setup claim");
            (leaf.block, leaf.lists)
        })
        .collect()
}

/// **A closing join over proved leaves**: [`a_closing_join_takes_the_leaves_
/// and_closes_the_block`] with each batch's leaf proved in `N20` by
/// `prove_leaf` where `guests/echo` stood in. A node at layer 2 of `N20`'s
/// menu opens `ctx1` from the statement and the key, takes the four leaves
/// over, routing their segments into `ctx1`, and closes the block to
/// `close_segments`' claim, no segment open, its setup claim holding; a join
/// of the four without the statement carries the segments up, open.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement (3.9 GB), sets up N20's image and proves four N20 leaves, an N20 node is about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn a_closing_join_takes_proved_leaves_and_closes_the_block() {
    let setup = common::setup();
    let vk = &setup.vk;
    let (block, profile) = padded_batches(&setup);
    let node = leaf_node(&profile);
    let admitted = vec![node.identity()];
    let children = proved_leaves(&node, &admitted, vk, &block);
    let joins = node.table.shapes();
    let join = NodeInput {
        layer: 2,
        admitted: admitted.clone(),
    };
    let segments: Vec<Segment> = native_segments(vk, &block)
        .into_iter()
        .map(|(s, _)| s)
        .collect();
    let claim = close_segments(
        &admitted,
        vk,
        block.statement(),
        &common::roots_of(&block),
        &segments,
    )
    .expect("closes");

    let mut items = vec![Item::Open {
        vk,
        public: block.statement(),
    }];
    items.extend(children.iter().map(|c| child(node.vk(), &c.0, &c.1, None)));
    items.push(Item::Close);
    let run = native::run(&join, &joins, &items).expect("the join closes the block");
    assert_eq!(run.lists.claims, [claim]);
    assert!(run.lists.segments.is_empty());
    let j = &run.journal;
    assert_eq!((j.layer, j.nblocks, j.nsegs), (2, 1, 0));
    assert_eq!(j.blocks, blocks_chain(&[claim]));
    check_setup_claim(vk, &j.setup).expect("the join's claim holds");

    // Without the statement the join carries the segments up, open.
    let items: Vec<Item> = children
        .iter()
        .map(|c| child(node.vk(), &c.0, &c.1, None))
        .collect();
    let run = native::run(&join, &joins, &items).expect("the join carries the segments");
    assert_eq!(run.lists.segments, segments);
    assert_eq!(
        (run.journal.nsegs, run.journal.segs),
        (4, segments_chain(&segments))
    );
}

/// **A join's refusals of proved leaves**: [`a_join_refuses_children_it_
/// cannot_take`] over leaves proved by `prove_leaf`: a leaf admitting
/// another list, in a join admitting that list, which does not hold the
/// leaf's identity; a leaf at the join's layer; a join admitting one more
/// identity than its leaves; a segment routed away from the context it
/// closes; a leaf's list not its journal's chain. The leaf unaltered is
/// taken.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement (3.9 GB), sets up N20's image and proves five N20 leaves, an N20 node is about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn a_join_refuses_proved_leaves_it_cannot_take() {
    let setup = common::setup();
    let vk = &setup.vk;
    let (block, profile) = padded_batches(&setup);
    let node = leaf_node(&profile);
    let admitted = vec![node.identity()];
    let children = proved_leaves(&node, &admitted, vk, &block);
    let joins = node.table.shapes();
    let first = &children[0];
    let at = |layer: u32, admitted: &[ProgramIdentity]| NodeInput {
        layer,
        admitted: admitted.to_vec(),
    };
    let run = |join: &NodeInput, items: &[Item]| native::verdict(&native::run(join, &joins, items));

    // Not admitted: a leaf and a join admitting another identity alone.
    let other = vec![ProgramIdentity(digest(1))];
    let stranger = proved_leaf(&node, &other, vk, &block, 0);
    let item = child(node.vk(), &stranger.block, &stranger.lists, None);
    assert_eq!(run(&at(2, &other), &[item]), Err(open::NOT_ADMITTED));
    // At the child's layer.
    let item = child(node.vk(), &first.0, &first.1, None);
    assert_eq!(run(&at(1, &admitted), &[item]), Err(open::CHILD_LAYER));
    // Another list: the join admits one more.
    let wider = vec![node.identity(), ProgramIdentity(digest(1))];
    assert_eq!(run(&at(2, &wider), &[item]), Err(open::CHILD_FAM));
    // A segment of the block ctx1 holds, routed into segs.
    let open_item = Item::Open {
        vk,
        public: block.statement(),
    };
    let away = [Sink::Segs];
    let items = [
        open_item,
        child(node.vk(), &first.0, &first.1, Some(&away)),
        Item::Close,
    ];
    assert_eq!(run(&at(2, &admitted), &items), Err(closing::RANGE));
    // A list not its chain.
    let mut moved = first.1.clone();
    moved.segments[0].read += Fp2::ONE;
    let item = child(node.vk(), &first.0, &moved, None);
    assert_eq!(run(&at(2, &admitted), &[item]), Err(take::SEGMENTS_CHAIN));
    // The leaf unaltered carries its segment up.
    let item = child(node.vk(), &first.0, &first.1, None);
    assert!(native::run(&at(2, &admitted), &joins, &[item]).is_ok());
}

/// **A closing join over proved leaves, proved** (`docs/spec/
/// orchestration.md` §2.1, `docs/spec/proof.md` §10.4): the closing join of
/// [`a_closing_join_takes_proved_leaves_and_closes_the_block`] proved in
/// `N20` at layer 2 by `prove_node`, and verified there: its journal the
/// native run's, its one claim `close_segments`', no segment open; and
/// `verify_final`, admitting `N20`'s identity, accepts it with that claim,
/// the setup claim every opening below merged into holding.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement (3.9 GB), sets up N20's image and proves five N20 nodes, an N20 node is about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn a_closing_join_over_proved_leaves_is_a_final_proof() {
    let setup = common::setup();
    let vk = &setup.vk;
    let (block, profile) = padded_batches(&setup);
    let node = leaf_node(&profile);
    let admitted = vec![node.identity()];
    let children = proved_leaves(&node, &admitted, vk, &block);
    let segments: Vec<Segment> = native_segments(vk, &block)
        .into_iter()
        .map(|(s, _)| s)
        .collect();
    let claim = close_segments(
        &admitted,
        vk,
        block.statement(),
        &common::roots_of(&block),
        &segments,
    )
    .expect("closes");

    let join = NodeInput {
        layer: 2,
        admitted: admitted.clone(),
    };
    let mut items = vec![Item::Open {
        vk,
        public: block.statement(),
    }];
    items.extend(children.iter().map(|c| child(node.vk(), &c.0, &c.1, None)));
    items.push(Item::Close);
    let proof = prove_node(&node, &join, &items, common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the join: {e}"));
    proof
        .verify(node.vk())
        .unwrap_or_else(|e| panic!("the join verifies at layer 2: {e}"));
    assert_eq!(proof.lists.claims, [claim]);
    assert!(proof.lists.segments.is_empty());
    let j = &proof.journal;
    assert_eq!((j.layer, j.fam, j.nblocks, j.nsegs), (2, join.fam(), 1, 0));
    let claims = verifier::verify_final(
        &admitted,
        node.vk(),
        &proof.block,
        proof.public(),
        proof.lists.claims.iter().copied().map(Ok),
    )
    .unwrap_or_else(|e| panic!("the join is a final proof: {e}"));
    assert_eq!(claims, 1);
}
