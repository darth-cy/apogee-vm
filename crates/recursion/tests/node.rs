//! The node (`docs/spec/recursion.md` §3, §4): `START`, `FLIP`, `FINISH`,
//! `CLOSE`, `BATCH_BEGIN`, `BATCH_END` and `MERGE` on synthetic ledgers,
//! natively, each refusal with its class; every node program emitted under
//! its spec (§6.3, L2–L5), the shared parts of §6.4 among them — `SHARD`,
//! `SHARD_END`, `PROFILE`, `GROUP`, `TERMINAL` and the response's walk —
//! each smaller than the whole program it shares a part of; and the node's
//! native run held to `verifier::verify_block` on a proved block (check 1
//! of §6.6), a padded batch among them, with the mask's and the kinds'
//! refusals (§5.1) and `Refusal::Menu`, `#[ignore]`d with the proving
//! suites.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::family;
use constants::guest_memory::{ADVICE_ORIGIN, PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use pcs_verify::params::Grouping;
use pcs_verify::SetupClaim;
use prover::{BatchCut, ProverSetup};
use recursion::builder::{At, Builder, LANE_BYTES};
use recursion::emit::{self, EmitError, Spec, Stores};
use recursion::native::{self, Item, Refusal};
use recursion::node::batch::{self as steps, stage};
use recursion::node::{self, specs, Blob, Layout, Node, JOURNAL_LANES};
use recursion::programs::frame::Cursor;
use recursion::programs::frame::{self, native_lanes, Context, Record, BASE, NODE};
use recursion::programs::opening::terms::profile_len;
use recursion::programs::opening::{self, Kind, Passed, Pending, Root};
use recursion::programs::response::PIECES;
use recursion::programs::shard;
use recursion::programs::shard::Batch;
use recursion::programs::terminal::{self, Term};
use recursion::table::names;
use recursion::{Fail, Native, Tape};
use transcript::{Digest, RATE, WIDTH};
use verifier_core::node::closing;
use verifier_core::{
    blocks_chain, blocks_link, commitment_digest, derive_global_phase, public_io_words,
    seal as seal_of, verify_shard_local, BlockClaim, BlockProof, NodeInput, NodeJournal,
    ProgramIdentity, VerifyError, ZERO_DIGEST,
};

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

/// A native back end whose `LEDGER_IN` holds `seal(LEDGER, r)`.
fn ledger_at(r: &Record<Fp>) -> Native {
    let mut n = Native::new(Tape::default());
    let sigma = seal_of(seal::LEDGER, &r.lanes());
    for (j, &x) in sigma.iter().enumerate() {
        n.poke_lane(layout().ledger.input + LANE_BYTES * j as u32, x);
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

fn input(count: usize) -> NodeInput {
    NodeInput {
        layer: 2,
        admitted: (1..=count as u64)
            .map(|k| ProgramIdentity(digest(k)))
            .collect(),
    }
}

fn record(phase: u64, node: &[Fp], ctx: [&[Fp]; 2], batch: &[Fp]) -> Record<Fp> {
    let s = |kind, lanes: &[Fp]| match lanes.is_empty() {
        true => ZERO_DIGEST,
        false => seal_of(kind, lanes),
    };
    Record {
        phase: Fp::from_u64(phase),
        node: s(seal::NODE, node),
        ctx: [s(seal::CONTEXT, ctx[0]), s(seal::CONTEXT, ctx[1])],
        batch: s(seal::BATCH, batch),
    }
}

// ---------------------------------------------------------------------------
// START
// ---------------------------------------------------------------------------

/// `START` over the public input window `words`: `LEDGER_IN` after it.
fn start(words: &[u32]) -> Result<Native, Fail> {
    let l = layout();
    let mut n = Native::new(Tape::default());
    for (i, &w) in words.iter().enumerate().take(2 * node::INPUT_LANES) {
        n.poke(PUBLIC_INPUT_ORIGIN + 4 * i as u32, w);
    }
    let frames = l.prover_lanes();
    let mut advice = ((4 + 8 * frames) as u32).to_le_bytes().to_vec();
    advice.extend(vec![0u8; 8 * frames]);
    n.tape_mut().advice = advice;
    n.call("START", ADVICE_ORIGIN + 4, |b| node::start(b, &l))?;
    Ok(n)
}

/// §4.6: `START` stores `Σ_0`, the seal of `R_0` over the node blob of the
/// input's layer and `fam`, at every count.
#[test]
fn start_seals_the_first_record_of_its_input() {
    for count in [1, 3, 16] {
        let i = input(count);
        let n = start(&public_io_words(&i.to_bytes())).expect("START accepts a node input");
        let want = seal_of(
            seal::LEDGER,
            &frame::initial_record(&frame::initial_node(i.layer, &i.fam())).lanes(),
        );
        for (j, &lane) in want.iter().enumerate() {
            let at = layout().ledger.input + LANE_BYTES * j as u32;
            assert_eq!(n.peek_lane(at), lane.to_u64(), "count {count}, lane {j}");
        }
    }
}

/// §1.1: `START` refuses what `NodeInput::from_bytes` refuses: another
/// length, a layer of 0 or 256, a count of 0 or 17, an identity past the
/// count.
#[test]
fn start_refuses_what_a_node_input_refuses() {
    let words = public_io_words(&input(3).to_bytes());
    let with = |at: usize, w: u32| {
        let mut words = words.clone();
        words[at] = w;
        words
    };
    // Words: 0 the length, 1 the layer, 2 … 257 the slots, 258 the count.
    let cases = [
        (with(0, 1028), node::INPUT_LENGTH),
        (with(1, 0), node::LAYER),
        (with(1, 256), node::LAYER),
        (with(258, 0), node::COUNT),
        (with(258, 17), node::COUNT),
        (with(259, 1), node::COUNT),
        (with(2 + 3 * 16, 1), node::PAST_COUNT),
        (with(257, 9), node::PAST_COUNT),
    ];
    for (words, want) in cases {
        assert_eq!(class(start(&words)), want);
    }
}

// ---------------------------------------------------------------------------
// FLIP and FINISH
// ---------------------------------------------------------------------------

#[test]
fn flip_copies_ledger_out_into_ledger_in() {
    let l = layout().ledger;
    let mut n = Native::new(Tape::default());
    for j in 0..RATE as u32 {
        n.poke_lane(l.output + 8 * j, Fp::from_u64(40 + u64::from(j)));
    }
    call(&mut n, &[], |b| node::flip(b, &l)).expect("FLIP");
    for j in 0..RATE as u32 {
        assert_eq!(n.peek_lane(l.input + 8 * j), 40 + u64::from(j));
    }
}

fn claim() -> SetupClaim {
    SetupClaim {
        rho: core::array::from_fn(|i| x(10 + i as u64)),
        s: x(40),
    }
}

/// A node blob that took one block and holds `claim()`.
fn node_blob(items: u64, claim: &SetupClaim) -> Vec<Fp> {
    let i = input(3);
    let mut n = frame::initial_node(i.layer, &i.fam());
    let mut v = Node::from_lanes(&n);
    v.items = Fp::from_u64(items);
    v.claim = seal_of(seal::CLAIM, &node::claim_lanes(claim));
    v.nblocks = Fp::ONE;
    v.blocks = digest(5);
    n = v.lanes();
    n
}

fn finish(r: &Record<Fp>, node_lanes: &[Fp], claim: &[Fp]) -> Result<Native, Fail> {
    let l = layout().ledger;
    let mut n = ledger_at(r);
    let mut data = r.lanes();
    data.extend_from_slice(node_lanes);
    data.extend_from_slice(claim);
    call(&mut n, &data, |b| node::finish(b, &l))?;
    Ok(n)
}

/// §4.6, §1.2: `FINISH` writes the journal of the node blob and the claim
/// behind the length word, as `NodeJournal::to_bytes` lays it.
#[test]
fn finish_writes_the_journal() {
    let c = claim();
    let n_lanes = node_blob(1, &c);
    let r = record(phase::IDLE, &n_lanes, [&[], &[]], &[]);
    let n = finish(&r, &n_lanes, &node::claim_lanes(&c)).expect("FINISH");
    let bytes: Vec<u8> = (0..JOURNAL_LANES as u32)
        .flat_map(|j| n.peek_lane(PUBLIC_OUTPUT_ORIGIN + 8 * j).to_le_bytes())
        .collect();
    let i = input(3);
    let want = NodeJournal {
        fam: i.fam(),
        layer: i.layer,
        setup: c,
        nblocks: 1,
        blocks: digest(5),
        nsegs: 0,
        segs: ZERO_DIGEST,
    };
    assert_eq!(bytes[..4], 572u32.to_le_bytes());
    assert_eq!(bytes[4..], want.to_bytes()[..]);
}

/// `FINISH` refuses a node that took nothing, a claim not its blob's, an
/// open batch or context, and another phase.
#[test]
fn finish_refuses_what_is_not_a_finished_node() {
    let c = claim();
    let lanes = node::claim_lanes(&c);
    let idle = |n: &[Fp]| record(phase::IDLE, n, [&[], &[]], &[]);
    let none = node_blob(0, &c);
    assert_eq!(class(finish(&idle(&none), &none, &lanes)), node::NOTHING);
    let n = node_blob(1, &c);
    let mut other = lanes.clone();
    other[3] += Fp::ONE;
    assert_eq!(class(finish(&idle(&n), &n, &other)), frame::BLOB);
    let open = record(phase::IDLE, &n, [&[Fp::ONE], &[]], &[]);
    assert_eq!(class(finish(&open, &n, &lanes)), frame::ORDER);
    let batch = record(phase::BATCH, &n, [&[], &[]], &[Fp::ONE]);
    assert_eq!(class(finish(&batch, &n, &lanes)), frame::ORDER);
    let mut stale = idle(&n);
    stale.node[0] += Fp::ONE;
    let mut m = ledger_at(&idle(&n));
    let mut data = stale.lanes();
    data.extend_from_slice(&n);
    data.extend_from_slice(&lanes);
    assert_eq!(
        class(call(&mut m, &data, |b| node::finish(b, &layout().ledger))),
        frame::LEDGER
    );
}

// ---------------------------------------------------------------------------
// CLOSE
// ---------------------------------------------------------------------------

/// A `BASE` context every check of `CLOSE` passes: the cursor at `(5,
/// h_star)`, both strings seen, `R_b·P_read = 3·4 = 2·6 = W_b·P_write`.
fn closed_context() -> Context<Fp2> {
    let base = |k: u64| Fp2::from(Fp::from_u64(k));
    Context {
        kind: base(BASE),
        layer: base(0),
        identity: d2(&digest(1)),
        io: d2(&digest(2)),
        glob: core::array::from_fn(|j| x(j as u64)),
        n: base(5),
        h_star: d2(&digest(3)),
        next: base(5),
        chain: d2(&digest(3)),
        products: [base(4), base(6)],
        factors: [base(2), base(3)],
        d_in: d2(&digest(6)),
        d_out: d2(&digest(7)),
        seen: [base(1), base(1)],
        child: [base(0); RATE],
    }
}

fn close(ctx: &Context<Fp2>) -> Result<recursion::node::Left<Fp2>, Fail> {
    let c = claim();
    let n = node_blob(1, &c);
    let ctx = native_lanes(&ctx.lanes());
    let r = record(phase::IDLE, &n, [&ctx, &[]], &[]);
    let mut m = ledger_at(&r);
    let mut data = r.lanes();
    data.extend_from_slice(&ctx);
    data.extend_from_slice(&n);
    call(&mut m, &data, |b| node::close(b, &layout().ledger, 0))
}

/// §4.4: `CLOSE(0)` of a context every closing check passes appends its
/// `(identity, io)` to `blocks`, counts it, and closes the context.
#[test]
fn close_appends_the_block_claim() {
    let left = close(&closed_context()).expect("CLOSE");
    let (_, lanes) = left
        .blobs
        .iter()
        .find(|(b, _)| *b == Blob::Node)
        .expect("CLOSE rewrites the node blob");
    let n = Node::from_lanes(&native_lanes(lanes));
    let claim = BlockClaim {
        identity: ProgramIdentity(digest(1)),
        io: digest(2),
    };
    assert_eq!(n.blocks, blocks_link(&digest(5), &claim));
    assert_eq!((n.nblocks, n.items), (Fp::from_u64(2), Fp::from_u64(2)));
    assert_eq!(left.record.ctx[0], [Fp2::ZERO; RATE]);
}

/// `CLOSE` refuses with closing's classes (`docs/spec/proof.md` §10.3).
#[test]
fn close_refuses_with_closings_classes() {
    type Edit = fn(&mut Context<Fp2>);
    let cases: [(Edit, VerifyError); 7] = [
        (|c| c.next = Fp2::from(Fp::from_u64(4)), closing::RANGE),
        (|c| c.chain[0] += Fp2::ONE, closing::CHAIN),
        (|c| c.seen[0] = Fp2::ZERO, closing::INPUT_ONCE),
        (
            |c| c.seen[1] = Fp2::from(Fp::from_u64(2)),
            closing::OUTPUT_ONCE,
        ),
        (|c| c.products[0] += Fp2::ONE, closing::UNRECONCILED),
        (
            |c| {
                c.products = [Fp2::ZERO; 2];
            },
            closing::UNRECONCILED,
        ),
        (|c| c.kind = Fp2::from(Fp::from_u64(NODE)), frame::ORDER),
    ];
    for (edit, want) in cases {
        let mut c = closed_context();
        edit(&mut c);
        assert_eq!(class(close(&c)), want);
    }
}

// ---------------------------------------------------------------------------
// BATCH_BEGIN, BATCH_END, MERGE
// ---------------------------------------------------------------------------

/// A batch at its end whose segment `closed_context()`, its cursor moved
/// back to `a = 2`, takes: the input carried, the output not.
fn ended(ctx: &Context<Fp2>) -> Batch<Fp2> {
    let base = |k: u64| Fp2::from(Fp::from_u64(k));
    let mut input = [Fp2::ZERO; 1 + RATE];
    input[0] = Fp2::ONE;
    input[1..].copy_from_slice(&ctx.d_in);
    Batch {
        stage: base(stage::END),
        a: base(2),
        b: base(5),
        s: base(5),
        identity: ctx.identity,
        glob: ctx.glob,
        chain_a: d2(&digest(8)),
        chain: d2(&digest(3)),
        products: [base(2), base(3)],
        claims: d2(&digest(9)),
        strings: [input, [Fp2::ZERO; 1 + RATE]],
        pending: [Fp2::ZERO; RATE],
        sponge: [Fp2::ZERO; 1 + WIDTH],
    }
}

fn open_context() -> Context<Fp2> {
    let base = |k: u64| Fp2::from(Fp::from_u64(k));
    Context {
        next: base(2),
        chain: d2(&digest(8)),
        products: [base(2), base(2)],
        seen: [base(0), base(1)],
        ..closed_context()
    }
}

fn batch_end(batch: &Batch<Fp2>, ctx: &Context<Fp2>) -> Result<recursion::node::Left<Fp2>, Fail> {
    let b = native_lanes(&batch.lanes());
    let c = native_lanes(&ctx.lanes());
    let r = record(phase::BATCH, &node_blob(1, &claim()), [&c, &[]], &b);
    let mut m = ledger_at(&r);
    let mut data = r.lanes();
    data.extend_from_slice(&b);
    data.extend_from_slice(&c);
    call(&mut m, &data, |bd| {
        steps::batch_end(bd, &layout().ledger, 0)
    })
}

/// §4.3 item 4: `BATCH_END(0)` takes the segment into `ctx0` — the cursor
/// moved to `(b, h_b)`, the input seen, the products multiplied in — and
/// the context then closes (`closed_context`).
#[test]
fn batch_end_takes_the_segment_into_its_context() {
    let left = batch_end(&ended(&open_context()), &open_context()).expect("BATCH_END");
    let (_, lanes) = left
        .blobs
        .iter()
        .find(|(b, _)| *b == Blob::Ctx(0))
        .expect("the context");
    assert_eq!(Context::from_lanes(&native_lanes(lanes)), closed_context());
    assert_eq!(left.record.batch, [Fp2::ZERO; RATE]);
    assert_eq!(left.record.phase, Fp2::from(Fp::from_u64(phase::IDLE)));
}

/// `BATCH_END` refuses a segment its context does not take, with closing's
/// per-segment classes, and a batch not at its end.
#[test]
fn batch_end_refuses_with_the_per_segment_classes() {
    type Edit = fn(&mut Batch<Fp2>);
    let cases: [(Edit, VerifyError); 7] = [
        (|b| b.identity[2] += Fp2::ONE, closing::IDENTITY),
        (|b| b.glob[5] += Fp2::ONE, closing::GLOB),
        (|b| b.a = Fp2::from(Fp::from_u64(3)), closing::RANGE),
        (|b| b.chain_a[7] += Fp2::ONE, closing::CHAIN),
        (|b| b.strings[0][4] += Fp2::ONE, closing::INPUT),
        (
            |b| {
                b.strings[1][0] = Fp2::ONE;
                b.strings[1][1..].copy_from_slice(&d2(&digest(7)));
            },
            closing::OUTPUT_ONCE,
        ),
        (
            |b| b.stage = Fp2::from(Fp::from_u64(stage::MERGE)),
            frame::ORDER,
        ),
    ];
    for (edit, want) in cases {
        let mut b = ended(&open_context());
        edit(&mut b);
        assert_eq!(class(batch_end(&b, &open_context())), want);
    }
    // A string seen before is not carried again.
    let mut seen = open_context();
    seen.seen[0] = Fp2::ONE;
    assert_eq!(
        class(batch_end(&ended(&open_context()), &seen)),
        closing::INPUT_ONCE
    );
}

/// `BATCH_BEGIN` opens a batch whose blob is `shard::run::begin`'s, and
/// refuses a batch open, another phase, and a range of 0 or 257 shards.
#[test]
fn batch_begin_opens_the_shards_stage() {
    let glob = verifier_core::GlobalChallenges {
        memory: core::array::from_fn(|j| x(j as u64)),
        digest: x(9),
    };
    let begin = |r: &Record<Fp>, a: u32, end: u32| {
        let mut m = ledger_at(r);
        let mut data = r.lanes();
        data.extend_from_slice(&digest(1));
        for v in glob.memory.iter().chain([&glob.digest]) {
            data.extend([v.c0, v.c1]);
        }
        data.extend([Fp::from_u64(a.into()), Fp::from_u64(end.into())]);
        data.extend_from_slice(&digest(8));
        call(&mut m, &data, |b| steps::batch_begin(b, &layout().ledger))
    };
    let n = node_blob(1, &claim());
    let idle = record(phase::IDLE, &n, [&[Fp::ONE], &[]], &[]);
    let left = begin(&idle, 2, 5).expect("BATCH_BEGIN");
    let (_, lanes) = left
        .blobs
        .iter()
        .find(|(b, _)| *b == Blob::Batch)
        .expect("the batch blob");
    let want = recursion::programs::shard::run::begin(&digest(1), &glob, [2, 5], &digest(8));
    assert_eq!(native_lanes(lanes), want);
    assert_eq!(class(begin(&idle, 5, 5)), steps::BATCH_LEN);
    assert_eq!(class(begin(&idle, 2, 259)), steps::BATCH_LEN);
    let open = record(phase::IDLE, &n, [&[], &[]], &[Fp::ONE]);
    assert_eq!(class(begin(&open, 2, 5)), frame::ORDER);
    let other = record(phase::OPEN_0, &n, [&[], &[]], &[]);
    assert_eq!(class(begin(&other, 2, 5)), frame::ORDER);
}

/// §4.5: `MERGE(first)` refuses a node that holds a claim; `MERGE` a
/// running claim not the node's.
#[test]
fn merge_refuses_a_first_claim_twice_and_a_running_claim_not_the_nodes() {
    let c = claim();
    let n = node_blob(1, &c);
    let mut batch = ended(&open_context());
    batch.stage = Fp2::from(Fp::from_u64(stage::MERGE));
    let p = node::claim_lanes(&c);
    batch.pending = d2(&seal_of(seal::BATCH, &p));
    let b = native_lanes(&batch.lanes());
    let r = record(phase::BATCH, &n, [&[], &[]], &b);
    let mut data = r.lanes();
    data.extend_from_slice(&b);
    data.extend_from_slice(&p);
    data.extend_from_slice(&n);
    let mut m = ledger_at(&r);
    let first = call(&mut m, &data, |bd| steps::merge(bd, &layout().ledger, true));
    assert_eq!(class(first), frame::ORDER);
    let mut other = node::claim_lanes(&c);
    other[0] += Fp::ONE;
    data.extend_from_slice(&other);
    data.extend(vec![Fp::ZERO; 2 * 2 * pcs_verify::SETUP_VARS + 2]);
    let mut m = ledger_at(&r);
    let running = call(&mut m, &data, |bd| {
        steps::merge(bd, &layout().ledger, false)
    });
    assert_eq!(class(running), frame::BLOB);
}

// ---------------------------------------------------------------------------
// The RX back end: each program under its spec
// ---------------------------------------------------------------------------

/// §6.3, L2–L5: every node program of a fixed shape is admitted under its
/// spec — `START`'s frames exempt, every other store anchored, op 0 the
/// load L2 names.
#[test]
fn the_node_programs_are_admitted_under_their_specs() {
    let l = layout();
    let ledger = l.ledger;
    let phase = specs::phase(&ledger);
    emit::program("START", &specs::start(&l), |b| node::start(b, &l)).expect("START");
    emit::program("FLIP", &specs::flip(&ledger), |b| node::flip(b, &ledger)).expect("FLIP");
    emit::program("FINISH", &specs::finish(&ledger), |b| {
        node::finish(b, &ledger)
    })
    .expect("FINISH");
    emit::program("CLOSE", &phase, |b| {
        node::close(b, &ledger, 0);
    })
    .expect("CLOSE");
    emit::program("BATCH_BEGIN", &phase, |b| {
        steps::batch_begin(b, &ledger);
    })
    .expect("BATCH_BEGIN");
    emit::program("BATCH_END", &phase, |b| {
        steps::batch_end(b, &ledger, 0);
    })
    .expect("BATCH_END");
    for first in [true, false] {
        emit::program("MERGE", &phase, |b| {
            steps::merge(b, &ledger, first);
        })
        .expect("MERGE");
    }
}

/// The batch shape the shared parts are emitted for: a shard of `M` and `S`,
/// then one of all three groups; its root, under `Grouping::Shard`.
fn shape() -> Root {
    let kinds = [
        Kind {
            num_vars: 12,
            columns: [3, 0, 2],
        },
        Kind {
            num_vars: 13,
            columns: [3, 1, 2],
        },
    ];
    Root::new(&kinds, Grouping::Shard).expect("a table plans it")
}

/// §6.3, L2–L5, for the shared parts of §6.4: `SHARD(f, h)` of a window
/// family and of a public window, `SHARD_END` at its four positions,
/// `ROOT` at its four, `PROFILE`, every `GROUP` and `ROOT_END` of a shape,
/// its tail's `FOLD`s and `TERMINAL`, and the response's walk, `RESPONSE`
/// at each piece and `RESPONSE_END` at each remainder: each admitted under
/// the phase spec, op 0 the ledger load, its one store last and anchored.
#[test]
fn the_shared_parts_are_admitted_under_their_specs() {
    let ledger = layout().ledger;
    let phase = specs::phase(&ledger);
    for (f, h) in [(family::INIT_TEARDOWN, 16), (family::PUBLIC_INPUT, 12)] {
        let c = constraints::family_circuit(f, h).expect("a registered circuit");
        emit::program("SHARD", &phase, |b| {
            shard::shard(b, &ledger, &c);
        })
        .unwrap_or_else(|e| panic!("SHARD({f}, 2^{h}): {e}"));
    }
    for at in [2, 4, 6, 8] {
        emit::program("SHARD_END", &phase, |b| {
            shard::shard_end(b, &ledger, at);
        })
        .unwrap_or_else(|e| panic!("SHARD_END({at}): {e}"));
    }
    let root = shape();
    for at in [2, 4, 6, 8] {
        emit::program("ROOT", &phase, |b| {
            steps::root(b, &ledger, &root, at);
        })
        .unwrap_or_else(|e| panic!("ROOT({at}): {e}"));
    }
    emit::program("PROFILE", &phase, |b| {
        steps::profile(b, &ledger, &root);
    })
    .expect("PROFILE");
    for g in 0..root.groups() {
        emit::program("GROUP", &phase, |b| {
            steps::group(b, &ledger, &root, g);
        })
        .unwrap_or_else(|e| panic!("GROUP({g}): {e}"));
    }
    emit::program("ROOT_END", &phase, |b| {
        steps::root_end(b, &ledger, &root);
    })
    .expect("ROOT_END");
    let schedule = root.plan.schedule.clone();
    for h in 1..schedule.folds() {
        emit::program("FOLD", &phase, |b| {
            steps::fold(b, &ledger, &schedule, h, 4);
        })
        .unwrap_or_else(|e| panic!("FOLD({h}): {e}"));
    }
    emit::program("TERMINAL", &phase, |b| {
        steps::terminal(b, &ledger, &schedule, 4);
    })
    .expect("TERMINAL");
    let (bits, k, _) = Term::new(&schedule).lanes();
    for n in PIECES {
        emit::program("RESPONSE", &phase, |b| {
            steps::response(b, &ledger, bits, n);
        })
        .unwrap_or_else(|e| panic!("RESPONSE({bits}, {n}): {e}"));
    }
    for r in 0..k {
        emit::program("RESPONSE_END", &phase, |b| {
            steps::response_end(b, &ledger, bits, r);
        })
        .unwrap_or_else(|e| panic!("RESPONSE_END({bits}, {r}): {e}"));
    }
}

/// `RX_ARITH` ops of a body emitted with no store.
fn arith(name: &str, body: impl FnOnce(&mut emit::Emit)) -> u64 {
    emit::program(name, &Spec::new(Stores::None), body)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .counts
        .arith
}

/// **What sharing saves** (§6.4): every `GROUP` of a shape reading
/// `PROFILE`'s profile holds fewer `RX_ARITH` ops than computing its own,
/// and `TERMINAL` with its response left to the walk fewer than the whole
/// terminal. The table holds the shared part once a root, a class and `k`.
#[test]
fn a_shared_part_takes_its_ops_out_of_the_programs_that_share_it() {
    let root = shape();
    let n = profile_len(&root.plan);
    for g in 0..root.groups() {
        let own = arith("GROUP, its own profile", |b| {
            let mut cur = Cursor(0);
            let mut p = Pending::load(b, &root.plan, &mut cur);
            opening::group(b, &root, g, &mut p, &mut cur);
        });
        let shared = arith("GROUP, the root's profile", |b| {
            let mut cur = Cursor(0);
            let mut p = Pending::load(b, &root.plan, &mut cur);
            let f = b.load_ext(cur.take(2 * n), n);
            opening::group_with(b, &root, g, &mut p, Some(&f), &mut cur);
        });
        assert!(shared < own, "GROUP({g}): {shared} ≥ {own}");
    }
    let schedule = root.plan.schedule.clone();
    let term = Term::new(&schedule);
    let whole = arith("the whole terminal", |b| {
        let mut cur = Cursor(0);
        let (mut sp, _) = b.restore_load(cur.take(16), 4, 8);
        let last = Passed::load(b, term.vars(), true, &mut cur);
        terminal::terminal(b, &term, &mut sp, &last, &mut cur);
    });
    let split = arith("TERMINAL's terminal", |b| {
        let mut cur = Cursor(0);
        let (sp, _) = b.restore_load(cur.take(16), 4, 8);
        let last = Passed::load(b, term.vars(), true, &mut cur);
        terminal::split(b, &term, sp, &last, &mut cur);
    });
    assert!(split < whole, "TERMINAL: {split} ≥ {whole}");
}

/// L2: a phase program whose op 0 loads anything but `LEDGER_IN` is
/// refused, though its one store is last and anchored.
#[test]
fn a_phase_program_whose_op_0_is_not_the_ledger_load_is_refused() {
    let ledger = layout().ledger;
    let r = emit::program("elsewhere", &specs::phase(&ledger), |b| {
        let x = b.load(At::Abs(ledger.output + 0x1000), RATE);
        b.store(ledger.output, &x);
    });
    assert_eq!(r.map(|_| ()), Err(EmitError::Op0 { at: ledger.input }));
}

// ---------------------------------------------------------------------------
// Check 1: the native run against verify_block, on a proved block
// ---------------------------------------------------------------------------

/// `guests/public-io`'s advice in its own suite.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// The public-io block, proved under a menu of one shape, its statement's
/// kinds: one batch, every position marked (`docs/spec/recursion.md`
/// §5.1); and that menu, the node's class's.
fn public_io() -> (ProverSetup, BlockProof, Vec<Vec<Kind>>) {
    let setup = common::public_io_setup();
    let io = common::public_io_io(&advice());
    let shape = common::statement_kinds(&setup, &io);
    let cut = BatchCut::for_leaf(vec![shape.clone()], BatchCut::DEFAULT);
    let block = common::streamed_cut(&setup, &io, cut);
    (setup, block, vec![shape])
}

/// The class's kind, with a `Constraint`'s layer and a `Lookup`'s channel,
/// and no `NonzeroExit` status (`docs/spec/recursion.md` §6.6).
fn kind(e: &VerifyError) -> (u8, u64) {
    match e {
        VerifyError::NonzeroExit { .. } => (0, 0),
        VerifyError::Statement(_) => (1, 0),
        VerifyError::Malformed(_) => (2, 0),
        VerifyError::Constraint { layer } => (3, *layer as u64),
        VerifyError::Lookup { channel } => (4, (*channel).into()),
        VerifyError::MemoryArgument(_) => (5, 0),
        VerifyError::Opening(_) => (6, 0),
    }
}

/// **Check 1 on an honest block**: the node accepts the block
/// `verify_block` accepts; its one claim is the block's `(identity, io)`, its
/// journal that claim's chain, no segment, and a setup claim that holds; its
/// calls run from `START` to `FINISH`, a `FLIP` after every phase call.
#[test]
#[ignore = "a 2^20 statement; run with --include-ignored --test-threads=1"]
fn a_proved_block_runs_as_verify_block() {
    let (setup, block, menu) = public_io();
    let (vk, public) = (&setup.vk, block.statement().clone());
    verifier::verify_block(vk, &block, &public, 0).expect("verify_block accepts it");
    let i = input(1);
    let run =
        native::run(&i, &menu, &[Item::Block { vk, block: &block }]).expect("the node accepts it");

    let claim = BlockClaim {
        identity: vk.identity,
        io: transcript::io_digest(&public.input, &public.output),
    };
    assert_eq!(run.lists.claims, [claim]);
    assert!(run.lists.segments.is_empty());
    let j = &run.journal;
    assert_eq!((j.fam, j.layer), (i.fam(), i.layer));
    assert_eq!((j.nblocks, j.blocks), (1, blocks_chain(&[claim])));
    assert_eq!((j.nsegs, j.segs), (0, ZERO_DIGEST));
    verifier_core::check_setup_claim(vk, &j.setup).expect("the node's claim holds");

    let names: Vec<&str> = run.calls.iter().map(|c| c.program.as_str()).collect();
    assert_eq!(names.first(), Some(&"START"));
    assert_eq!(names.last(), Some(&"FINISH"));
    for pair in names[1..names.len() - 1].chunks(2) {
        assert_ne!(pair[0], "FLIP");
        assert_eq!(pair[1], "FLIP");
    }
    let batches = block.openings().len();
    let count = |p: &str| names.iter().filter(|n| n.starts_with(p)).count();
    assert_eq!(count("BATCH_BEGIN"), batches);
    assert_eq!(count("MERGE(first)"), 1);
    assert_eq!(count("MERGE"), batches);
    assert_eq!(count("CLOSE(0)"), 1);
    // The shared parts (§6.4): a SHARD_END a SHARD, a PROFILE and a walk's
    // end a batch.
    let shards = block.shards.len();
    assert_eq!(count("SHARD("), shards);
    assert_eq!(count("SHARD_END("), shards);
    assert_eq!(count("PROFILE"), batches);
    assert_eq!(count("RESPONSE_END("), batches);
    // A GROUP a position of the batch's shape.
    assert_eq!(count("GROUP("), menu[0].len());
}

/// **Check 1 on tampered blocks**: a GKR round, a fold's nonce, the
/// terminal's merge and a range stage altered, the node refuses with
/// `verify_block`'s class; a statement root altered, which `verify_block`
/// refuses at B5 as `MemoryArgument`, the node refuses at `CLOSE` as
/// `Statement` (`docs/spec/recursion.md` §7).
#[test]
#[ignore = "a 2^20 statement; run with --include-ignored --test-threads=1"]
fn a_tampered_block_is_refused_as_verify_block_refuses_it() {
    let (setup, honest, menu) = public_io();
    let vk = &setup.vk;
    let i = input(1);
    let both = |block: &verifier_core::BlockProof| {
        let public = block.statement().clone();
        let native = verifier::verify_block(vk, block, &public, 0).map(|_| ());
        let node = native::verdict(&native::run(&i, &menu, &[Item::Block { vk, block }]));
        (native, node)
    };

    type Edit = fn(&mut verifier_core::BlockProof);
    let same: [Edit; 4] = [
        |b| b.shards[0].gkr.layers[0].rounds[0][0] += Fp2::ONE,
        |b| b.openings[0].opening.folds[0].nonce ^= 1,
        |b| b.openings[0].opening.terminal.merge.s += Fp2::ONE,
        |b| b.openings[0].opening.folds[0].range[0].claims[0] += Fp2::ONE,
    ];
    for (k, edit) in same.into_iter().enumerate() {
        let mut block = honest.clone();
        edit(&mut block);
        let (native, node) = both(&block);
        let (native, node) = (native.expect_err("refused"), node.expect_err("refused"));
        assert_eq!(
            kind(&native),
            kind(&node),
            "tamper {k}: {native:?} vs {node:?}"
        );
    }

    let mut block = honest.clone();
    block.statement.memory_roots[0][0] += Fp2::ONE;
    let (native, node) = both(&block);
    assert!(matches!(native, Err(VerifyError::MemoryArgument(_))));
    assert_eq!(node, Err(closing::CHAIN));
}

/// A refusal of the run's plan names `verify_block`'s class before any call:
/// a batch past the block's shards.
#[test]
#[ignore = "a 2^20 statement; run with --include-ignored --test-threads=1"]
fn a_batch_past_the_blocks_shards_has_no_advice() {
    let (setup, mut block, menu) = public_io();
    let n = block.shards.len() as u32;
    block.openings.last_mut().expect("a batch").end = n + 1;
    let r = native::run(
        &input(1),
        &menu,
        &[Item::Block {
            vk: &setup.vk,
            block: &block,
        }],
    );
    assert!(matches!(r, Err(Refusal::Plan(VerifyError::Statement(_)))));
}

// ---------------------------------------------------------------------------
// Batch shapes (§5.1): padding, the mask, the kinds in the links, the menu
// ---------------------------------------------------------------------------

/// The add/sub statement's block proved under a menu of one shape, its
/// statement's kinds and a second of its last kind after them: one batch,
/// its last position a padding shard (`docs/spec/proof.md` §5.3), as
/// `verifier/tests/batches.rs` proves it; and that shape.
fn padded() -> (ProverSetup, BlockProof, Vec<Kind>) {
    let setup = common::setup();
    let mut shape = common::statement_kinds(&setup, &common::empty_io());
    shape.push(*shape.last().expect("a shard"));
    let cut = BatchCut::for_leaf(vec![shape.clone()], BatchCut::DEFAULT);
    let block = common::streamed_cut(&setup, &common::empty_io(), cut);
    (setup, block, shape)
}

/// A recorded call's program re-run on `data`, its ledger at the `R` the
/// data begins with.
fn rerun<T>(data: &[Fp], body: impl FnOnce(&mut Native) -> T) -> Result<T, Fail> {
    let r = Record::from_lanes(&data[..Record::<Fp>::LANES]);
    call(&mut ledger_at(&r), data, body)
}

/// The data of a recorded call of `program`.
fn data_of(run: &native::Run, program: &str) -> Vec<Fp> {
    run.calls
        .iter()
        .find(|c| c.program == program)
        .unwrap_or_else(|| panic!("a call of {program}"))
        .data
        .clone()
}

/// The data of the call after one that left `left`: `R′`, then `blobs` in
/// order.
fn after(left: &node::Left<Fp2>, blobs: &[Blob]) -> Vec<Fp> {
    let mut data = left.record.map(|v| v.c0).lanes();
    for want in blobs {
        let (_, lanes) = left
            .blobs
            .iter()
            .find(|(b, _)| b == want)
            .expect("the blob");
        data.extend(native_lanes(lanes));
    }
    data
}

/// Where position `g`'s own lanes begin in its `GROUP` call's data: its
/// mask bit, then its point, values and payloads to the data's end.
fn own_at(root: &Root, g: usize, data: &[Fp]) -> usize {
    let kind = root.kinds[g];
    let payloads: usize = root.plan.inputs(g).iter().map(|&(c, l)| c * l).sum();
    data.len() - (1 + 2 * kind.num_vars as usize + 2 * kind.width() + payloads)
}

/// **A padded batch runs as `verify_block`** (check 1 of §6.6): a node whose
/// class's menu holds the shape accepts the block `verify_block` accepts, its
/// claim the block's and its setup claim one that holds, with a `GROUP` a
/// position, the padding position's among them, and a `SHARD` a shard.
/// **`Refusal::Menu`** (§5.1 item 6): a class whose menu lacks the shape,
/// and a batch under no shape, are refused before any call, though
/// `verify_block` accepts the one and may the other.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB"]
fn a_padded_batch_runs_as_verify_block_and_one_off_the_menu_is_refused() {
    let (setup, block, shape) = padded();
    let vk = &setup.vk;
    let opened = block.openings[0].shape.as_ref().expect("under a shape");
    assert_eq!(opened.kinds, shape);
    assert_eq!(opened.marked(), shape.len() - 1, "the last position padded");
    verifier::verify_block(vk, &block, block.statement(), 0).expect("verify_block accepts it");
    let i = input(1);
    let menu = vec![shape.clone()];
    let item = [Item::Block { vk, block: &block }];
    let run = native::run(&i, &menu, &item).expect("the node accepts it");
    let public = block.statement();
    let claim = BlockClaim {
        identity: vk.identity,
        io: transcript::io_digest(&public.input, &public.output),
    };
    assert_eq!(run.lists.claims, [claim]);
    verifier_core::check_setup_claim(vk, &run.journal.setup).expect("the node's claim holds");
    let count = |p: &str| {
        run.calls
            .iter()
            .filter(|c| c.program.starts_with(p))
            .count()
    };
    assert_eq!(count("GROUP("), shape.len(), "a GROUP a position");
    assert_eq!(count("SHARD("), block.shards.len(), "a SHARD a shard");

    // Off the menu, before START: another shape, no shape at all, a batch
    // under none.
    let fewer = vec![shape[..shape.len() - 1].to_vec()];
    let off = |r: Result<native::Run, Refusal>| r.map(|_| ());
    assert_eq!(
        off(native::run(&i, &fewer, &item)),
        Err(Refusal::Menu(Some(shape.clone())))
    );
    assert_eq!(
        off(native::run(&i, &[], &item)),
        Err(Refusal::Menu(Some(shape.clone())))
    );
    let mut bare = block.clone();
    bare.openings[0].shape = None;
    let r = native::run(&i, &menu, &[Item::Block { vk, block: &bare }]);
    assert_eq!(off(r.clone()), Err(Refusal::Menu(None)));
    assert_eq!(
        native::verdict(&r),
        Err(recursion::programs::open::run::MENU)
    );
}

/// **Every mask bit's twin, and a padding position's data not zero, are
/// refused** (§4.3 item 3, §5.1). On the block, a bit flipped no longer
/// embeds the batch: `verify_block` and the node both refuse it as
/// `Statement` (B3). In the advice, each `GROUP` re-run on its honest call's
/// data altered under the block's own O2a: a marked position's bit cleared
/// holds its shard's data to zero, `PADDING`; a bit of 2, `MASK`; the padding
/// position's bit set is taken, and `ROOT_END` refuses the bits taken as not
/// O2a's lanes, `MASK`; the padding position's point, a value or a payload
/// lane not zero, `PADDING`.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB"]
fn every_mask_bit_twin_and_nonzero_padding_are_refused() {
    let (setup, block, shape) = padded();
    let vk = &setup.vk;
    let (i, menu) = (input(1), vec![shape.clone()]);
    let last = shape.len() - 1;

    // The block's twins: B3, on both sides.
    for g in 0..shape.len() {
        let mut twin = block.clone();
        let mask = &mut twin.openings[0].shape.as_mut().expect("a shape").mask;
        mask[g] = !mask[g];
        let want = verifier::verify_block(vk, &twin, twin.statement(), 0).map(|_| ());
        let got = native::verdict(&native::run(&i, &menu, &[Item::Block { vk, block: &twin }]));
        assert!(
            matches!(want, Err(VerifyError::Statement(_))),
            "bit {g}: {want:?}"
        );
        assert!(
            matches!(got, Err(VerifyError::Statement(_))),
            "bit {g}: {got:?}"
        );
    }

    // The advice's twins.
    let run = native::run(&i, &menu, &[Item::Block { vk, block: &block }]).expect("accepted");
    let root = Root::new(&shape, Grouping::Shard).expect("a table plans it");
    let ledger = layout().ledger;
    for g in 0..last {
        let mut d = data_of(&run, &names::group(0, g));
        let at = own_at(&root, g, &d);
        assert_eq!(d[at], Fp::ONE, "position {g} marked");
        d[at] = Fp::ZERO;
        let got = rerun(&d, |b| steps::group(b, &ledger, &root, g));
        assert_eq!(class(got), opening::PADDING, "bit {g} cleared");
        d[at] = Fp::from_u64(2);
        let got = rerun(&d, |b| steps::group(b, &ledger, &root, g));
        assert_eq!(class(got), steps::MASK, "bit {g} of 2");
    }
    let honest = data_of(&run, &names::group(0, last));
    let at = own_at(&root, last, &honest);
    assert_eq!(honest[at], Fp::ZERO, "the last position padded");
    let mut d = honest.clone();
    d[at] = Fp::ONE;
    let left = rerun(&d, |b| steps::group(b, &ledger, &root, last)).expect("the bit is taken");
    let end = after(&left, &[Blob::Batch, Blob::Pending]);
    let got = rerun(&end, |b| steps::root_end(b, &ledger, &root));
    assert_eq!(class(got), steps::MASK, "the padding position's bit set");

    // The padding position's data not zero.
    let kind = shape[last];
    let point = at + 1;
    let value = point + 2 * kind.num_vars as usize;
    let payload = value + 2 * kind.width();
    assert!(payload < honest.len(), "a payload lane");
    for (what, lane) in [
        ("a point lane", point),
        ("a value lane", value),
        ("a payload lane", payload),
    ] {
        let mut d = honest.clone();
        d[lane] += Fp::ONE;
        let got = rerun(&d, |b| steps::group(b, &ledger, &root, last));
        assert_eq!(class(got), opening::PADDING, "{what}");
    }
}

/// `kind` with two of its groups' counts traded where they differ: alike in
/// variables and column total, its columns split otherwise between its
/// commitments; `None` where every group it has is of one count.
fn traded(kind: Kind) -> Option<Kind> {
    let present = kind.present();
    for (x, &p) in present.iter().enumerate() {
        for &q in &present[x + 1..] {
            if kind.columns[p] != kind.columns[q] {
                let mut k = kind;
                k.columns.swap(p, q);
                return Some(k);
            }
        }
    }
    None
}

/// **A kind swapped in the claim chain is refused** (§5.1 item 4): the
/// producer chain, rebuilt natively a shard at a time from the block, each
/// link its shard's kind by its circuit, is the one the run's `SHARD`s left;
/// rebuilt with one shard's kind traded for one alike in variables and
/// column total it differs, and `ROOT_END`, re-run with it as `B.claims`,
/// refuses the consumer chain the `GROUP`s made under the shape's kinds as
/// `CLAIMS` — every check before that one holding.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB"]
fn a_kind_swapped_in_the_claim_chain_is_refused() {
    let (setup, block, shape) = padded();
    let vk = &setup.vk;
    let public = block.statement();
    let glob = derive_global_phase(vk, public, 0).expect("the statement");
    let kinds: Vec<Kind> = block
        .shards
        .iter()
        .map(|p| Kind::of_family(vk, p.family).expect("a config family"))
        .collect();
    let chain = |kinds: &[Kind]| {
        let mut chi = ZERO_DIGEST;
        for (i, proof) in block.shards.iter().enumerate() {
            let claims = verify_shard_local(vk, &glob, proof, public).expect("the shard");
            let j = vk
                .config
                .families
                .iter()
                .position(|(f, _)| *f == proof.family)
                .expect("a config family");
            let d_m = commitment_digest(tags::MEMORY_COMMITMENT, &public.memory_commitments[i]);
            let d_w = commitment_digest(tags::WITNESS_COMMITMENT, &proof.witness_commitment);
            let d_s = commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[j]);
            chi = shard::run::claim_link(
                &chi,
                i as u32,
                &kinds[i],
                [&d_m, &d_w, &d_s],
                &claims.point,
                &claims.values,
            );
        }
        chi
    };
    let (at, swapped) = kinds
        .iter()
        .enumerate()
        .find_map(|(i, k)| traded(*k).map(|t| (i, t)))
        .expect("a kind of two group counts");
    let mut other = kinds.clone();
    other[at] = swapped;
    assert_ne!(chain(&other), chain(&kinds), "the kind is in the link");

    let menu = std::slice::from_ref(&shape);
    let run = native::run(&input(1), menu, &[Item::Block { vk, block: &block }]).expect("accepted");
    let root = Root::new(&shape, Grouping::Shard).expect("a table plans it");
    let ledger = layout().ledger;
    let mut d = data_of(&run, &names::root_end(0));
    let b_at = Record::<Fp>::LANES;
    let mut batch = Batch::from_lanes(&d[b_at..b_at + Batch::<()>::LANES]);
    assert_eq!(batch.claims, d2(&chain(&kinds)), "the producer chain");
    assert!(rerun(&d, |b| steps::root_end(b, &ledger, &root)).is_ok());
    batch.claims = d2(&chain(&other));
    let lanes = native_lanes(&batch.lanes());
    d[b_at..b_at + lanes.len()].copy_from_slice(&lanes);
    let r = Record {
        batch: seal_of(seal::BATCH, &lanes),
        ..Record::from_lanes(&d[..b_at])
    };
    d[..b_at].copy_from_slice(&r.lanes());
    let got = rerun(&d, |b| steps::root_end(b, &ledger, &root));
    assert_eq!(class(got), steps::CLAIMS);
}
