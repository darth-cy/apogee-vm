//! The node's fixed programs and the batch's ends (`docs/spec/recursion.md`
//! §4.3, §4.5, §4.6): `START`, `FLIP`, `FINISH`, `BATCH_BEGIN(K)` and
//! `MERGE` on synthetic ledgers, natively, each refusal with its class.
//! The closing's programs are `tests/join.rs`'s, the leaf's walk and opening
//! `tests/leaf.rs`'s and `tests/opening.rs`'s, and a node's RX run against
//! its native one the crate's own RX tests' (`node::run::rx`).

mod drivers;

use constants::guest_memory::{
    ADVICE_ORIGIN, PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN, RAM_ORIGIN,
};
use constants::recursion::{phase, seal};
use field::{Fp, Fp2};
use pcs_verify::SetupClaim;
use recursion::builder::LANE_BYTES;
use recursion::node::batch::{self as steps, stage};
use recursion::node::{self, wrap, Layout, Node, JOURNAL_LANES};
use recursion::programs::frame::{self, native_lanes, Record};
use recursion::programs::shard::{self, Batch};
use recursion::{Fail, Native, Tape};
use transcript::{Digest, RATE};
use verifier_core::node::claims;
use verifier_core::wrap::{Record as WRecord, OUT_LANES};
use verifier_core::{
    public_io_words, seal as seal_of, BlockClaim, BoundaryState, ClaimsChain, Cursor,
    GlobalChallenges, GlobalSponge, NodeInput, NodeJournal, ProgramIdentity, VerifyError,
    ZERO_DIGEST,
};

fn layout() -> Layout {
    Layout::after(RAM_ORIGIN, 64)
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
    start_of(words, false)
}

/// A node's `START`, or W's, over the public input window `words`.
fn start_of(words: &[u32], w: bool) -> Result<Native, Fail> {
    let l = layout();
    let mut n = Native::new(Tape::default());
    for (i, &word) in words.iter().enumerate() {
        n.poke(PUBLIC_INPUT_ORIGIN + 4 * i as u32, word);
    }
    let frames = l.prover_lanes();
    let mut advice = ((4 + 8 * frames) as u32).to_le_bytes().to_vec();
    advice.extend(vec![0u8; 8 * frames]);
    n.tape_mut().advice = advice;
    match w {
        false => n.call("START", ADVICE_ORIGIN + 4, |b| node::start(b, &l))?,
        true => n.call("START", ADVICE_ORIGIN + 4, |b| wrap::start(b, &l))?,
    }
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

/// A node blob that took one item and holds `claim()`, its claims chain
/// `h_start = digest(4)` to `h_end = digest(5)` over one block.
fn node_blob(items: u64, claim: &SetupClaim) -> Vec<Fp> {
    let i = input(3);
    let n = frame::initial_node(i.layer, &i.fam());
    let mut v = Node::from_lanes(&n);
    v.items = Fp::from_u64(items);
    v.claim = seal_of(seal::CLAIM, &node::claim_lanes(claim));
    v.nblocks = Fp::ONE;
    v.h_start = digest(4);
    v.h_end = digest(5);
    v.lanes()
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
/// behind the length word, as `NodeJournal::to_bytes` lays it: its 636
/// bytes, the claims chain's two ends among them.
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
        layer: i.layer,
        fam: i.fam(),
        setup: c,
        nblocks: 1,
        nsegs: 0,
        h_start: digest(4),
        h_end: digest(5),
        segs: ZERO_DIGEST,
    };
    let journal = want.to_bytes();
    assert_eq!(journal.len(), 636);
    assert_eq!(bytes[..4], (journal.len() as u32).to_le_bytes());
    assert_eq!(bytes[4..4 + journal.len()], journal[..]);
}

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
// BATCH_BEGIN and MERGE
// ---------------------------------------------------------------------------

fn glob() -> GlobalChallenges {
    GlobalChallenges {
        memory: core::array::from_fn(|j| x(j as u64)),
        digest: x(9),
        suite: transcript::Suite::A64,
    }
}

/// The boundary state at position `a`: a global sponge mid-absorb and a
/// cursor past two shards, its seal its own.
fn start_at(a: u32) -> BoundaryState {
    let mut cursor = Cursor::ZERO;
    cursor.counts[0] = 1;
    cursor.counts[3] = 1;
    let seal = cursor.seal();
    BoundaryState {
        position: a,
        global: GlobalSponge {
            lanes: core::array::from_fn(|j| Fp::from_u64(70 + j as u64)),
            at: 3,
        },
        cursor,
        seal,
    }
}

/// `BATCH_BEGIN(K)`'s data for `[a, end)` of the block `(identity, kt)`
/// from `start`, as the leaf's run lays it (`node::run`).
fn begin_data(r: &Record<Fp>, a: u32, end: u32, start: &BoundaryState) -> Vec<Fp> {
    let mut data = r.lanes();
    data.extend_from_slice(&digest(1));
    data.extend_from_slice(&digest(2));
    let g = glob();
    for v in g.memory.iter().chain([&g.digest]) {
        data.extend([v.c0, v.c1]);
    }
    data.extend([Fp::from_u64(a.into()), Fp::from_u64(end.into())]);
    data.extend(shard::run::sponge_lanes(&start.global));
    data.extend(start.cursor.lanes());
    data
}

/// §4.3: `BATCH_BEGIN(K)` opens the shards' stage at `s = a` from the
/// boundary state, as `drivers::shard::begin` lays the batch blob, and refuses a
/// batch of no shard or of more than `K`, a batch still open, and another
/// phase.
#[test]
fn batch_begin_opens_the_shards_stage() {
    const K: usize = 4;
    let begin = |r: &Record<Fp>, a: u32, end: u32| {
        let mut m = ledger_at(r);
        let data = begin_data(r, a, end, &start_at(a));
        call(&mut m, &data, |b| {
            steps::batch_begin(b, &layout().ledger, K)
        })
    };
    let n = node_blob(1, &claim());
    let idle = record(phase::IDLE, &n, [&[], &[]], &[]);
    let left = begin(&idle, 2, 5).expect("BATCH_BEGIN");
    let (_, lanes) = left
        .blobs
        .iter()
        .find(|(b, _)| *b == node::Blob::Batch)
        .expect("the batch blob");
    let want = drivers::shard::begin(&digest(1), &digest(2), &glob(), [2, 5], &start_at(2));
    assert_eq!(native_lanes(lanes), want);
    assert!(begin(&idle, 2, 2 + K as u32).is_ok(), "K shards");
    assert_eq!(class(begin(&idle, 5, 5)), steps::BATCH_LEN);
    assert_eq!(class(begin(&idle, 2, 3 + K as u32)), steps::BATCH_LEN);
    let batch = record(phase::IDLE, &n, [&[], &[]], &[Fp::ONE]);
    assert_eq!(class(begin(&batch, 2, 5)), frame::ORDER);
    let other = record(phase::OPEN_0, &n, [&[], &[]], &[]);
    assert_eq!(class(begin(&other, 2, 5)), frame::ORDER);
}

/// §4.5: `MERGE(first)` refuses a node that holds a claim; `MERGE` a
/// running claim not the node's.
#[test]
fn merge_refuses_a_first_claim_twice_and_a_running_claim_not_the_nodes() {
    let c = claim();
    let n = node_blob(1, &c);
    let mut batch = Batch::from_lanes(&drivers::shard::begin(
        &digest(1),
        &digest(2),
        &glob(),
        [2, 5],
        &start_at(2),
    ));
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
// W's START and FINISH
// ---------------------------------------------------------------------------

/// A record whose strings end mid-block, its journal on into the output
/// window: 300 bytes in 43 lanes, 45 with the frame, so block 5's first 5;
/// 15,000 in 2,143, block 268's first.
fn w_record() -> (WRecord, [u64; 4]) {
    let record = WRecord {
        fam: digest(1),
        identity: ProgramIdentity(digest(2)),
        claim: claim(),
        input: (0..300u32).map(|i| i as u8).collect(),
        journal: (0..15_000u32).map(|i| (7 * i) as u8).collect(),
    };
    (record, [5, 5, 268, 1])
}

/// §4.7: W's `START` seals `R_0` at layer 256 over the record's `fam`, and
/// refuses another window length and a lane at or above `2^56`.
#[test]
fn w_start_seals_the_records_fam_at_layer_256() {
    let [input, _] = w_record().0.windows().unwrap();
    let n = start_of(&public_io_words(&input), true).expect("W's START");
    let r = frame::initial_record(&frame::initial_node(256, &digest(1)));
    let want = seal_of(seal::LEDGER, &r.lanes());
    for (j, &lane) in want.iter().enumerate() {
        let at = layout().ledger.input + LANE_BYTES * j as u32;
        assert_eq!(n.peek_lane(at), lane.to_u64(), "lane {j}");
    }
    let mut high = input.clone();
    high[4 + 8 * 3 + 7] = 1;
    assert_eq!(class(start_of(&public_io_words(&high), true)), wrap::LANE);
    let short = public_io_words(&input[..100]);
    assert_eq!(class(start_of(&short, true)), wrap::INPUT);
}

/// W's `FINISH` over `record`, the node blob `blob`, the running claim
/// `claim` and the strings' ends `ends`.
fn w_finish(
    record: &WRecord,
    blob: &[Fp],
    claim: &SetupClaim,
    ends: [u64; 4],
) -> Result<Native, Fail> {
    let l = layout().ledger;
    let r = self::record(phase::IDLE, blob, [&[], &[]], &[]);
    let mut n = ledger_at(&r);
    let [input, output] = record.windows().unwrap();
    for (i, word) in public_io_words(&input).into_iter().enumerate() {
        n.poke(PUBLIC_INPUT_ORIGIN + 4 * i as u32, word);
    }
    let mut data = r.lanes();
    data.extend_from_slice(blob);
    data.extend(node::claim_lanes(claim));
    let lane = |c: &[u8]| Fp::from_u64(u64::from_le_bytes(c.try_into().unwrap()));
    data.extend(output[4..].chunks(8).map(lane));
    data.extend(ends.map(Fp::from_u64));
    call(&mut n, &data, |b| wrap::finish(b, &l))?;
    Ok(n)
}

/// §4.7: W's `FINISH` holds F4–F6 and F5's claim to its record, then writes
/// its output window, the record's; each refusal its class.
#[test]
fn w_finish_holds_its_record_and_writes_its_tail() {
    let (rec, ends) = w_record();
    let io = verifier_core::io_digest(&rec.input, &rec.journal);
    let mut chain = ClaimsChain::starting_at(ZERO_DIGEST);
    chain
        .push(&BlockClaim {
            identity: rec.identity,
            io,
        })
        .unwrap();
    let blob = |nsegs: u64, h_end: Digest, claim: &SetupClaim| {
        let mut v = Node::from_lanes(&node_blob(1, claim));
        (v.h_start, v.h_end, v.nsegs) = (ZERO_DIGEST, h_end, Fp::from_u64(nsegs));
        v.lanes()
    };
    let good = blob(0, chain.end(), &rec.claim);
    let n = w_finish(&rec, &good, &rec.claim, ends).expect("W's FINISH");
    let [_, output] = rec.windows().unwrap();
    let out: Vec<u8> = (0..=OUT_LANES as u32)
        .flat_map(|j| n.peek_lane(PUBLIC_OUTPUT_ORIGIN + 8 * j).to_le_bytes())
        .collect();
    assert_eq!(out[..4], (output.len() as u32).to_le_bytes());
    assert_eq!(out[4..], output[..]);

    for other in [[5, 4, 268, 1], [5, 5, 267, 1], [5, 5, 268, 2]] {
        assert_eq!(
            class(w_finish(&rec, &good, &rec.claim, other)),
            claims::CHAIN
        );
    }
    let other = SetupClaim {
        s: x(41),
        ..rec.claim
    };
    let merged = blob(0, chain.end(), &other);
    assert_eq!(class(w_finish(&rec, &merged, &other, ends)), wrap::CLAIM);
    let open = blob(1, chain.end(), &rec.claim);
    assert_eq!(
        class(w_finish(&rec, &open, &rec.claim, ends)),
        wrap::SEGMENTS
    );
    let unlinked = blob(0, digest(5), &rec.claim);
    assert_eq!(
        class(w_finish(&rec, &unlinked, &rec.claim, ends)),
        claims::CHAIN
    );
}

/// §6.3: W's `START` and `FINISH` compile, each one call within the class's
/// limits, the ledger's rules held.
#[test]
fn w_start_and_finish_compile() {
    let l = layout();
    let limits = |spec: recursion::Spec| recursion::Spec {
        limits: recursion::class::LIMITS,
        ..spec
    };
    let start = recursion::emit::program("START", &limits(node::specs::start(&l)), |b| {
        wrap::start(b, &l)
    });
    let finish = recursion::emit::program("FINISH", &limits(wrap::finish_spec(&l.ledger)), |b| {
        wrap::finish(b, &l.ledger)
    });
    for p in [start.expect("W's START"), finish.expect("W's FINISH")] {
        let rows = recursion::class::Rows::of(&p.counts);
        eprintln!("{}: {} ops, {rows:?}", p.name, p.records.len());
    }
}
