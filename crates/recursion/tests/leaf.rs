//! A node proved (`docs/spec/orchestration.md` §1.1, §2.1,
//! `docs/spec/recursion.md` §2.4): what the host hands a node's executor,
//! its input and its plan's payload padded to the class's `k` windows,
//! held to the executor's layout; and, `#[ignore]`d for the dev server, a
//! leaf proved and verified at layer 1 (`recursion::prove_leaf`) over one
//! batch of `guests/public-io`'s block as its handoff carries it, its
//! journal read back and its open segment the native one.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::time::Instant;

use constants::guest_memory::ADVICE_ORIGIN;
use constants::memory::{READ_ROOT, WRITE_ROOT};
use constants::{family, transcript_tags as tags};
use field::{Fp, Fp2};
use pcs_verify::SetupClaim;
use recursion::class::{self, WINDOW_HEIGHT};
use recursion::image::{FINISH_DATA, FRAME_BYTES, START_DATA};
use recursion::native::{Call, Item, LeafBatch, Run};
use recursion::plan::{lay, PlanError};
use recursion::programs::frame::Record;
use recursion::table::{self, names, Leaf};
use recursion::{prove, prove_leaf, NodeProof, NodeSetup};
use verifier_core::{
    check_setup_claim, derive_global_phase, key_root, segments_chain, string_digest,
    verify_opening_batch, verify_shard_local, walk_positions, BlockProof, NodeInput, NodeJournal,
    NodeLists, ProgramIdentity, Segment, VerifyingKey, ZERO_DIGEST,
};

/// A leaf's input: layer 1, admitting `admitted`.
fn leaf_input(admitted: &[ProgramIdentity]) -> NodeInput {
    NodeInput {
        layer: 1,
        admitted: admitted.to_vec(),
    }
}

// ---------------------------------------------------------------------------
// What the host hands a node's executor
// ---------------------------------------------------------------------------

/// `FINISH`'s data in a synthetic run: `R`, the node blob, the running
/// claim.
const FINISH_LANES: usize = 33 + 44 + 46;

fn journal() -> NodeJournal {
    NodeJournal {
        fam: ZERO_DIGEST,
        layer: 1,
        setup: SetupClaim {
            rho: [Fp2::ZERO; pcs_verify::SETUP_VARS],
            s: Fp2::ZERO,
        },
        nblocks: 0,
        nsegs: 0,
        h_start: ZERO_DIGEST,
        h_end: ZERO_DIGEST,
        segs: ZERO_DIGEST,
    }
}

/// A run of `phases`, each `(program, lanes of data)`, as the native run
/// records one: `START`, each phase call then its `FLIP`, `FINISH`.
fn synthetic(phases: &[(String, usize)]) -> Run {
    let record = Record::from_lanes(&[Fp::ZERO; Record::<Fp>::LANES]);
    let call = |program: &str, data: Vec<Fp>| Call {
        program: program.into(),
        data,
        record,
    };
    let mut calls = vec![call(names::START, Vec::new())];
    for (j, (name, lanes)) in phases.iter().enumerate() {
        let data = (0..*lanes)
            .map(|i| Fp::from_u64((1000 * j + i + 1) as u64))
            .collect();
        calls.push(call(name, data));
        calls.push(call(names::FLIP, Vec::new()));
    }
    calls.push(call(names::FINISH, vec![Fp::from_u64(7); FINISH_LANES]));
    Run {
        journal: Some(journal()),
        lists: NodeLists::default(),
        calls,
    }
}

/// **A node's executor gets its input and its payload, in exactly its
/// class's windows** (`docs/spec/recursion.md` §2.4,
/// `docs/spec/orchestration.md` §1.1): `prove::io` hands the input's bytes
/// and the plan's advice, then zeros to `class::ADVICE_BYTES`, so the region
/// the executor lays out, its length word first, is `k·h` words, `k`
/// `ADVICE_WINDOWS` shards; in that region word 0 is the payload's length,
/// slot `j`'s frame lies at `START_DATA + 16j`, `FINISH`'s data at the
/// image's pointer and each call's at its frame's. The class's payload
/// holds a call of the most lanes that fit and refuses one lane more.
#[test]
fn a_nodes_executor_gets_its_payload_in_exactly_its_windows() {
    let leaf = Leaf::new(&[(constants::family::INIT_TEARDOWN, 1 << 18)], 2)
        .unwrap_or_else(|e| panic!("a leaf of one pair: {e}"));
    let t = table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    let phases: Vec<(String, usize)> = vec![
        (names::batch_begin(2), 33 + 114),
        (names::shard_end(6), 33 + 146 + 16),
        (names::merge(true).into(), 33 + 146 + 46 + 44),
    ];
    let plan = lay(&t, synthetic(&phases)).expect("a plan");
    let input = leaf_input(&[ProgramIdentity([Fp::from_u64(7); 8])]);
    let io = prove::io(&input, &plan);
    assert_eq!(io.input, input.to_bytes(), "the node's input");
    assert_eq!(io.advice.len() as u64, class::ADVICE_BYTES);
    assert_eq!(&io.advice[..plan.advice.len()], &plan.advice[..]);
    assert!(
        io.advice[plan.advice.len()..].iter().all(|&b| b == 0),
        "zeros past the plan's payload"
    );
    let (k, h) = (class::WINDOWS, WINDOW_HEIGHT);
    assert_eq!(
        trace::advice_region_words(&io.advice),
        u64::from(k) * u64::from(h)
    );
    assert_eq!(trace::advice_window_count(&io.advice, h), k, "k windows");

    // The region as the executor lays it out, word by word from
    // ADVICE_ORIGIN.
    let word = |addr: u32| trace::advice_word(&io.advice, u64::from((addr - ADVICE_ORIGIN) / 4));
    assert_eq!(word(ADVICE_ORIGIN) as usize, io.advice.len(), "word 0");
    for (j, f) in plan.frames.iter().enumerate() {
        for (w, &x) in f.words().iter().enumerate() {
            let at = START_DATA + FRAME_BYTES * j as u32 + 4 * w as u32;
            assert_eq!(word(at), x, "slot {}'s word {w}", j + 1);
        }
    }
    assert_eq!(word(FINISH_DATA), 7, "FINISH's data");
    for j in 0..phases.len() {
        let frame = &plan.frames[2 * j];
        assert_eq!(word(frame.data), (1000 * j + 1) as u32, "call {j}'s data");
    }

    // The most lanes one call's data can have in the class's payload, and
    // one more.
    let fixed = FRAME_BYTES as usize * (class::SLOTS as usize - 2) + 8 * FINISH_LANES;
    let most = (class::ADVICE_BYTES as usize - fixed) / 8;
    let call = |lanes: usize| synthetic(&[(names::batch_begin(2), lanes)]);
    let full = lay(&t, call(most)).expect("the most lanes the windows hold");
    assert_eq!(full.advice.len(), fixed + 8 * most);
    let io = prove::io(&input, &full);
    assert_eq!(trace::advice_window_count(&io.advice, h), k);
    assert_eq!(
        lay(&t, call(most + 1)).map(|_| ()),
        Err(PlanError::Capacity {
            what: "advice bytes",
            needs: (fixed + 8 * (most + 1)) as u64,
            has: class::ADVICE_BYTES,
        })
    );
}

// ---------------------------------------------------------------------------
// A leaf proved: what holds it
// ---------------------------------------------------------------------------

/// **A leaf over one batch, held** (`docs/spec/orchestration.md` §2.1,
/// `docs/spec/proof.md` §10.2, `docs/spec/recursion.md` §1, §4.3): `leaf`,
/// proved by `prove_leaf` in `node` admitting `admitted` over batch `j` of
/// `block` under `vk`, which `verify_block` accepts at layer 0:
///
/// - its statement is the node's: its input the leaf's `NodeInput`, its
///   output the journal;
/// - its block verifies at layer 1 and at no other;
/// - its journal: layer 1, the input's `fam`, no claim (a leaf closes no
///   block), one open segment, the batch's made natively — step 11, then
///   walked from the batch's boundary state; its setup claim holds over the
///   base key's setup, which is the node's.
fn holds_the_leaf(
    node: &NodeSetup,
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &BlockProof,
    batch: &LeafBatch,
    leaf: &NodeProof,
) {
    let public = leaf.public();
    let input = leaf_input(admitted);
    assert_eq!(public.input, input.to_bytes(), "the leaf's input");
    assert_eq!(public.output, leaf.journal.to_bytes(), "the leaf's journal");
    let own = leaf
        .verify(node.vk())
        .unwrap_or_else(|e| panic!("the leaf verifies at layer 1: {e}"));
    assert!(!own.is_empty(), "its batches' setup claims");
    for layer in [0, 2] {
        assert!(
            verifier::verify_block(node.vk(), &leaf.block, public, layer).is_err(),
            "the leaf at layer {layer}"
        );
    }

    let base = block.statement();
    let glob = derive_global_phase(vk, base, 0).expect("the base statement");
    let claims: Vec<_> = batch
        .shards
        .iter()
        .map(|p| verify_shard_local(vk, &glob, p, base).expect("a proved shard"))
        .collect();
    // The batch's segment, natively (`docs/spec/proof.md` §10.2): step 11,
    // then the walk from its boundary state, its proofs' roots' products and
    // the digest of each public string whose window shard it holds.
    verify_opening_batch(vk, &glob, base, batch.shards, &claims, batch.opening)
        .expect("the batch opens");
    let (a, b) = (batch.opening.start, batch.opening.end);
    let end = walk_positions(&vk.config, base, &batch.start, b).expect("a state in the rate");
    let range = &base.order[a as usize..b as usize];
    let digest = |f: u32, tag, bytes: &[u8]| range.contains(&f).then(|| string_digest(tag, bytes));
    let segment = Segment {
        identity: vk.identity,
        kt: key_root(vk),
        glob,
        a,
        b,
        g_a: batch.start.global,
        g_b: end.global,
        w_a: batch.start.seal,
        w_b: end.seal,
        read: batch
            .shards
            .iter()
            .fold(Fp2::ONE, |p, s| p * s.outputs[READ_ROOT]),
        write: batch
            .shards
            .iter()
            .fold(Fp2::ONE, |p, s| p * s.outputs[WRITE_ROOT]),
        input: digest(family::PUBLIC_INPUT, tags::PUBLIC_INPUT_STREAM, &base.input),
        output: digest(
            family::PUBLIC_OUTPUT,
            tags::PUBLIC_OUTPUT_STREAM,
            &base.output,
        ),
    };
    let j = &leaf.journal;
    assert_eq!((j.layer, j.fam), (1, input.fam()));
    assert_eq!(
        leaf.lists.segments,
        std::slice::from_ref(&segment),
        "its open segment"
    );
    assert_eq!(
        (j.nblocks, j.h_start, j.h_end),
        (0, ZERO_DIGEST, ZERO_DIGEST)
    );
    assert_eq!(
        (j.nsegs, j.segs),
        (1, segments_chain(std::slice::from_ref(&segment)))
    );
    check_setup_claim(vk, &j.setup).expect("the leaf's setup claim, over the base key");
    check_setup_claim(node.vk(), &j.setup).expect("and over the node's: one setup prefix");
}

/// What proving `leaf` took, for the measurement (D11).
fn report(what: &str, leaf: &NodeProof, wall: f64) {
    let r = &leaf.report;
    println!(
        "{what}: {wall:.1} s; {} cycles, {} shards, pass 1 {:.1} s, pass 2 {:.1} s, openings \
         {:.1} s, {} held bytes; RX rows {:?}",
        r.cycles,
        r.shards,
        r.pass1_ns as f64 / 1e9,
        r.pass2_ns as f64 / 1e9,
        r.open_ns as f64 / 1e9,
        r.held_bytes,
        leaf.rows
    );
}

/// `guests/public-io`'s advice, as `tests/node.rs` proves it.
fn public_io_advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **A leaf over `guests/public-io`'s first batch proves and verifies**
/// (`docs/spec/orchestration.md` §2.1, `docs/spec/recursion.md` §4.3): the
/// block proved in the runs of `K`, its first batch as its handoff carries
/// it, the leaf of `N22` over the block's config pairs at `K`, proved and
/// verified at layer 1 by `prove_leaf` admitting `N22`'s identity, held as
/// `holds_the_leaf` holds it.
#[test]
#[ignore = "proves guests/public-io's block (a 2^20 statement), sets up N22's leaf image and proves a leaf: the dev server, --release --test-threads=1"]
fn a_public_io_batchs_leaf_proves_and_verifies() {
    use constants::K;
    let setup = common::public_io_setup();
    let io = common::public_io_io(&public_io_advice());
    let block = common::streamed(&setup, &io);
    let vk = &setup.vk;
    verifier::verify_block(vk, &block, block.statement(), 0).expect("the block verifies");

    let pairs: Vec<(u32, u32)> = vk.config.families.clone();
    let leaf_params = Leaf::new(&pairs, K as usize).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let t = table::table(&leaf_params).unwrap_or_else(|e| panic!("N22's leaf table: {e}"));
    let node = NodeSetup::new(t).unwrap_or_else(|e| panic!("N22's image: {e}"));
    let admitted = vec![node.identity()];
    let items = [Item::Batch(
        LeafBatch::of_block(vk, &block, 0).expect("batch 0's handoff"),
    )];
    let Item::Batch(batch) = &items[0] else {
        panic!("a leaf's item is a batch")
    };
    let started = Instant::now();
    let leaf = prove_leaf(&node, &admitted, &items, common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the leaf: {e}"));
    report("public-io's leaf", &leaf, started.elapsed().as_secs_f64());
    holds_the_leaf(&node, &admitted, vk, &block, batch, &leaf);
}
