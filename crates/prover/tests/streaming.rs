//! **`max_in_flight` is a resource setting and nothing else.**
//!
//! `docs/spec/streaming.md` specifies the streaming prover. It changes *when* a
//! column exists: pass 1 runs the execution to its end and G1–G9 over the
//! statement, pass 2 re-executes and proves each shard as it fills, holding at
//! most `max_in_flight` of them, one per worker. Every absorption and every
//! challenge is a function of the statement and the shard's own columns, so
//! the worker count cannot reach one — and that is the claim here.
//!
//! Pass 1 commits each shard's `M` columns as the shard fills, and the global
//! transcript absorbs the ordered list before the memory challenges. Pass 2
//! holds each proved shard's committed columns until its opening batch's last
//! shard is proved, and the worker that proves that one opens the batch, one
//! opening at a time: when a batch opens depends on the schedule, and its
//! bytes do not.
//!
//! # What holds the streamed block
//!
//! A block assembled another way: `crates/prover/tests/block.rs` proves one
//! execution through the archived path, `prover::prove_block`, which builds
//! every column from a `TraceArchive` and every shard in rayon's fork-join,
//! and holds it to the streamed block byte for byte — at three values of `K`
//! in `k_moves_the_openings_and_nothing_else`, on one thread in
//! `the_block_does_not_depend_on_the_thread_count`. The two share the
//! per-shard component and the opening, so a change that moved the prover and
//! the verifier together would still pass; what holds those is every other
//! oracle:
//!
//! - `verify_block` on every statement every proving suite proves, which is a
//!   self-consistency check over the whole of `docs/spec/proof.md`;
//! - `crates/emulator/tests/streaming.rs` — the executor's chunks against
//!   `trace_run`'s buffers, row for row, and its final state against the log's;
//! - `crates/checker/tests/memory.rs`'
//!   `the_row_reading_and_the_log_reading_of_a_frame_agree`, the two column
//!   readings compared over eight guests.
//!
//! The three `ShardRows` arms are each proved and verified by the suites that
//! are about them: `tests/block.rs` and `tests/acceptance.rs` the `Cycles` arm,
//! `tests/public_io.rs` the `Window` arm, and `a2` here the `Invocations` arm.
//! Re-proving them here would be the same mutation set at twice the cost.
//!
//! The `e3` tests hold the recursion tree's hook to the same claim:
//! `prove_block_streaming` hands each batch over as it is opened, one a
//! batch in batch order, and `prover::Collect` assembles the block from them
//! (`docs/spec/streaming.md` §1, `docs/spec/orchestration.md` §2).
//!
//! Every test here is `#[ignore]`d and proves real statements: run with
//! `cargo test --release -p prover --test streaming -- --include-ignored
//! --test-threads=1`.

mod common;

use common::{empty_io, setup};
use emulator::GuestIo;
use prover::StreamingReport;
use prover::{prove_block_streaming, BatchReady, Collect, ProverSetup};
use verifier_core::{runs_of, BlockProof};

/// The block `prove_block_streaming` proves in runs of `k` at `max_in_flight`
/// and `layer`, its report, and the batches it handed over, in the order it
/// handed them, which [`Collect`] assembled the block from.
fn proved(
    setup: &ProverSetup,
    io: &GuestIo,
    k: u32,
    max_in_flight: usize,
    layer: u32,
) -> (BlockProof, StreamingReport, Vec<BatchReady>) {
    let mut batches = Collect::default();
    let summary = prove_block_streaming(setup, io, k, max_in_flight, &mut batches, layer)
        .expect("the block proves");
    let handed = batches.batches().to_vec();
    let report = summary.report.clone();
    (batches.into_block(&summary), report, handed)
}

/// Every batch's range, in order.
fn ranges(block: &BlockProof) -> Vec<[u32; 2]> {
    block.openings().iter().map(|o| [o.start, o.end]).collect()
}

/// The same statement at one shard in flight, at four and at eight is the
/// same block, at one `K`.
///
/// Shards are placed by their statement position, each proof is a function
/// of the global state and its own columns, and the batches are runs of `K`
/// in statement order, each opened in its own transcript whenever its last
/// shard is proved, so the schedule cannot reach a challenge — the same
/// argument `docs/spec/streaming.md` §5 makes about the thread count, and the
/// same one that makes `max_in_flight` safe to tune. At each a batch closes at
/// other moments, and the bytes are the same.
/// `tests/block.rs`'s `the_block_does_not_depend_on_the_thread_count` is the
/// other half: this one varies the worker count, that one the pool.
fn same_at_one_four_and_eight(
    label: &str,
    setup: &ProverSetup,
    io: &GuestIo,
    k: u32,
) -> (BlockProof, StreamingReport) {
    let (one, r1, _) = proved(setup, io, k, 1, 0);
    let (four, r4, _) = proved(setup, io, k, 4, 0);
    let (eight, r8, _) = proved(setup, io, k, 8, 0);
    for (s, other) in [(4, &four), (8, &eight)] {
        assert!(
            one.to_bytes() == other.to_bytes(),
            "{label}: the block at {s} in flight is not the block at 1"
        );
    }
    // And it is a block a verifier accepts, which is a different claim from
    // equality: two runs of a broken prover would agree and neither verify.
    verifier::verify_block(&setup.vk, &one, one.statement(), 0)
        .expect("the streamed block verifies");
    assert_eq!(r1.peak_in_flight, 1, "{label}: one shard at a time");
    for (s, r) in [(4, &r4), (8, &r8)] {
        assert!(
            r.peak_in_flight >= 1 && r.peak_in_flight <= s,
            "{label}: {} shards in flight above the bound {s}",
            r.peak_in_flight
        );
        assert_eq!(r1.cycles, r.cycles, "{label}: the cycle count at {s}");
        assert_eq!(r1.shards, r.shards, "{label}: the shard count at {s}");
    }
    assert_eq!(
        r1.shards,
        one.shard_proofs().len(),
        "{label}: the report's shard count is the block's"
    );
    // The openings' measures: one batch per opening, the runs of the `K`
    // given, the openings and their tail parts of pass 2. What is held at once
    // depends on when batches close, so only a block of one batch, which
    // closes with the last shard and holds every shard then, holds the same at
    // both.
    for r in [&r1, &r4, &r8] {
        assert_eq!(r.batches, one.openings().len(), "{label}: the batch count");
        assert_eq!(r.k, k, "{label}: the K given");
        assert_eq!(
            ranges(&one),
            runs_of(one.shards.len() as u32, k),
            "{label}: the runs of K"
        );
        assert!(
            r.held_bytes > 0
                && r.open_ns > 0
                && r.open_ns <= r.pass2_ns
                && r.open_tail_ns <= r.pass2_ns,
            "{label}: {r:?}"
        );
    }
    if one.openings().len() == 1 {
        assert_eq!(
            (r1.held_bytes, r4.held_bytes),
            (r8.held_bytes, r8.held_bytes),
            "{label}: one batch holds every shard as it closes"
        );
    }
    (one, r8)
}

/// `guests/addsub`'s statement: one add/sub shard, filled at exit, then the
/// window shards `INIT_TEARDOWN`'s and the two public windows' — the `Cycles`
/// arm, and the cheapest real statement there is — at [`common::WHOLE`], its
/// four shards one batch, and at two shards a batch, two runs of two, each
/// closing on a shard proved at another time: two `K` at three `s`.
#[test]
#[ignore = "proves the addsub statement six times"]
fn a1_the_streamed_block_does_not_depend_on_max_in_flight() {
    let (block, r8) = same_at_one_four_and_eight("addsub", &setup(), &empty_io(), common::WHOLE);
    assert_eq!(ranges(&block), [[0, 4]], "addsub: one batch");
    // Its one add/sub shard is a partial buffer, proved alone at exit, and its
    // three window shards are one round after it — so the peak is the window
    // round, which `peak_in_flight` counts.
    assert_eq!(
        r8.peak_in_flight, 3,
        "addsub: the window families' round is the largest"
    );
    let (block, _) = same_at_one_four_and_eight("addsub, two a batch", &setup(), &empty_io(), 2);
    assert_eq!(ranges(&block), [[0, 2], [2, 4]], "addsub: two batches");
}

/// `guests/shards`' statement: two add/sub shards, the first filled mid-run,
/// then the jump shard and the window shards' — at two shards a batch, three
/// runs, the first closing while the execution goes on, and at four, a run of
/// four and the last two: two `K` at three `s`, each the same block.
#[test]
#[ignore = "proves the shards statement six times"]
fn a3_runs_closing_mid_run_do_not_depend_on_max_in_flight() {
    let setup = common::shards_setup();
    let (block, _) = same_at_one_four_and_eight("shards, two a batch", &setup, &empty_io(), 2);
    assert_eq!(ranges(&block), [[0, 2], [2, 4], [4, 6]]);
    let (block, _) = same_at_one_four_and_eight("shards, four a batch", &setup, &empty_io(), 4);
    assert_eq!(ranges(&block), [[0, 4], [4, 6]]);
}

/// `guests/precompiles`' statement: five of the six precompiles it declares,
/// its input holding no Falcon-512 verification case and its advice a trie
/// program of one step, so the `Invocations` arm — each of their ten families
/// a shard, `FALCON_DECODE` none — beside its execution and window shards;
/// proved once at the default in flight and verified, its journal the run's.
/// `crates/checker/tests/precompiles.rs` holds that journal to the host's and
/// the statement's multiset to its circuits.
#[test]
#[ignore = "proves the precompiles statement"]
fn a2_a_statement_with_precompile_calls_streams_and_verifies() {
    let setup = ProverSetup::new(common::precompiles_program()).expect("precompiles registers");
    let io = GuestIo {
        input: [
            1u32.to_le_bytes().as_slice(),
            &[0u8; 64],
            &[0u8; 3 * 1024],
            &0u32.to_le_bytes(),
            &0u32.to_le_bytes(),
        ]
        .concat(),
        // No trie scenario: `crates/emulator/tests/guests.rs` runs them.
        advice: [
            1u32.to_le_bytes().as_slice(),
            &[0u8; 128],
            &0u32.to_le_bytes(),
        ]
        .concat(),
    };
    let (block, _, _) = proved(&setup, &io, common::WHOLE, prover::DEFAULT_MAX_IN_FLIGHT, 0);
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("it verifies");
    let run = emulator::run(&setup.program.image, &io).expect("it runs");
    assert_eq!(
        block.statement().output,
        run.io.output,
        "the journal is the run's"
    );
    for family in [
        constants::family::POSEIDON2,
        constants::family::POSEIDON2_ROUNDS,
        constants::family::MUL_DIV_U256,
        constants::family::FALCON,
        constants::family::FALCON_SPLIT,
        constants::family::FALCON_PRODUCT,
        constants::family::FALCON_SAMPLE,
        constants::family::MPT,
        constants::family::MPT_NODES,
        constants::family::MPT_ROUNDS,
    ] {
        let at = setup
            .program
            .config
            .families
            .iter()
            .position(|(f, _)| *f == family);
        let count = at.map(|i| block.statement().shard_counts[i]);
        assert_eq!(count, Some(1), "one shard of family {family}");
    }
}

/// [`proved`], the report held to the `K` given and one batch handed over a
/// batch.
fn with_events(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    k: u32,
    layer: u32,
) -> (BlockProof, Vec<BatchReady>) {
    let (block, report, events) = proved(setup, io, k, max_in_flight, layer);
    assert_eq!(report.k, k, "the K given");
    assert_eq!(report.batches, events.len(), "one event a batch");
    assert!(report.held_shards <= 2 * k as usize, "the pause rule's 2K");
    (block, events)
}

/// The events are the block's batches: one a batch, in batch order, each its
/// batch's opening and shard proofs, the batch count, its positions — the
/// statement's —, the verifier's `glob` at `layer`, its boundary state, the
/// key's handle and the layer.
fn events_are_the_blocks(
    setup: &ProverSetup,
    block: &BlockProof,
    events: &[BatchReady],
    k: u32,
    layer: u32,
) {
    let n = block.openings().len();
    let seen: Vec<usize> = events.iter().map(|e| e.batch).collect();
    assert_eq!(
        seen,
        (0..n).collect::<Vec<_>>(),
        "one event a batch, in batch order"
    );
    let glob = verifier_core::derive_global_phase(&setup.vk, block.statement(), layer)
        .expect("the statement's global phase");
    let (_, boundaries) =
        verifier_core::global_commit_bounded(&setup.vk, block.statement(), layer, k);
    for e in events {
        let b = e.batch;
        let o = &block.openings()[b];
        assert_eq!(e.batches, n, "batch {b}: the batch count");
        assert!(e.opening == *o, "batch {b}: the block's opening");
        assert!(
            e.shards[..] == block.shard_proofs()[o.start as usize..o.end as usize],
            "batch {b}: the block's shard proofs"
        );
        assert_eq!(e.glob, glob, "batch {b}: the verifier's glob");
        assert_eq!(
            e.start, boundaries.starts[b],
            "batch {b}: its boundary state"
        );
        let (start, end) = (o.start as usize, o.end as usize);
        assert_eq!(
            e.positions.iter().map(|p| p.family).collect::<Vec<_>>(),
            block.statement().order[start..end],
            "batch {b}: its positions' families"
        );
        assert!(
            e.positions
                .iter()
                .map(|p| &p.memory)
                .eq(block.statement().memory_commitments[start..end].iter()),
            "batch {b}: its positions' memory commitments"
        );
        assert_eq!(e.key, setup.vk.identity, "batch {b}: the key's handle");
        assert_eq!(e.layer, layer, "batch {b}: the layer");
    }
}

/// **The hook gets each batch once, in batch order, as it is opened, and
/// the block assembled from them is the block** (`docs/spec/streaming.md`
/// §1, §2). `guests/shards`' six shards (`tests/block.rs`) at one a batch
/// and one in flight: the first add/sub shard fills mid-run, so its batch,
/// 0, is opened and handed over before the execution ends; every batch comes
/// in batch order, the window shards' last. Every event is its batch of the
/// block, which verifies, and is the block at eight in flight, byte for
/// byte. At two a batch and the default in flight, the same.
#[test]
#[ignore = "proves the shards statement four times"]
fn e3_one_event_a_batch_in_batch_order() {
    let setup = common::shards_setup();
    let io = empty_io();
    let (block, events) = with_events(&setup, &io, 1, common::ALONE, 0);
    events_are_the_blocks(&setup, &block, &events, common::ALONE, 0);
    let (other, _, _) = proved(&setup, &io, common::ALONE, 8, 0);
    assert!(
        other.to_bytes() == block.to_bytes(),
        "one a batch: the schedule moved a byte"
    );
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("it verifies");

    let (block, events) = with_events(&setup, &io, common::IN_FLIGHT, 2, 0);
    assert_eq!(ranges(&block), [[0, 2], [2, 4], [4, 6]]);
    events_are_the_blocks(&setup, &block, &events, 2, 0);
    let (other, _, _) = proved(&setup, &io, 2, 1, 0);
    assert!(
        other.to_bytes() == block.to_bytes(),
        "two a batch: the schedule moved a byte"
    );
}

/// **A run of `K` at least the statement's is one batch**
/// (`docs/spec/proof.md` §5.1). `guests/shards`' statement at
/// [`common::WHOLE`], at layer 1 as a node is proved: one batch, handed over
/// once, with every shard, at the exit; the block verifies at layer 1 and is
/// the same at one in flight, byte for byte.
#[test]
#[ignore = "proves the shards statement twice"]
fn e3_a_run_of_the_whole_statement_is_one_batch() {
    let setup = common::shards_setup();
    let io = empty_io();
    let (block, events) = with_events(&setup, &io, common::IN_FLIGHT, common::WHOLE, 1);
    assert_eq!(ranges(&block), [[0, 6]]);
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].shards.len(), 6);
    events_are_the_blocks(&setup, &block, &events, common::WHOLE, 1);
    let (plain, _, _) = proved(&setup, &io, common::WHOLE, 1, 1);
    assert!(
        plain.to_bytes() == block.to_bytes(),
        "the schedule moved a byte"
    );
    verifier::verify_block(&setup.vk, &block, block.statement(), 1).expect("it verifies at 1");
}
