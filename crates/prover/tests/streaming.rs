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
//! and holds it to the streamed block byte for byte — at three cuts in
//! `the_cut_moves_the_openings_and_nothing_else`, on one thread in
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
//! `prove_block_streaming_events` hands each batch over as it is opened, one
//! event a batch in the order they open, and moves no byte of the block
//! (`docs/spec/orchestration.md` §2).
//!
//! `a_lagging_opening_backs_batches_up_within_the_held_cap` makes the backlog
//! the held cap bounds on purpose, every opening delayed by
//! `APOGEE_OPEN_DELAY_MS`, a measurement switch (`docs/spec/streaming.md`
//! §2): the variable is the process's, so the suite runs one test at a time.
//!
//! Every test here is `#[ignore]`d and proves real statements: run with
//! `cargo test --release -p prover --test streaming -- --include-ignored
//! --test-threads=1`.

mod common;

use common::{empty_io, setup};
use emulator::GuestIo;
use prover::{
    prove_block_streaming, prove_block_streaming_batched, prove_block_streaming_events,
    prove_block_streaming_planned, root_successor, BatchCut, BatchReady, Pass1, Pass2,
    PlannedBatch, ProverError, ProverSetup, StreamingReport,
};
use verifier_core::{BlockProof, MAX_BATCH_SHARDS};

/// Every batch's range, in order.
fn ranges(block: &BlockProof) -> Vec<[u32; 2]> {
    block.openings().iter().map(|o| [o.start, o.end]).collect()
}

/// The block `prove_block_streaming_planned` proves at eight in flight in
/// both passes under `cut`, pass 2 under its **tightest kept cap**, the held
/// floor of its statement under that cut (`docs/spec/streaming.md` §2, "The
/// floor"), and its report and floor. What pass 2 holds for the openings is
/// at most the floor, which the report names as the cap.
fn under_the_floor(
    label: &str,
    setup: &ProverSetup,
    io: &GuestIo,
    cut: BatchCut,
) -> (BlockProof, StreamingReport, u64) {
    let mut floor = 0;
    let (block, report) = prove_block_streaming_planned(
        setup,
        io,
        8,
        |pass1: &Pass1| {
            let batches = setup.statement_batches(&pass1.counts, &cut)?;
            floor = setup.held_floor(pass1, &PlannedBatch::ranges(&batches), 0);
            Ok(Pass2 {
                cut: cut.clone(),
                max_in_flight: 8,
                held: Some(floor),
            })
        },
        |_| {},
        0,
    )
    .expect("the block proves under its floor");
    assert_eq!(report.held_cap, Some(floor), "{label}: the plan's cap");
    assert!(
        report.held_bytes <= floor,
        "{label}: {} bytes held over a cap of {floor}",
        report.held_bytes
    );
    println!(
        "{label}: floor {floor} bytes, held at most {}, {} claims waited",
        report.held_bytes, report.held_waits
    );
    (block, report, floor)
}

/// The same statement at one shard in flight and at eight is the same block,
/// under one cut.
///
/// Shards are placed by their statement position, each proof is a function
/// of the global state and its own columns, and the batches are cut from the
/// statement, each opened in its own transcript whenever its last shard is
/// proved, so the schedule cannot reach a challenge — the same argument
/// `docs/spec/streaming.md` §5 makes about the thread count, and the same one
/// that makes `max_in_flight` safe to tune. At one in flight and at eight a
/// batch closes at other moments, and the bytes are the same; and at eight
/// under the held cap of the statement's floor, which holds claims back
/// while a batch is closing (`docs/spec/streaming.md` §2, "The held cap"),
/// they are the same again, the held bytes within the floor.
/// `tests/block.rs`'s `the_block_does_not_depend_on_the_thread_count` is the
/// other half: this one varies the worker count, that one the pool.
fn same_at_one_and_eight(
    label: &str,
    setup: &ProverSetup,
    io: &GuestIo,
    cut: BatchCut,
) -> (BlockProof, StreamingReport) {
    let (one, r1) =
        prove_block_streaming_batched(setup, io, 1, cut.clone(), 0).expect("one at a time");
    let (eight, r8) =
        prove_block_streaming_batched(setup, io, 8, cut.clone(), 0).expect("eight at a time");
    assert_eq!(
        one.to_bytes(),
        eight.to_bytes(),
        "{label}: the block depends on max_in_flight"
    );
    // And under the tightest cap pass 2 keeps, which holds claims back: the
    // same bytes.
    let (capped, _, _) = under_the_floor(label, setup, io, cut.clone());
    assert_eq!(
        one.to_bytes(),
        capped.to_bytes(),
        "{label}: the block depends on the held cap"
    );
    // And it is a block a verifier accepts, which is a different claim from
    // equality: two runs of a broken prover would agree and neither verify.
    verifier::verify_block(&setup.vk, &one, one.statement(), 0)
        .expect("the streamed block verifies");
    assert_eq!(r1.peak_in_flight, 1, "{label}: one shard at a time");
    assert!(
        r8.peak_in_flight >= 1 && r8.peak_in_flight <= 8,
        "{label}: {} shards in flight above the bound 8",
        r8.peak_in_flight
    );
    assert_eq!(r1.cycles, r8.cycles, "{label}: the cycle count");
    assert_eq!(r1.shards, r8.shards, "{label}: the shard count");
    assert_eq!(
        r1.shards,
        one.shard_proofs().len(),
        "{label}: the report's shard count is the block's"
    );
    // The openings' measures: one batch per opening, under the cut given,
    // the openings and their tail parts of pass 2. What is held at once
    // depends on when batches close, so only a cut of one batch, which closes
    // with the last shard and holds every shard then, holds the same at both.
    for r in [&r1, &r8] {
        assert_eq!(r.batches, one.openings().len(), "{label}: the batch count");
        assert_eq!(r.cut, cut, "{label}: the cut given");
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
            r1.held_bytes, r8.held_bytes,
            "{label}: one batch holds every shard as it closes"
        );
    }
    (one, r8)
}

/// `guests/addsub`'s statement: `INIT_TEARDOWN`, one add/sub shard and the two
/// public windows — the `Cycles` arm, and the cheapest real statement there is
/// — under the default cut, its four shards one batch, and at two shards a
/// batch: `INIT_TEARDOWN`'s, its one leading window shard, alone, then two and
/// one, the batches each closing on a shard proved at another time.
#[test]
#[ignore = "proves the addsub statement six times"]
fn a1_the_streamed_block_does_not_depend_on_max_in_flight() {
    let (block, r8) = same_at_one_and_eight("addsub", &setup(), &empty_io(), BatchCut::DEFAULT);
    assert_eq!(ranges(&block), [[0, 4]], "addsub: one batch");
    // Its one add/sub shard is a partial buffer, proved alone at exit, and its
    // three window shards are one round after it — so the peak is the window
    // round, which `peak_in_flight` counts.
    assert_eq!(
        r8.peak_in_flight, 3,
        "addsub: the window families' round is the largest"
    );
    let two = BatchCut {
        per: 2,
        ..BatchCut::DEFAULT
    };
    let (block, _) = same_at_one_and_eight("addsub, two a batch", &setup(), &empty_io(), two);
    assert_eq!(
        ranges(&block),
        [[0, 1], [1, 3], [3, 4]],
        "addsub: three batches"
    );
}

/// **A block cut by the budget verifies** (`docs/spec/streaming.md` §2). The
/// addsub statement under a budget of its two public windows' root successor
/// class: `INIT_TEARDOWN` and the add/sub shard each exceed it alone and are
/// batches alone, the two windows are one batch at the budget exactly — where
/// the shard bound alone makes the four one batch — and the block verifies.
#[test]
#[ignore = "proves the addsub statement"]
fn a3_a_block_cut_by_the_budget_verifies() {
    let setup = setup();
    let archive = common::archive(&setup.program);
    let counts = prover::statement_inputs(&setup, &archive)
        .expect("the statement")
        .shard_counts;
    let kinds = setup.statement_kinds(&counts);
    let budget = root_successor(&kinds[2..]).expect("the two windows plan");
    let cut = BatchCut {
        per: MAX_BATCH_SHARDS,
        budget,
        menu: None,
    };
    let cut_of = |cut: &BatchCut| {
        PlannedBatch::ranges(&setup.statement_batches(&counts, cut).expect("no menu"))
    };
    assert_eq!(cut_of(&BatchCut::DEFAULT), [[0, 4]]);
    assert_eq!(cut_of(&cut), [[0, 1], [1, 2], [2, 4]]);

    let (block, report) =
        prove_block_streaming_batched(&setup, &empty_io(), common::IN_FLIGHT, cut, 0)
            .expect("it proves");
    assert_eq!(ranges(&block), [[0, 1], [1, 2], [2, 4]]);
    assert_eq!(report.batches, 3);
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("it verifies");
}

/// **The default path takes the machine's cut** (`docs/spec/streaming.md`
/// §2): `prove_block_streaming`'s block is `prove_block_streaming_batched`'s
/// under `ProverSetup::machine_cut` of its statement, byte for byte, and its
/// report names that cut; the archived path under the same cut makes the
/// same block, so on one machine the two paths agree. The cut itself is the
/// machine's, and only its being one cut is asserted.
#[test]
#[ignore = "proves the addsub statement three times"]
fn a4_the_default_path_takes_the_machines_cut() {
    let setup = setup();
    let io = empty_io();
    let (block, report) =
        prove_block_streaming(&setup, &io, common::IN_FLIGHT, 0).expect("the block proves");
    let cut = setup
        .machine_cut(block.shard_counts(), common::IN_FLIGHT)
        .expect("this machine's cut");
    assert_eq!(report.cut, cut, "the report names the machine's cut");
    assert_eq!(
        ranges(&block),
        PlannedBatch::ranges(
            &setup
                .statement_batches(block.shard_counts(), &cut)
                .expect("no menu")
        )
    );
    let (given, _) = prove_block_streaming_batched(&setup, &io, common::IN_FLIGHT, cut.clone(), 0)
        .expect("the block proves under the cut given");
    assert!(
        given.to_bytes() == block.to_bytes(),
        "the machine's cut given is the default path's block"
    );
    let mut archive = common::archive(&setup.program);
    let plan = trace::plan_shards(archive.cycle_profile(), &setup.program.config);
    let archived = prover::prove_block(&setup, &mut archive, &plan, cut, prover::Resume::Refuse, 0)
        .expect("the archived block proves");
    assert!(
        archived.to_bytes() == block.to_bytes(),
        "under one machine's cut the archived block is the streamed one"
    );
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("it verifies");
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
    let (block, _) =
        prove_block_streaming(&setup, &io, prover::DEFAULT_MAX_IN_FLIGHT, 0).expect("it proves");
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

/// The block `prove_block_streaming_events` proves under `cut` at
/// `max_in_flight` and `layer`, and the batches it handed over, in the order
/// it handed them. The cut is asked for once, of pass 1's shard counts, the
/// statement's.
fn with_events(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    cut: BatchCut,
    layer: u32,
) -> (BlockProof, Vec<BatchReady>) {
    let mut events = Vec::new();
    let mut asked: Vec<Vec<u32>> = Vec::new();
    let (block, report) = prove_block_streaming_events(
        setup,
        io,
        max_in_flight,
        |counts: &[u32]| {
            asked.push(counts.to_vec());
            cut.clone()
        },
        |ready| events.push(ready),
        layer,
    )
    .expect("the block proves");
    assert_eq!(
        asked,
        [block.statement().shard_counts.clone()],
        "the cut is made once, of the statement's shard counts"
    );
    assert_eq!(report.cut, cut, "the cut given");
    assert_eq!(report.batches, events.len(), "one event a batch");
    (block, events)
}

/// The events are the block's batches: one a batch, each its batch's
/// opening and shard proofs, the batch count, pass 1's statement — the
/// block's but its roots —, the verifier's `glob` at `layer`, the key and
/// the layer.
fn events_are_the_blocks(
    setup: &ProverSetup,
    block: &BlockProof,
    events: &[BatchReady],
    layer: u32,
) {
    let n = block.openings().len();
    let mut seen: Vec<usize> = events.iter().map(|e| e.batch).collect();
    seen.sort_unstable();
    assert_eq!(seen, (0..n).collect::<Vec<_>>(), "one event a batch");
    let glob = verifier_core::derive_global_phase(&setup.vk, block.statement(), layer)
        .expect("the statement's global phase");
    let mut pass1 = block.statement().clone();
    pass1.memory_roots.clear();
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
        assert!(*e.statement == pass1, "batch {b}: pass 1's statement");
        assert!(*e.vk == setup.vk, "batch {b}: the key");
        assert_eq!(e.layer, layer, "batch {b}: the layer");
    }
}

/// **The hook hands each batch over once, as it is opened, and moves no
/// byte** (`docs/spec/orchestration.md` §2). `guests/shards`' six shards
/// (`tests/block.rs`) at one a batch and one in flight: the first add/sub
/// shard fills mid-run, so its batch, 1, is opened and handed over first,
/// before the execution ends; the window shards' batches, 0, 4 and 5, come
/// last, in their round's statement order. Every event is its batch of the
/// block, and the block is `prove_block_streaming_batched`'s, byte for byte.
/// At two a batch and the default in flight, the same, the order the
/// schedule's.
#[test]
#[ignore = "proves the shards statement four times"]
fn e3_one_event_a_batch_in_opening_order() {
    let setup = common::shards_setup();
    let io = empty_io();
    let (block, events) = with_events(&setup, &io, 1, common::ALONE, 0);
    events_are_the_blocks(&setup, &block, &events, 0);
    let order: Vec<usize> = events.iter().map(|e| e.batch).collect();
    assert_eq!(
        order[0], 1,
        "the mid-run batch is handed over first: {order:?}"
    );
    assert_eq!(
        order[3..],
        [0, 4, 5],
        "the window shards' batches are handed over last: {order:?}"
    );
    let (batched, _) =
        prove_block_streaming_batched(&setup, &io, 1, common::ALONE, 0).expect("the block proves");
    assert!(
        batched.to_bytes() == block.to_bytes(),
        "one a batch: the hook moved a byte"
    );
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("it verifies");

    let two = BatchCut {
        per: 2,
        ..BatchCut::DEFAULT
    };
    let (block, events) = with_events(&setup, &io, common::IN_FLIGHT, two.clone(), 0);
    assert_eq!(ranges(&block), [[0, 1], [1, 3], [3, 5], [5, 6]]);
    events_are_the_blocks(&setup, &block, &events, 0);
    let (batched, _) = prove_block_streaming_batched(&setup, &io, common::IN_FLIGHT, two, 0)
        .expect("the block proves");
    assert!(
        batched.to_bytes() == block.to_bytes(),
        "two a batch: the hook moved a byte"
    );
}

/// **A node's cut is one batch** (`docs/spec/orchestration.md` §1).
/// `guests/shards`' statement under `BatchCut::WHOLE`, at layer 1 as a leaf
/// is proved: one batch, its `INIT_TEARDOWN` shard not split off, handed
/// over once, with every shard, at the exit; the block verifies at layer 1
/// and is `prove_block_streaming_batched`'s under `WHOLE`, byte for byte.
#[test]
#[ignore = "proves the shards statement twice"]
fn e3_whole_is_one_batch() {
    let setup = common::shards_setup();
    let io = empty_io();
    let (block, events) = with_events(&setup, &io, common::IN_FLIGHT, BatchCut::WHOLE, 1);
    assert_eq!(ranges(&block), [[0, 6]]);
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].shards.len(), 6);
    events_are_the_blocks(&setup, &block, &events, 1);
    let (batched, _) =
        prove_block_streaming_batched(&setup, &io, common::IN_FLIGHT, BatchCut::WHOLE, 1)
            .expect("the block proves");
    assert!(
        batched.to_bytes() == block.to_bytes(),
        "the hook moved a byte"
    );
    verifier::verify_block(&setup.vk, &block, block.statement(), 1).expect("it verifies at 1");
}

/// **A plan sets pass 2 and moves no byte but its cut's**
/// (`docs/spec/streaming.md` §2, §5). `guests/shards`' statement, pass 1 at
/// eight in flight and pass 2 at one under two shards a batch: the plan is
/// asked once, with the statement's shard counts and its claim order, every
/// position once; the report records eight and one, and no cap; the events
/// are the block's batches; and the block is `prove_block_streaming_batched`'s
/// under the plan's cut, at eight in both passes, byte for byte — and at
/// eight under the held cap of its floor, at two shards a batch and at one,
/// each within its floor. A plan that refuses, `ProverError::Capacity`,
/// refuses the block as it is, after pass 1, and hands no batch over.
#[test]
#[ignore = "proves the shards statement five times and runs its pass 1 once more: the dev server"]
fn e3_a_plan_sets_pass_2_and_moves_no_byte() {
    let setup = common::shards_setup();
    let io = empty_io();
    let two = BatchCut {
        per: 2,
        ..BatchCut::DEFAULT
    };
    let mut asked: Vec<Pass1> = Vec::new();
    let mut events = Vec::new();
    let (block, report) = prove_block_streaming_planned(
        &setup,
        &io,
        8,
        |pass1: &Pass1| {
            asked.push(pass1.clone());
            Ok(Pass2 {
                cut: two.clone(),
                max_in_flight: 1,
                held: None,
            })
        },
        |ready| events.push(ready),
        0,
    )
    .expect("the block proves");
    assert_eq!(asked.len(), 1, "the plan is made once");
    assert_eq!(
        asked[0].counts,
        block.statement().shard_counts,
        "of the statement's shard counts"
    );
    let mut order = asked[0].order.clone();
    order.sort_unstable();
    assert_eq!(
        order,
        (0..block.shard_proofs().len() as u32).collect::<Vec<_>>(),
        "and its claim order, every position once"
    );
    assert_eq!((report.held_cap, report.held_waits), (None, 0), "no cap");
    assert_eq!(
        (report.pass1_max_in_flight, report.pass2_max_in_flight),
        (8, 1),
        "each pass's bound"
    );
    assert!(report.peak_in_flight <= 8, "{report:?}");
    assert_eq!(report.cut, two, "the plan's cut");
    assert_eq!(ranges(&block), [[0, 1], [1, 3], [3, 5], [5, 6]]);
    events_are_the_blocks(&setup, &block, &events, 0);
    let (batched, _) = prove_block_streaming_batched(&setup, &io, 8, two.clone(), 0)
        .expect("the block proves under the plan's cut");
    assert!(
        batched.to_bytes() == block.to_bytes(),
        "pass 2's concurrency moved a byte"
    );
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("it verifies");
    let (capped, _, _) = under_the_floor("shards, two a batch", &setup, &io, two);
    assert!(
        capped.to_bytes() == block.to_bytes(),
        "the held cap moved a byte"
    );
    let (alone, report, _) = under_the_floor("shards, one a batch", &setup, &io, common::ALONE);
    let (batched, _) =
        prove_block_streaming_batched(&setup, &io, 8, common::ALONE, 0).expect("the block proves");
    assert!(
        alone.to_bytes() == batched.to_bytes(),
        "one a batch: the held cap moved a byte"
    );
    assert_eq!(report.batches, alone.shard_proofs().len());

    let capacity = ProverError::Capacity {
        required: 1 << 40,
        available: 1 << 30,
    };
    let mut handed = 0;
    let refused = prove_block_streaming_planned(
        &setup,
        &io,
        8,
        |_: &Pass1| Err(capacity.clone()),
        |_| handed += 1,
        0,
    );
    assert_eq!(refused.map(|_| ()), Err(capacity), "the plan's refusal");
    assert_eq!(handed, 0, "no batch was handed over");
}

/// `APOGEE_OPEN_DELAY_MS` set to `ms` milliseconds, or unset for `None`, for
/// as long as this lives, and put back as it was after, a panic among the
/// ways it ends: the variable is the process's (the suite's header).
struct OpenDelay(Option<std::ffi::OsString>);

impl OpenDelay {
    fn set(ms: Option<u64>) -> OpenDelay {
        let before = std::env::var_os(prover::OPEN_DELAY_VAR);
        match ms {
            Some(ms) => std::env::set_var(prover::OPEN_DELAY_VAR, ms.to_string()),
            None => std::env::remove_var(prover::OPEN_DELAY_VAR),
        }
        OpenDelay(before)
    }
}

impl Drop for OpenDelay {
    fn drop(&mut self) {
        match self.0.take() {
            Some(before) => std::env::set_var(prover::OPEN_DELAY_VAR, before),
            None => std::env::remove_var(prover::OPEN_DELAY_VAR),
        }
    }
}

/// What every opening of [`a_lagging_opening_backs_batches_up_within_the_held_cap`]
/// sleeps, in milliseconds: an opening's own wall clock several times over,
/// so its shards close batches faster than the openings end.
const LAG_MS: u64 = 2_000;

/// `guests/fib`'s steps there: about 15 million cycles, 19 shards at `2^20`,
/// 13 of them full mid-run (`common::fib_params`).
const FIB_STEPS: u32 = 200_000;

/// **A lagging opening backs batches up, and the held cap holds them**
/// (`docs/spec/streaming.md` §2, "The opening delay", "The held cap").
/// `guests/fib`'s run of [`FIB_STEPS`] steps at one shard a batch, eight in
/// flight in both passes, every opening delayed [`LAG_MS`] by
/// `APOGEE_OPEN_DELAY_MS`. Uncapped, the shards proved beside an opening
/// close their batches behind it and are held, so pass 2 holds more than the
/// floor, at one a batch its costliest family's held bound; under the
/// floor's cap, claims wait while a batch is closing, and what is held stays
/// within it. Every opening slept, and both blocks are the one proved
/// without the delay, byte for byte, which verifies.
///
/// A statement of a few shards may not show it: a held shard's columns are
/// at their backings' widths, a part of the bound's 8 bytes an entry, and
/// `guests/shards`' three `2^20` shards may hold less together than its
/// jump/branch family's bound alone, the floor.
#[test]
#[ignore = "proves fib's 200,000 steps three times, two of them with every opening delayed: the dev server"]
fn a_lagging_opening_backs_batches_up_within_the_held_cap() {
    let setup = common::fib_setup();
    let io = common::fib_io(FIB_STEPS);
    let cut = common::ALONE;
    let plain = {
        let _unset = OpenDelay::set(None);
        prove_block_streaming_batched(&setup, &io, 8, cut.clone(), 0)
            .expect("the block proves")
            .0
    };
    let lag = OpenDelay::set(Some(LAG_MS));
    let (lagging, open) = prove_block_streaming_batched(&setup, &io, 8, cut.clone(), 0)
        .expect("the block proves, its openings delayed");
    let (capped, held, floor) = under_the_floor("fib, openings delayed", &setup, &io, cut);
    drop(lag);

    assert!(
        lagging.to_bytes() == plain.to_bytes(),
        "uncapped: the delay moved a byte"
    );
    assert!(
        capped.to_bytes() == plain.to_bytes(),
        "capped: the delay moved a byte"
    );
    let shards = plain.shard_proofs().len();
    assert_eq!(open.batches, shards, "one shard a batch");
    for (r, run) in [(&open, "uncapped"), (&held, "capped")] {
        assert!(
            r.open_ns >= shards as u64 * LAG_MS * 1_000_000,
            "{run}: every opening slept {LAG_MS} ms: {r:?}"
        );
    }
    assert_eq!(
        (open.held_cap, open.held_waits),
        (None, 0),
        "uncapped: no cap"
    );
    assert!(
        held.held_bytes <= floor,
        "capped: {} bytes held over the cap of {floor}",
        held.held_bytes
    );
    assert!(
        held.held_waits > 0,
        "capped: no claim waited on a lagging opening: {held:?}"
    );
    assert!(
        open.held_bytes > floor,
        "uncapped: {} bytes held, within the cap of {floor}: no backlog formed",
        open.held_bytes
    );
    let gib = |b: u64| b as f64 / (1u64 << 30) as f64;
    let s = |ns: u64| ns as f64 / 1e9;
    println!(
        "fib, {FIB_STEPS} steps, {shards} shards one a batch, openings delayed {LAG_MS} ms: \
         floor {floor} B ({:.2} GiB); uncapped held {} B ({:.2} GiB), open {:.1} s, tail {:.1} s, \
         pass 2 {:.1} s; capped held {} B ({:.2} GiB), {} claims waited, open {:.1} s, pass 2 {:.1} s",
        gib(floor),
        open.held_bytes,
        gib(open.held_bytes),
        s(open.open_ns),
        s(open.open_tail_ns),
        s(open.pass2_ns),
        held.held_bytes,
        gib(held.held_bytes),
        held.held_waits,
        s(held.open_ns),
        s(held.pass2_ns)
    );
    verifier::verify_block(&setup.vk, &plain, plain.statement(), 0).expect("it verifies");
}
