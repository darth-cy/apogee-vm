//! One execution proved as a **block**.
//!
//! `#[ignore]`d, and CI does not run it: the statement holds three `2^20`
//! shards, and the circuit is what makes it big. Run it with
//!
//! ```text
//! cargo test --release -p prover --test block -- --include-ignored --test-threads=1
//! ```
//!
//! The statement is `guests/shards`' (`tests/common/mod.rs`): a counted loop
//! whose `ADD_SUB_LUI_AUIPC` family runs past `2^20` cycles, so the plan cuts it
//! into **two shards of one family**, with `JUMP_BRANCH_SLT` in one shard,
//! `INIT_TEARDOWN` in one, and `ZERO_WINDOWS` in none, because nothing in the
//! guest touches RAM. `PUBLIC_INPUT` and `PUBLIC_OUTPUT` each prove one shard in
//! every statement and `ADVICE_WINDOWS` proves none without advice, so the
//! block is **six** shards: three `2^20`, one `2^16` and two `2^12`.

mod common;

use constants::family;
use field::{Fp, Fp2};
use prover::{
    global_commit_phase, open_batch, prove_shard_columns, public_inputs, shard_columns,
    statement_inputs, ProverSetup, ProvingContext,
};
use trace::TraceArchive;
use verifier::{verify_block, verify_shard};
use verifier_core::{
    statement_shards, BlockProof, Opening, OpeningBatch, ShardProof, VerifyError, TRIVIAL_TS_WINDOW,
};

const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
const JBS: u32 = family::JUMP_BRANCH_SLT;
const INIT: u32 = family::INIT_TEARDOWN;
const ZERO: u32 = family::ZERO_WINDOWS;

/// The honest block, and the execution it was proved from.
///
/// The block comes from the one proving path, `prove_block_streaming`. The
/// archive beside it is **not** proved from: it is the execution, held so that
/// the tests below can read its cycle profile and build one shard's columns
/// for the tamper twin — `statement_inputs` and `shard_columns` are the
/// per-shard component `checker::TamperHarness` is built on, and they are
/// path-neutral (`docs/spec/streaming.md` §6).
fn proved() -> (ProverSetup, TraceArchive, BlockProof) {
    let setup = common::shards_setup();
    let archive = common::shards_archive(&setup.program);
    let block = common::streamed(&setup, &common::empty_io());
    (setup, archive, block)
}

/// Where shard `p`'s opening is in `block`: the batch `[p, p + 1)`, the shard
/// alone, which is what `verify_shard` takes with the shard
/// (`docs/spec/proof.md` §5.1).
fn alone(block: &BlockProof, p: usize) -> usize {
    let p = p as u32;
    block
        .openings()
        .iter()
        .position(|o| [o.start, o.end] == [p, p + 1])
        .unwrap_or_else(|| panic!("shard {p} is not a batch alone"))
}

/// Shard `p`'s opening, the batch of it alone.
fn opening(block: &BlockProof, p: usize) -> &Opening {
    &block.openings()[alone(block, p)].opening
}

/// Shard `at` of the statement `ctx` committed, proved from `archive` by the
/// per-shard component the streaming prover's workers run, and opened alone.
fn prove_alone(
    ctx: &ProvingContext,
    archive: &TraceArchive,
    at: usize,
) -> (ShardProof, OpeningBatch) {
    let statement = &ctx.global.statement;
    let (family, index) = statement_shards(&ctx.setup.vk.config, &statement.shard_counts)[at];
    let columns = shard_columns(ctx.setup, archive, family, index, &statement.windows)
        .expect("the shard's columns");
    let (proof, held, _) = prove_shard_columns(ctx, family, index, columns);
    (proof, open_batch(ctx, at as u32, vec![held]).0)
}

/// One execution split across two shards of one family proves to a
/// `BlockProof` and verifies; the global challenges are squeezed exactly once,
/// after every absorb; nothing chains a pc across the shard boundary; a
/// family with zero shards is valid; and the public data reads through the
/// serialized proof alone.
#[test]
#[ignore]
fn a1_a3_a8_a9_the_two_shard_block_proves_and_verifies() {
    let (setup, archive, block) = proved();

    // The plan: two shards of ADD_SUB_LUI_AUIPC, one of JUMP_BRANCH_SLT, one
    // INIT_TEARDOWN, no ZERO_WINDOWS, and the public-value and advice families
    // — one shard each for the two public windows and none for the advice.
    // **Why** there are two add/sub shards is the occupancy: the guest's
    // add/sub family runs past its height, and there is no smaller height a
    // cycle-owning family can have.
    assert_eq!(
        setup.program.config.families,
        vec![
            (ADD, 1 << 20),
            (JBS, 1 << 20),
            (INIT, 1 << 16),
            (ZERO, 1 << 16),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, 1 << 16),
        ]
    );
    let occupancy = |f: u32| {
        archive
            .cycle_profile()
            .counts
            .iter()
            .find(|(g, _)| *g == f)
            .expect("a config family")
            .1
    };
    assert!(
        occupancy(ADD) > 1 << 20 && occupancy(ADD) <= 2 << 20,
        "the add/sub family spills into exactly one more shard"
    );
    assert!(occupancy(JBS) <= 1 << 20, "the jump family fits one shard");
    assert_eq!(block.shard_counts(), &[2, 1, 1, 0, 1, 1, 0]);
    assert_eq!(
        block.reconciliation().records.len(),
        6,
        "one record per statement shard"
    );
    assert_eq!(
        block
            .reconciliation()
            .records
            .iter()
            .map(|r| (r.family, r.shard_index))
            .collect::<Vec<_>>(),
        statement_shards(&setup.program.config, block.shard_counts()),
        "records in statement order"
    );

    // The two-shard block verifies.
    assert_eq!(verify_block(&setup.vk, &block, block.statement()), Ok(()));

    // Every shard of the block also verifies alone through `verify_shard`,
    // whose steps `verify_block` composes, with its batch's opening: the
    // prover cuts one shard a batch.
    assert_eq!(block.openings().len(), 6, "one batch per shard");
    for (p, shard) in block.shard_proofs().iter().enumerate() {
        assert_eq!(
            verify_shard(&setup.vk, shard, opening(&block, p), block.statement()),
            Ok(())
        );
    }

    // A family in the VmConfig with zero occurrences proves zero shards, and
    // the count reads 0 through the stable API.
    assert_eq!(block.shard_count(ZERO), 0);
    assert!(
        block
            .reconciliation()
            .records
            .iter()
            .all(|r| r.family != ZERO),
        "a zero-shard family has no record"
    );

    // The public-data contract, through the wire form only.
    let bytes = block.to_bytes();
    let read = BlockProof::from_bytes(&bytes).expect("a block round-trips");
    assert_eq!(read.to_bytes(), bytes, "byte for byte");
    assert_eq!(read.config(), &setup.program.config);
    assert_eq!(read.shard_counts(), &[2, 1, 1, 0, 1, 1, 0]);
    assert_eq!(read.shard_count(ADD), 2);
    assert_eq!(read.shard_count(ZERO), 0);
    assert_eq!(read.shard_proofs().len(), 6);
    assert_eq!(read.reconciliation(), block.reconciliation());
    assert_eq!(verify_block(&setup.vk, &read, read.statement()), Ok(()));

    // The structural schema assertion: **no field of a shard's or a block's
    // public data is a boundary or successor pc**. These two
    // destructurings are exhaustive, so a field added to either type fails to
    // compile here rather than passing unexamined.
    let ShardProof {
        family: _,
        shard_index: _,
        ts_window: _,
        global_digest: _,
        witness_commitment: _,
        outputs: _,
        gkr: _,
    } = block.shard_proofs()[0].clone();
    let BlockProof {
        config: _,
        statement: _,
        shards: _,
        openings: _,
    } = block.clone();

    // The global commit phase's tape is the pre-fork order of
    // `docs/spec/proof.md` §2, its five memory challenges and its digest are
    // drawn once each and strictly after every absorb, and no line of it
    // carries a tag that could chain a pc.
    let tape = checker::check_global_tape(&setup.vk, block.statement())
        .expect("the phase keeps the pre-fork order");
    let squeezes: Vec<&String> = tape.iter().filter(|l| l.starts_with("squeeze")).collect();
    assert_eq!(squeezes.len(), 6, "five memory challenges and the digest");
    assert_eq!(
        tape.iter().position(|l| l.starts_with("squeeze")),
        Some(tape.len() - 6),
        "every squeeze follows every absorb"
    );
    let tags: Vec<&str> = tape
        .iter()
        .map(|l| l.split(' ').nth(1).expect("a tag name"))
        .collect();
    for tag in &tags {
        assert!(
            [
                "PROTOCOL_SUITE",
                "VM_CONFIG",
                "SHARD_COUNTS",
                "MEMORY_WINDOWS",
                "PROGRAM_IDENTITY",
                "PUBLIC_INPUTS",
                "MEMORY_COMMITMENT",
                "MEMORY_BOUNDARY",
                "MEMORY_CHALLENGE",
                "GLOBAL_STATE_DIGEST",
            ]
            .contains(tag),
            "the global tape carries {tag}, which G1-G9 does not"
        );
    }

    // The windows the plan claims: within the family, ordered and disjoint;
    // across families, freely overlapping, because cycle numbers are global
    // and two families interleave.
    let records = block.reconciliation().records;
    let window = |f: u32, i: u32| {
        records
            .iter()
            .find(|r| (r.family, r.shard_index) == (f, i))
            .expect("a record")
            .ts_window
    };
    assert_eq!(
        window(INIT, 0),
        TRIVIAL_TS_WINDOW,
        "a family with no cycles"
    );
    let (first, second) = (window(ADD, 0), window(ADD, 1));
    assert!(first[0] < first[1] && first[1] <= second[0] && second[0] < second[1]);
    assert_eq!(first[0], 4, "row 0 of shard 0 is cycle 1");
    let jump = window(JBS, 0);
    assert!(
        jump[0] < first[1] && jump[1] > second[0],
        "the jump family's window overlaps both add/sub windows: {jump:?}"
    );
}

/// Every statement-binding twin and the swapped-window twin is refused, each
/// with the class the check that caught it names.
#[test]
#[ignore]
fn a4_a6_every_block_twin_is_refused() {
    let (setup, _, block) = proved();
    let honest = block.statement().clone();
    let statement = |e: &'static str| Err(VerifyError::Statement(e));

    // (a) A `PublicInputs` with a one-bit-different public I/O digest. The
    // block carries the statement it bound, so the mismatch is caught before
    // anything is replayed.
    let mut flipped = honest.clone();
    flipped.output.push(1);
    assert_eq!(
        verify_block(&setup.vk, &block, &flipped),
        statement("the block's statement is not the one given")
    );
    // ... and with the block's own copy moved to match, so checks 1 and 2 pass
    // and the digest is what has to catch it.
    //
    // **The block's answer is check 5's, not the shard loop's**, and that is
    // the verifier's split at work (`docs/spec/proof.md` §6): the five memory
    // challenges are drawn from the statement's own transcript (G8), so
    // re-deriving them from a different statement makes the honest roots' two
    // products disagree, and `verify_global_memory` runs before any shard is
    // verified (`verify_block`'s doc comment). The seed is still named, one
    // level down: the same proof under the same statement through
    // `verify_shard` is `Statement`, which is where `tests/acceptance.rs` pins
    // it.
    let mut twin = block.clone();
    twin.statement = flipped.clone();
    assert_eq!(
        verify_block(&setup.vk, &twin, &flipped),
        Err(VerifyError::MemoryArgument(
            "the statement's roots do not reconcile"
        ))
    );
    assert_eq!(
        verify_shard(&setup.vk, &twin.shards[0], opening(&twin, 0), &flipped),
        statement("the proof was made for another statement"),
        "the per-shard path still names the seed"
    );

    // (b) Another `ProgramIdentity`. An in-memory edit: such a key would not
    // load (`docs/spec/proof.md` §7.2), and checks 1 to 5 refuse it
    // anyway because G5 absorbs the identity.
    let mut other = setup.vk.clone();
    other.identity.0[0] += Fp::ONE;
    assert_eq!(
        verify_block(&other, &block, &honest),
        Err(VerifyError::MemoryArgument(
            "the statement's roots do not reconcile"
        )),
        "G5 absorbs the identity, so check 5's challenges move with it"
    );
    assert_eq!(
        verify_shard(&other, &block.shards[0], opening(&block, 0), &honest),
        statement("the proof was made for another statement"),
        "and the per-shard path names the seed"
    );
    // A key for another program refuses at the descriptor.
    let mut narrowed = setup.vk.clone();
    narrowed.config.bytecode_size_words += 1;
    assert_eq!(
        verify_block(&narrowed, &block, &honest),
        statement("the block's VmConfig is not the key's")
    );

    // (c) A descriptor with one family's shard count altered, the root and
    // memory commitment lists padded so the totals still line up: the count
    // is absorbed at G3, so the digest moves, and the shard set the counts
    // describe is no longer the proofs'. The pad is `JUMP_BRANCH_SLT`'s own
    // pair and commitment, at its own position.
    let mut counted = block.clone();
    counted.statement.shard_counts[1] = 2;
    let at = block
        .shards
        .iter()
        .position(|s| s.family == JBS)
        .expect("the statement proves one JUMP_BRANCH_SLT shard");
    let root = counted.statement.memory_roots[at];
    counted.statement.memory_roots.insert(at + 1, root);
    let commitment = counted.statement.memory_commitments[at].clone();
    counted
        .statement
        .memory_commitments
        .insert(at + 1, commitment);
    let claimed = counted.statement.clone();
    assert_eq!(
        verify_block(&setup.vk, &counted, &claimed),
        statement("the block has not one proof and root pair per shard")
    );
    // The same count change without the padding is refused earlier still.
    let mut bare = block.clone();
    bare.statement.shard_counts[1] = 2;
    let bare_statement = bare.statement.clone();
    assert_eq!(
        verify_block(&setup.vk, &bare, &bare_statement),
        statement("the statement has not one root pair per shard")
    );

    // Exchange two shards' claimed windows. The block's window rule catches it
    // before any shard is verified.
    let mut swapped = block.clone();
    let (a, b) = (swapped.shards[1].ts_window, swapped.shards[2].ts_window);
    swapped.shards[1].ts_window = b;
    swapped.shards[2].ts_window = a;
    assert_eq!(
        verify_block(&setup.vk, &swapped, &honest),
        statement("a family's shard time windows are not ordered and disjoint")
    );
    // The window is absorbed at S2, so the swap is refused a second,
    // independent way: each shard's own transcript is a different one.
    assert!(
        matches!(
            verify_shard(&setup.vk, &swapped.shards[1], opening(&block, 1), &honest),
            Err(VerifyError::Constraint { .. }) | Err(VerifyError::Lookup { .. })
        ),
        "a shard proved under one window does not verify under another"
    );
}

/// Omit one shard, **as an honest prover would prove the truncated
/// statement** — its counts, its memory commitments and its roots adjusted,
/// its global commit phase rerun, its remaining shards proved against it and
/// each opened alone. Verification then fails on the global read/write root
/// product, because the omitted shard's tuples are missing from one side of
/// the multiset.
#[test]
#[ignore]
fn a5_a_block_missing_a_shard_does_not_reconcile() {
    let setup = common::shards_setup();
    let archive = common::shards_archive(&setup.program);

    // The statement without `(ADD_SUB_LUI_AUIPC, 1)`, the last add/sub shard,
    // and without its memory commitment.
    let mut inputs = statement_inputs(&setup, &archive).expect("the statement");
    let shards = statement_shards(&setup.program.config, &inputs.shard_counts);
    let omitted = shards
        .iter()
        .position(|s| *s == (ADD, 1))
        .expect("the second add/sub shard");
    inputs.shard_counts[0] = 1;
    inputs.memory_commitments.remove(omitted);

    let global = global_commit_phase(&setup.vk, &inputs);
    let ctx = ProvingContext {
        setup: &setup,
        global,
    };
    let kept = statement_shards(&setup.program.config, &ctx.global.statement.shard_counts);
    assert_eq!(kept.len(), 5, "one shard fewer");
    let (proofs, openings): (Vec<ShardProof>, Vec<OpeningBatch>) = (0..kept.len())
        .map(|at| prove_alone(&ctx, &archive, at))
        .unzip();
    let statement = public_inputs(&ctx.global, &proofs);
    let truncated = BlockProof {
        config: setup.program.config.clone(),
        statement: statement.clone(),
        shards: proofs,
        openings,
    };
    assert_eq!(truncated.shard_count(ADD), 1, "the counts match the proofs");
    assert_eq!(
        verify_block(&setup.vk, &truncated, &statement),
        Err(VerifyError::MemoryArgument(
            "the statement's roots do not reconcile"
        )),
        "the omitted shard's memory events are missing from one side"
    );
}

/// Re-prove one shard with ONE corrupted trace cell and reassemble the
/// block. The cell is in the **second** add/sub shard, so what
/// the block catches is a defect in a shard the first one says nothing about.
/// The honest twin passes.
#[test]
#[ignore]
fn a7_a_corrupted_cell_in_the_second_shard_refuses_the_block() {
    let (setup, archive, honest) = proved();
    assert_eq!(verify_block(&setup.vk, &honest, honest.statement()), Ok(()));

    // A witness column is not part of the statement, so tampering one leaves
    // the statement and the global state exactly where they were. The rerun's
    // digest being the honest proofs' is the assertion that says so, and it is
    // what lets the twin reuse five honest shards.
    let inputs = statement_inputs(&setup, &archive).expect("the statement");
    let mut global = global_commit_phase(&setup.vk, &inputs);
    assert_eq!(
        global.digest,
        honest.shard_proofs()[0].global_digest,
        "a witness cell does not reach the global phase"
    );
    // The honest statement, whose roots the shards' proofs filled in.
    global.statement = honest.statement().clone();
    let ctx = ProvingContext {
        setup: &setup,
        global,
    };

    // `c0`, the add/sub family's low carry, on a live row of shard 1. No
    // lookup tuple reads it, so an honest prover recounts nothing; the sum
    // gate is what refuses it.
    let windows = honest.statement().windows.clone();
    let mut columns =
        shard_columns(&setup, &archive, ADD, 1, &windows).expect("the shard's columns");
    let wrap = constraints::family_circuit(ADD, 20)
        .expect("the add/sub circuit")
        .artifact
        .column("c0")
        .expect("the low carry");
    let at = columns
        .iter()
        .position(|(a, _)| *a == wrap)
        .expect("the carry column");
    let mut values: Vec<Fp> = (0..columns[at].1.len())
        .map(|i| columns[at].1.get_base(i))
        .collect();
    assert_eq!(values[0], Fp::ZERO, "row 0 of shard 1 does not carry");
    values[0] = Fp::ONE;
    columns[at].1 = poly::MultilinearPoly::new(poly::PolyBacking::Fp(values));

    let (tampered, held, _) = prove_shard_columns(&ctx, ADD, 1, columns);
    let mut twin = honest.clone();
    let position = statement_shards(&setup.program.config, twin.shard_counts())
        .iter()
        .position(|s| *s == (ADD, 1))
        .expect("the shard");
    // The shard's proof and its opening, the batch of it alone, as the honest
    // prover of the tampered columns makes them.
    let batch = alone(&twin, position);
    twin.shards[position] = tampered;
    twin.openings[batch] = open_batch(&ctx, position as u32, vec![held]).0;
    let statement = twin.statement().clone();
    assert!(
        matches!(
            verify_block(&setup.vk, &twin, &statement),
            Err(VerifyError::Constraint { .. })
        ),
        "one cell of one shard refuses the block"
    );
    // The honest twin, unchanged, still passes.
    assert_eq!(verify_block(&setup.vk, &honest, honest.statement()), Ok(()));
}

/// The assembled block is byte-identical for any thread count. Each shard
/// forks its own transcript from the global state, each opening batch runs
/// its own from the global state and its shards' digests, and both are
/// placed by statement position, so the schedule cannot reach a challenge.
///
/// **It is asserted where it lives, on one thread.** The
/// streaming prover's shards are proved by its own workers, which are not
/// threads of any pool a caller installs — their rayon work runs on the global
/// pool — so a one-thread `ThreadPool::install` around `prove_block_streaming`
/// would vary the thread count of the window batches and nothing else, and
/// still pass. The claim is two claims, and both are run inside the one-thread
/// pool here: the global commit phase, rebuilt from the archive as `a7`
/// rebuilds it, whose digest must be the streamed block's; and every shard's
/// proof and its opening, made by the per-shard component the pipeline's
/// workers run, which must be the streamed block's byte for byte.
/// `tests/streaming.rs` makes the companion claim over `max_in_flight`, the
/// other half of the schedule.
#[test]
#[ignore]
fn the_block_does_not_depend_on_the_thread_count() {
    let (setup, archive, reference) = proved();
    let order = statement_shards(&setup.program.config, reference.shard_counts());
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .expect("a one-thread pool");
    let serial: Vec<(ShardProof, OpeningBatch)> = pool.install(|| {
        let inputs = statement_inputs(&setup, &archive).expect("the statement");
        let mut global = global_commit_phase(&setup.vk, &inputs);
        assert_eq!(
            global.digest,
            reference.shard_proofs()[0].global_digest,
            "the global commit phase on one thread is the streamed block's"
        );
        global.statement = reference.statement().clone();
        let ctx = ProvingContext {
            setup: &setup,
            global,
        };
        (0..order.len())
            .map(|at| prove_alone(&ctx, &archive, at))
            .collect()
    });
    assert_eq!(serial.len(), reference.shard_proofs().len());
    for (at, ((family, index), (one, opened))) in order.iter().zip(&serial).enumerate() {
        assert_eq!(
            one.to_bytes(),
            reference.shard_proofs()[at].to_bytes(),
            "shard ({family}, {index}): proved on one thread from the archive, it is not \
             the streamed block's -- the thread count reached a proof, or the archive's \
             columns and the stream's disagree"
        );
        assert!(
            *opened == reference.openings()[alone(&reference, at)],
            "shard ({family}, {index}): opened on one thread from the archive, its batch is \
             not the streamed block's"
        );
    }
}

/// A multi-family block. `guests/mem` touches six execution families —
/// add/sub, jump/branch/slt, mul/div and the three memory-op families — and
/// writes near the top of RAM, so its block also carries a `ZERO_WINDOWS`
/// shard.
#[test]
#[ignore]
fn a2_a_multi_family_block_proves_and_verifies() {
    let setup = common::mem_setup();
    let block = common::streamed(&setup, &common::empty_io());

    let execution: Vec<u32> = setup
        .program
        .config
        .families
        .iter()
        .map(|(f, _)| *f)
        .filter(|f| family::CYCLE_OWNING[*f as usize])
        .collect();
    assert!(
        execution.len() >= 3,
        "a block over at least three breadth families, not {execution:?}"
    );
    for f in &execution {
        assert_eq!(block.shard_count(*f), 1, "family {f}");
    }
    assert_eq!(block.shard_count(INIT), 1);
    assert_eq!(block.shard_count(ZERO), 1, "mem writes above window 0");

    let records = block.reconciliation().records;
    // `+ 4`: INIT_TEARDOWN, ZERO_WINDOWS, PUBLIC_INPUT and PUBLIC_OUTPUT,
    // each one shard beside the execution families'.
    assert_eq!(records.len(), execution.len() + 4);
    for r in &records {
        assert_ne!(r.roots[0], Fp2::ZERO, "a read root is present");
        assert_ne!(r.roots[1], Fp2::ZERO, "a write root is present");
    }
    assert_eq!(verify_block(&setup.vk, &block, block.statement()), Ok(()));
}
