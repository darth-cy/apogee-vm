//! One execution proved as a **block**.
//!
//! `#[ignore]`d, and CI does not run it: the statement holds three `2^20`
//! shards, and the circuit is what makes it big. The one exception,
//! `a_layer_above_256_or_no_shard_in_flight_is_refused_before_any_work`,
//! proves nothing. Run it with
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
//! block is **six** shards: three `2^20`, one `2^16` and two `2^12`. Its
//! statement order is the execution's (`docs/spec/proof.md` §1.2): the first
//! add/sub shard, filled mid-run; the add/sub and jump shards the exit hands
//! over partial; then the window shards, `INIT_TEARDOWN`'s and the public
//! pair's, by family id. They are one batch, the runs of `K`.

mod common;

use constants::family;
use constants::K;
use field::{Fp, Fp2};
use prover::{
    advance, global_commit_phase, open_batch, prove_block, prove_shard_columns, shard_columns,
    statement_inputs, BatchReady, ProverSetup, ProvingContext, Resume,
};
use trace::{plan_shards, Phase, TraceArchive};
use verifier::verify_block;
use verifier_core::{
    derive_global_phase, global_commit_bounded, order_shards, runs_of, statement_shards,
    verify_shard_local, BlockProof, PublicInputs, ShardProof, VerifyError, VerifyingKey,
    TRIVIAL_TS_WINDOW,
};

const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
const JBS: u32 = family::JUMP_BRANCH_SLT;
const INIT: u32 = family::INIT_TEARDOWN;
const ZERO: u32 = family::ZERO_WINDOWS;

/// The honest block, its six shards one batch, and the execution it was
/// proved from.
///
/// The block comes from the proving path, `prove_block_streaming`. The
/// archive beside it is the execution, held so that the tests below can read
/// its cycle profile and build one shard's columns for the tamper twin —
/// `statement_inputs` and `shard_columns` are the per-shard component
/// `checker::TamperHarness` is built on, and they are path-neutral — and
/// prove the block again through the archived path, `prove_block`
/// (`docs/spec/streaming.md` §6).
fn proved() -> (ProverSetup, TraceArchive, BlockProof) {
    let setup = common::shards_setup();
    let archive = common::shards_archive(&setup.program);
    let block = common::streamed(&setup, &common::empty_io());
    (setup, archive, block)
}

/// Every batch's range, in order.
fn ranges(block: &BlockProof) -> Vec<[u32; 2]> {
    block.openings().iter().map(|o| [o.start, o.end]).collect()
}

/// Shard `p` of `block` through the per-shard path short of its opening,
/// steps 1 to 10a (`docs/spec/proof.md` §6), against `public` under `vk` at
/// `layer`: its opening is its batch's, which all six shards share.
fn local(
    vk: &VerifyingKey,
    block: &BlockProof,
    p: usize,
    public: &PublicInputs,
    layer: u32,
) -> Result<(), VerifyError> {
    let global = derive_global_phase(vk, public, layer)?;
    verify_shard_local(vk, &global, &block.shards[p], public).map(|_| ())
}

/// Every shard of the statement `ctx` committed, proved from `archive` by
/// the per-shard component the streaming prover's workers run, in statement
/// order, and opened at the end, in the runs of `K`, as the prover did before
/// its openings were eager.
fn opened_at_the_end(ctx: &ProvingContext, archive: &TraceArchive) -> BlockProof {
    let statement = &ctx.global.statement;
    let (proofs, held): (Vec<ShardProof>, Vec<_>) =
        statement_shards(&ctx.setup.vk.config, statement)
            .into_iter()
            .map(|(family, index)| {
                let columns = shard_columns(ctx.setup, archive, family, index, &statement.windows)
                    .expect("the shard's columns");
                let (proof, held, _) = prove_shard_columns(ctx, family, index, columns);
                (proof, held)
            })
            .unzip();
    let mut held = held.into_iter();
    let openings = runs_of(proofs.len() as u32, K)
        .into_iter()
        .map(|[start, end]| {
            let batch = held.by_ref().take((end - start) as usize).collect();
            open_batch(ctx, start, batch).0
        })
        .collect();
    BlockProof {
        config: ctx.setup.vk.config.clone(),
        statement: statement.clone(),
        shards: proofs,
        openings,
    }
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
    // Statement order is the execution's: the add/sub shard the run fills,
    // the partial add/sub and jump shards the exit hands over, by family,
    // then the window shards by family id (`docs/spec/proof.md` §1.2).
    assert_eq!(
        statement_shards(&setup.program.config, block.statement()),
        [
            (ADD, 0),
            (ADD, 1),
            (JBS, 0),
            (INIT, 0),
            (family::PUBLIC_INPUT, 0),
            (family::PUBLIC_OUTPUT, 0)
        ]
    );
    let records = block
        .reconciliation()
        .expect("every proof has its roots")
        .records;
    assert_eq!(records.len(), 6, "one record per statement shard");
    assert_eq!(
        records
            .iter()
            .map(|r| (r.family, r.shard_index))
            .collect::<Vec<_>>(),
        statement_shards(&setup.program.config, block.statement()),
        "records in statement order"
    );

    // The two-shard block verifies, its six shards opened as one batch, a
    // run of `K`.
    let claims = verify_block(&setup.vk, &block, block.statement(), 0)
        .unwrap_or_else(|e| panic!("the block verifies: {e}"));
    assert_eq!(ranges(&block), [[0, 6]], "the six shards are one batch");
    assert_eq!(claims.len(), 1, "one batch, one setup claim held");

    // A family in the VmConfig with zero occurrences proves zero shards, and
    // the count reads 0 through the stable API.
    assert_eq!(block.shard_count(ZERO), 0);
    assert!(
        records.iter().all(|r| r.family != ZERO),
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
    assert_eq!(
        verify_block(&setup.vk, &read, read.statement(), 0),
        Ok(claims),
        "the block read back holds the same setup claim"
    );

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
    let tape = checker::check_global_tape(&setup.vk, block.statement(), 0)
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
                "PROGRAM_IDENTITY",
                "SHARD_POSITION",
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
/// with the class the check that caught it names, by the block and by the
/// per-shard path short of the opening, which the batch shares.
#[test]
#[ignore]
fn a4_a6_every_block_twin_is_refused() {
    /// `Statement(e)`, as either entry point answers it.
    fn statement<T>(e: &'static str) -> Result<T, VerifyError> {
        Err(VerifyError::Statement(e))
    }
    let (setup, _, block) = proved();
    let honest = block.statement().clone();

    // (a) A `PublicInputs` with a one-bit-different public I/O digest. The
    // block carries the statement it bound, so the mismatch is caught before
    // anything is replayed.
    let mut flipped = honest.clone();
    flipped.output.push(1);
    assert_eq!(
        verify_block(&setup.vk, &block, &flipped, 0),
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
    // level down: the same proof under the same statement through the
    // per-shard path is `Statement`, which is where `tests/acceptance.rs` pins
    // it.
    let mut twin = block.clone();
    twin.statement = flipped.clone();
    assert_eq!(
        verify_block(&setup.vk, &twin, &flipped, 0),
        Err(VerifyError::MemoryArgument(
            "the statement's roots do not reconcile"
        ))
    );
    assert_eq!(
        local(&setup.vk, &twin, 0, &flipped, 0),
        statement("the proof was made for another statement"),
        "the per-shard path still names the seed"
    );

    // (b) Another `ProgramIdentity`. An in-memory edit: such a key would not
    // load (`docs/spec/proof.md` §7.2), and checks 1 to 5 refuse it
    // anyway because G5 absorbs the identity.
    let mut other = setup.vk.clone();
    other.identity.0[0] += Fp::ONE;
    assert_eq!(
        verify_block(&other, &block, &honest, 0),
        Err(VerifyError::MemoryArgument(
            "the statement's roots do not reconcile"
        )),
        "G5 absorbs the identity, so check 5's challenges move with it"
    );
    assert_eq!(
        local(&other, &block, 0, &honest, 0),
        statement("the proof was made for another statement"),
        "and the per-shard path names the seed"
    );
    // A key for another program refuses at the descriptor.
    let mut narrowed = setup.vk.clone();
    narrowed.config.bytecode_size_words += 1;
    assert_eq!(
        verify_block(&narrowed, &block, &honest, 0),
        statement("the block's VmConfig is not the key's")
    );

    // (c) A descriptor with one family's shard count altered, the order and
    // the memory commitments padded so the occurrence rule still holds: the
    // count is absorbed at G3, so the digest moves, and the shard set the
    // counts describe is no longer the proofs'. The pad is
    // `JUMP_BRANCH_SLT`'s own entry and commitment, after its own position.
    let mut counted = block.clone();
    counted.statement.shard_counts[1] = 2;
    let at = block
        .shards
        .iter()
        .position(|s| s.family == JBS)
        .expect("the statement proves one JUMP_BRANCH_SLT shard");
    counted.statement.order.insert(at + 1, JBS);
    let commitment = counted.statement.memory_commitments[at].clone();
    counted
        .statement
        .memory_commitments
        .insert(at + 1, commitment);
    let claimed = counted.statement.clone();
    assert_eq!(
        verify_block(&setup.vk, &counted, &claimed, 0),
        statement("the block has not one proof per statement position")
    );
    // The same count change without the padding breaks the occurrence rule,
    // refused at step 3.
    let mut bare = block.clone();
    bare.statement.shard_counts[1] = 2;
    let bare_statement = bare.statement.clone();
    assert_eq!(
        verify_block(&setup.vk, &bare, &bare_statement, 0),
        statement("the order has not one entry per shard the counts give")
    );

    // Exchange two shards' claimed windows. The block's window rule catches it
    // before any shard is verified.
    let mut swapped = block.clone();
    let (a, b) = (swapped.shards[1].ts_window, swapped.shards[2].ts_window);
    swapped.shards[1].ts_window = b;
    swapped.shards[2].ts_window = a;
    assert_eq!(
        verify_block(&setup.vk, &swapped, &honest, 0),
        statement("a family's shard time windows are not ordered and disjoint")
    );
    // The window is absorbed at S2, so the swap is refused a second,
    // independent way: each shard's own transcript is a different one.
    assert!(
        matches!(
            local(&setup.vk, &swapped, 1, &honest, 0),
            Err(VerifyError::Constraint { .. }) | Err(VerifyError::Lookup { .. })
        ),
        "a shard proved under one window does not verify under another"
    );
}

/// **A block verifies at the layer it was proved at and no other**
/// (`docs/spec/proof.md` §2): G1 absorbs the layer, so every challenge moves
/// with it. The honest block, proved at 0, is refused at 1, 2, 255 and 256
/// with the class `docs/spec/proof.md` §6 gives a change to what G1–G7
/// absorb: `MemoryArgument` from `verify_block`, whose check 5 runs on the
/// moved challenges before any shard, and `Statement` from the per-shard
/// path, at step 5, the seed. At 257 and above both refuse at step
/// 1, before anything is replayed. The same execution proved at 1 verifies
/// at 1 and is refused at 0; its statement is layer 0's, which lists no
/// roots, and its proofs' roots, which the challenges reach, and its digest
/// move.
#[test]
#[ignore]
fn a_block_verifies_at_the_layer_it_was_proved_at_and_no_other() {
    let (setup, _, block) = proved();
    let statement = block.statement();
    let moved = Err(VerifyError::MemoryArgument(
        "the statement's roots do not reconcile",
    ));
    let seed = Err(VerifyError::Statement(
        "the proof was made for another statement",
    ));
    assert_eq!(
        verify_block(&setup.vk, &block, statement, 0).map(|_| ()),
        Ok(())
    );
    for layer in [1, 2, 255, constants::MAX_LAYER] {
        assert_eq!(
            verify_block(&setup.vk, &block, statement, layer),
            moved,
            "layer {layer}"
        );
        for p in 0..block.shards.len() {
            assert_eq!(
                local(&setup.vk, &block, p, statement, layer),
                seed,
                "layer {layer}, shard {p}"
            );
        }
    }
    let above = VerifyError::Statement("the layer is above 256");
    for layer in [constants::MAX_LAYER + 1, u32::MAX] {
        assert_eq!(
            verify_block(&setup.vk, &block, statement, layer),
            Err(above),
            "layer {layer}"
        );
        assert_eq!(
            local(&setup.vk, &block, 0, statement, layer),
            Err(above),
            "layer {layer}"
        );
    }

    let at_one = common::streamed_at(&setup, &common::empty_io(), 1);
    assert_eq!(
        verify_block(&setup.vk, &at_one, at_one.statement(), 1).map(|_| ()),
        Ok(())
    );
    assert_eq!(
        verify_block(&setup.vk, &at_one, at_one.statement(), 0),
        moved
    );
    assert_eq!(local(&setup.vk, &at_one, 0, at_one.statement(), 0), seed);
    assert_eq!(
        at_one.statement(),
        statement,
        "the statement does not move with the layer"
    );
    assert_ne!(
        at_one.shards[0].outputs[..2],
        block.shards[0].outputs[..2],
        "the proofs' roots do"
    );
    assert_ne!(
        at_one.shards[0].global_digest,
        block.shards[0].global_digest
    );
}

/// **Every proving entry point refuses a layer above 256, and the streaming
/// one no shard in flight, before any work** (`docs/spec/proof.md` §2,
/// `docs/spec/streaming.md` §1): no verifier accepts a proof made at such a
/// layer, so each answers `ProverError::Layer` or `ProverError::Batch`
/// before it runs the guest or reads the archive,
/// which keeps no phase it did not have, and hands no batch over. It proves
/// nothing, so it is the one test here CI runs, over the tiny guest's key and
/// archive, `addsub`'s.
#[test]
fn a_layer_above_256_or_no_shard_in_flight_is_refused_before_any_work() {
    let setup = common::setup();
    let mut archive = common::archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    let io = common::empty_io();
    let mut refusals: Vec<(prover::ProverError, u32, usize)> = Vec::new();
    for layer in [constants::MAX_LAYER + 1, 1 << 20, u32::MAX] {
        refusals.push((
            prover::ProverError::Layer { layer },
            layer,
            common::IN_FLIGHT,
        ));
    }
    refusals.push((
        prover::ProverError::Batch("max_in_flight is at least 1, not 0".into()),
        0,
        0,
    ));
    for (refused, layer, in_flight) in refusals {
        let mut batches = prover::Collect::default();
        assert_eq!(
            prover::prove_block_streaming(&setup, &io, in_flight, &mut batches, layer).unwrap_err(),
            refused
        );
        assert!(
            batches.batches().is_empty(),
            "{refused:?}: no batch was handed over"
        );
        if in_flight == 0 {
            continue;
        }
        assert_eq!(
            prove_block(&setup, &mut archive, &plan, Resume::Refuse, layer).unwrap_err(),
            refused
        );
        for until in [Phase::PostCommit, Phase::Final] {
            assert_eq!(
                advance(&setup, &mut archive, until, Resume::Refuse, layer),
                Err(refused.clone())
            );
        }
        assert!(
            archive.content(Phase::PostCommit).is_none(),
            "{refused:?}: no global phase was committed"
        );
    }
}

/// Omit one shard, **as an honest prover would prove the truncated
/// statement** — its counts, its memory commitments and its roots adjusted,
/// its global commit phase rerun, its remaining shards proved against it and
/// opened, one batch. Verification then fails on the global read/write root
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
    let shards = order_shards(&setup.program.config, &inputs.order);
    let omitted = shards
        .iter()
        .position(|s| *s == (ADD, 1))
        .expect("the second add/sub shard");
    inputs.shard_counts[0] = 1;
    inputs.order.remove(omitted);
    inputs.memory_commitments.remove(omitted);

    let global = global_commit_phase(&setup.vk, &inputs, 0);
    let ctx = ProvingContext {
        setup: &setup,
        global,
    };
    let truncated = opened_at_the_end(&ctx, &archive);
    let statement = truncated.statement.clone();
    assert_eq!(truncated.shards.len(), 5, "one shard fewer");
    assert_eq!(truncated.shard_count(ADD), 1, "the counts match the proofs");
    assert_eq!(
        verify_block(&setup.vk, &truncated, &statement, 0),
        Err(VerifyError::MemoryArgument(
            "the statement's roots do not reconcile"
        )),
        "the omitted shard's memory events are missing from one side"
    );
}

/// Re-prove one shard with ONE corrupted trace cell and reassemble the
/// block. The cell is in the **second** add/sub shard, so what
/// the block catches is a defect in a shard the first one says nothing about.
/// The honest twin passes. The twin keeps its batch's honest opening: the
/// tampered shard's own checks, which run before its batch opens (B6),
/// refuse it.
#[test]
#[ignore]
fn a7_a_corrupted_cell_in_the_second_shard_refuses_the_block() {
    let (setup, archive, honest) = proved();
    let claims = verify_block(&setup.vk, &honest, honest.statement(), 0)
        .unwrap_or_else(|e| panic!("the honest block verifies: {e}"));

    // A witness column is not part of the statement, so tampering one leaves
    // the statement and the global state exactly where they were. The rerun's
    // digest being the honest proofs' is the assertion that says so, and it is
    // what lets the twin reuse five honest shards.
    let inputs = statement_inputs(&setup, &archive).expect("the statement");
    let mut global = global_commit_phase(&setup.vk, &inputs, 0);
    assert_eq!(
        global.digest,
        honest.shard_proofs()[0].global_digest,
        "a witness cell does not reach the global phase"
    );
    // The honest statement, the same one: it lists no roots.
    assert_eq!(&global.statement, honest.statement());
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

    let (tampered, _, _) = prove_shard_columns(&ctx, ADD, 1, columns);
    let mut twin = honest.clone();
    let position = statement_shards(&setup.program.config, twin.statement())
        .iter()
        .position(|s| *s == (ADD, 1))
        .expect("the shard");
    // The shard's proof as the honest prover of the tampered columns makes it.
    twin.shards[position] = tampered;
    let statement = twin.statement().clone();
    assert!(
        matches!(
            verify_block(&setup.vk, &twin, &statement, 0),
            Err(VerifyError::Constraint { .. })
        ),
        "one cell of one shard refuses the block"
    );
    // The honest twin, unchanged, still passes, with the same setup claims.
    assert_eq!(
        verify_block(&setup.vk, &honest, honest.statement(), 0),
        Ok(claims)
    );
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
/// still pass. The archived path is rayon's alone: the global commit phase,
/// every shard's GKR pass and every batch's opening run on the pool a caller
/// installs. So the block is proved through it inside a one-thread pool, and
/// must be the streamed block — proved on the global pool, at the same `K` —
/// byte for byte. `tests/streaming.rs` makes the companion
/// claim over `max_in_flight`, the other half of the schedule.
#[test]
#[ignore]
fn the_block_does_not_depend_on_the_thread_count() {
    let (setup, mut archive, reference) = proved();
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .expect("a one-thread pool");
    let serial = pool
        .install(|| prove_block(&setup, &mut archive, &plan, Resume::Refuse, 0))
        .expect("the block proves on one thread");
    assert_eq!(
        serial.shard_proofs()[0].global_digest,
        reference.shard_proofs()[0].global_digest,
        "the global commit phase on one thread is the streamed block's"
    );
    for (at, (one, streamed)) in serial
        .shard_proofs()
        .iter()
        .zip(reference.shard_proofs())
        .enumerate()
    {
        assert!(
            one.to_bytes() == streamed.to_bytes(),
            "shard {at}: proved on one thread from the archive, it is not the streamed \
             block's -- the thread count reached a proof, or the archive's columns and the \
             stream's disagree"
        );
    }
    assert!(
        serial.to_bytes() == reference.to_bytes(),
        "opened on one thread from the archive, the batches are not the streamed block's"
    );
}

/// **An archive resumed finishes to the streamed block**
/// (`docs/spec/streaming.md` §6): exported after its post-GKR phase, or
/// after its post-opening one, and imported, it finishes to the same block,
/// byte for byte; resumed at another layer it is refused.
#[test]
#[ignore]
fn a_resumed_archive_finishes_to_the_streamed_block() {
    let (setup, _, block) = proved();
    let plan = plan_shards(
        common::shards_archive(&setup.program).cycle_profile(),
        &setup.program.config,
    );
    for until in [Phase::PostGkr, Phase::PostOpening] {
        let mut first = common::shards_archive(&setup.program);
        advance(&setup, &mut first, until, Resume::Refuse, 0).expect("the phases prove");
        let mut bytes = Vec::new();
        first.export(&mut bytes).expect("exporting into memory");
        let import = || TraceArchive::import(&bytes[..]).expect("the archive imports");
        let resumed = prove_block(&setup, &mut import(), &plan, Resume::Refuse, 0)
            .expect("the block resumes");
        assert!(
            resumed.to_bytes() == block.to_bytes(),
            "resumed after {until:?}, the block is not the streamed one"
        );
        assert_eq!(
            prove_block(&setup, &mut import(), &plan, Resume::Refuse, 1).map(|_| ()),
            Err(prover::ProverError::Archive(
                "PostCommit: begun at layer 0, resumed at layer 1".into()
            )),
            "resumed after {until:?} at another layer"
        );
    }
}

/// **Eager openings are the openings at the end** (`docs/spec/streaming.md`
/// §2, §6). The streaming path opens each batch as soon as its last shard is
/// proved, and the archived path as soon as its shards' GKR passes are done;
/// the block assembled by hand from the per-shard component — every shard
/// proved first, in statement order, and every batch opened after, in batch
/// order — is both of theirs, byte for byte: the six shards one batch, short
/// of `K` and opened as it stands, unpadded.
#[test]
#[ignore]
fn eager_openings_are_the_openings_at_the_end() {
    let setup = common::shards_setup();
    let archive = common::shards_archive(&setup.program);
    let inputs = statement_inputs(&setup, &archive).expect("the statement");
    let ctx = ProvingContext {
        setup: &setup,
        global: global_commit_phase(&setup.vk, &inputs, 0),
    };
    let at_the_end = opened_at_the_end(&ctx, &archive);
    assert_eq!(ranges(&at_the_end), [[0, 6]]);
    assert_eq!(
        verify_block(&setup.vk, &at_the_end, at_the_end.statement(), 0).map(|_| ()),
        Ok(())
    );
    let streamed = common::streamed(&setup, &common::empty_io());
    assert!(
        streamed.to_bytes() == at_the_end.to_bytes(),
        "the streamed block's eager openings are not the openings at the end"
    );
    let mut archive = common::shards_archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    let archived = prove_block(&setup, &mut archive, &plan, Resume::Refuse, 0)
        .expect("the archived block proves");
    assert!(
        archived.to_bytes() == at_the_end.to_bytes(),
        "the archived block's eager openings are not the openings at the end"
    );
}

/// **Each handed-over batch carries its boundary state** (`docs/spec/proof.md`
/// §10.1, `docs/spec/streaming.md` §2): `guests/shards`' one batch, handed
/// over as it opens with its first position's global sponge, cursor and
/// seal, which pass 1 recorded in its one pass over the statement, the
/// recomputation over the block's statement; the hook's batch is the block's
/// own.
#[test]
#[ignore]
fn each_handed_over_batch_carries_its_boundary_state() {
    let setup = common::shards_setup();
    let io = common::empty_io();
    let mut batches = prover::Collect::default();
    let summary = prover::prove_block_streaming(&setup, &io, common::IN_FLIGHT, &mut batches, 0)
        .expect("the block proves");
    let handed: Vec<BatchReady> = batches.batches().to_vec();
    let block = batches.into_block(&summary);
    let (_, boundaries) = global_commit_bounded(&setup.vk, block.statement(), 0, K);
    assert_eq!(handed.len(), 1, "one run of K");
    assert_eq!(
        summary.closing.last_zero_window,
        boundaries.end.cursor.last_zero
    );
    assert_eq!(summary.key, setup.vk.identity);
    for (j, ready) in handed.iter().enumerate() {
        assert_eq!(ready.batch, j, "handed over in batch order");
        assert_eq!(ready.batches, 1);
        assert_eq!(ready.opening, block.openings[j], "batch {j}");
        assert_eq!(
            ready.start, boundaries.starts[j],
            "batch {j}'s boundary state"
        );
        assert_eq!(ready.start.position, K * j as u32);
        assert_eq!(ready.key, setup.vk.identity, "the key by its handle");
        let [a, b] = [ready.opening.start as usize, ready.opening.end as usize];
        assert_eq!(
            ready.positions.iter().map(|p| p.family).collect::<Vec<_>>(),
            block.statement().order[a..b],
            "batch {j}'s positions are the statement's"
        );
        assert_eq!(
            ready
                .positions
                .iter()
                .map(|p| p.memory.clone())
                .collect::<Vec<_>>(),
            block.statement().memory_commitments[a..b],
        );
    }
    assert_eq!(
        verify_block(&setup.vk, &block, block.statement(), 0).map(|_| ()),
        Ok(())
    );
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

    let records = block
        .reconciliation()
        .expect("every proof has its roots")
        .records;
    // `+ 4`: INIT_TEARDOWN, ZERO_WINDOWS, PUBLIC_INPUT and PUBLIC_OUTPUT,
    // each one shard beside the execution families'.
    assert_eq!(records.len(), execution.len() + 4);
    for r in &records {
        assert_ne!(r.roots[0], Fp2::ZERO, "a read root is present");
        assert_ne!(r.roots[1], Fp2::ZERO, "a write root is present");
    }
    assert_eq!(
        verify_block(&setup.vk, &block, block.statement(), 0).map(|_| ()),
        Ok(())
    );
}

/// **An execution order that interleaves the families proves and verifies**
/// (`docs/spec/proof.md` §1.2): `guests/fib` run 50,000 steps fills a
/// word-access shard, then an add/sub one, then the rest at exit, so the
/// statement lists a family's shards apart, other families' between them,
/// and the block verifies.
#[test]
#[ignore = "proves guests/fib's block at 50,000 steps, its execution families at 2^20: the dev server"]
fn an_interleaved_execution_order_proves_and_verifies() {
    let setup = common::fib_setup();
    let block = common::streamed(&setup, &common::fib_io(50_000));
    let order = &block.statement().order;
    let apart = (0..order.len()).any(|p| {
        order[p + 1..]
            .iter()
            .position(|&f| f == order[p])
            .is_some_and(|q| q > 0)
    });
    assert!(apart, "a family's shards apart: {order:?}");
    assert_eq!(
        verify_block(&setup.vk, &block, block.statement(), 0).map(|_| ()),
        Ok(())
    );
}
