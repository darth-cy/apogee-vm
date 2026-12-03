//! One execution proved as a **block**.
//!
//! `#[ignore]`d, and CI does not run it: the statement holds three `2^20`
//! shards, and the circuit is what makes it big. The one exception,
//! `a_layer_above_256_is_refused_before_any_work`, proves nothing. Run it with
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
//! block is **six** shards: three `2^20`, one `2^16` and two `2^12`. The
//! default cut opens them as one batch; the tests that verify a shard alone
//! prove the statement at one shard a batch ([`common::ALONE`]).

mod common;

use constants::family;
use field::{Fp, Fp2};
use prover::{
    advance, global_commit_phase, open_batch, prove_block, prove_shard_columns, public_inputs,
    shard_columns, statement_inputs, BatchCut, Pass1, Pass2, PlannedBatch, ProverSetup,
    ProvingContext, Resume,
};
use trace::{plan_shards, Phase, TraceArchive};
use verifier::{verify_block, verify_shard};
use verifier_core::{
    statement_shards, BlockProof, Opening, OpeningBatch, ShardProof, VerifyError, MAX_BATCH_SHARDS,
    TRIVIAL_TS_WINDOW,
};

const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
const JBS: u32 = family::JUMP_BRANCH_SLT;
const INIT: u32 = family::INIT_TEARDOWN;
const ZERO: u32 = family::ZERO_WINDOWS;

/// The honest block under the default cut, and the execution it was proved
/// from.
///
/// The block comes from the proving path, `prove_block_streaming`. The
/// archive beside it is the execution, held so that the tests below can read
/// its cycle profile and build one shard's columns for the tamper twin —
/// `statement_inputs` and `shard_columns` are the per-shard component
/// `checker::TamperHarness` is built on, and they are path-neutral — and
/// prove the block again through the archived path, `prove_block`
/// (`docs/spec/streaming.md` §6).
fn proved() -> (ProverSetup, TraceArchive, BlockProof) {
    proved_at(BatchCut::DEFAULT)
}

/// [`proved`], its shards opened in `cut`'s batches.
fn proved_at(cut: BatchCut) -> (ProverSetup, TraceArchive, BlockProof) {
    let setup = common::shards_setup();
    let archive = common::shards_archive(&setup.program);
    let block = common::streamed_cut(&setup, &common::empty_io(), cut);
    (setup, archive, block)
}

/// Every batch's range, in order.
fn ranges(block: &BlockProof) -> Vec<[u32; 2]> {
    block.openings().iter().map(|o| [o.start, o.end]).collect()
}

/// The ranges `cut` cuts a statement of shard counts `counts` into.
fn planned(setup: &ProverSetup, counts: &[u32], cut: &BatchCut) -> Vec<[u32; 2]> {
    PlannedBatch::ranges(
        &setup
            .statement_batches(counts, cut)
            .expect("the cut cuts the statement"),
    )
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
    (proof, open_batch(ctx, at as u32, None, vec![held]).0)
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

    // The two-shard block verifies, its six shards opened as one batch: the
    // default cut takes up to `MAX_BATCH_SHARDS` shards a batch, and six
    // shards of these shapes are far inside its budget. That every shard also verifies alone,
    // through `verify_shard`, is `the_cut_moves_the_openings_and_nothing_else`'s.
    let claims = verify_block(&setup.vk, &block, block.statement(), 0)
        .unwrap_or_else(|e| panic!("the block verifies: {e}"));
    assert_eq!(ranges(&block), [[0, 6]], "the six shards are one batch");
    assert_eq!(claims.len(), 1, "one batch, one setup claim held");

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
/// with the class the check that caught it names. Proved at one shard a
/// batch, so that a shard's own opening goes with it through `verify_shard`.
#[test]
#[ignore]
fn a4_a6_every_block_twin_is_refused() {
    /// `Statement(e)`, as either entry point answers it.
    fn statement<T>(e: &'static str) -> Result<T, VerifyError> {
        Err(VerifyError::Statement(e))
    }
    let (setup, _, block) = proved_at(common::ALONE);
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
    // level down: the same proof under the same statement through
    // `verify_shard` is `Statement`, which is where `tests/acceptance.rs` pins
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
        verify_shard(&setup.vk, &twin.shards[0], opening(&twin, 0), &flipped, 0),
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
        verify_shard(&other, &block.shards[0], opening(&block, 0), &honest, 0),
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
        verify_block(&setup.vk, &counted, &claimed, 0),
        statement("the block has not one proof and root pair per shard")
    );
    // The same count change without the padding is refused earlier still.
    let mut bare = block.clone();
    bare.statement.shard_counts[1] = 2;
    let bare_statement = bare.statement.clone();
    assert_eq!(
        verify_block(&setup.vk, &bare, &bare_statement, 0),
        statement("the statement has not one root pair per shard")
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
            verify_shard(
                &setup.vk,
                &swapped.shards[1],
                opening(&block, 1),
                &honest,
                0
            ),
            Err(VerifyError::Constraint { .. }) | Err(VerifyError::Lookup { .. })
        ),
        "a shard proved under one window does not verify under another"
    );
}

/// **A block verifies at the layer it was proved at and no other**
/// (`docs/spec/proof.md` §2): G1 absorbs the layer, so every challenge moves
/// with it. The honest block, proved at 0 one shard a batch, is refused at 1,
/// 2, 255 and 256 with the class `docs/spec/proof.md` §6 gives a change to
/// what G1–G7 absorb: `MemoryArgument` from `verify_block`, whose check 5
/// runs on the moved challenges before any shard, and `Statement` from
/// `verify_shard`, at step 5, the seed. At 257 and above both refuse at step
/// 1, before anything is replayed. The same execution proved at 1 verifies
/// at 1 and is refused at 0; its statement differs from layer 0's in its
/// roots alone, which the challenges reach, and its digest moves.
#[test]
#[ignore]
fn a_block_verifies_at_the_layer_it_was_proved_at_and_no_other() {
    let (setup, _, block) = proved_at(common::ALONE);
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
                verify_shard(
                    &setup.vk,
                    &block.shards[p],
                    opening(&block, p),
                    statement,
                    layer
                ),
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
            verify_shard(
                &setup.vk,
                &block.shards[0],
                opening(&block, 0),
                statement,
                layer
            ),
            Err(above),
            "layer {layer}"
        );
    }

    let at_one = common::streamed_cut_at(&setup, &common::empty_io(), common::ALONE, 1);
    assert_eq!(
        verify_block(&setup.vk, &at_one, at_one.statement(), 1).map(|_| ()),
        Ok(())
    );
    assert_eq!(
        verify_block(&setup.vk, &at_one, at_one.statement(), 0),
        moved
    );
    assert_eq!(
        verify_shard(
            &setup.vk,
            &at_one.shards[0],
            opening(&at_one, 0),
            at_one.statement(),
            0
        ),
        seed
    );
    let mut same = at_one.statement().clone();
    same.memory_roots = statement.memory_roots.clone();
    assert_eq!(&same, statement, "the roots alone move with the layer");
    assert_ne!(at_one.statement().memory_roots, statement.memory_roots);
    assert_ne!(
        at_one.shards[0].global_digest,
        block.shards[0].global_digest
    );
}

/// **Every proving entry point refuses a layer above 256 before any work**
/// (`docs/spec/proof.md` §2, `docs/spec/streaming.md` §1): no verifier
/// accepts a proof made at one, so each answers `ProverError::Layer` before
/// it runs the guest or reads the archive, which keeps no phase it did not
/// have, and hands no batch over. It proves nothing, so it is the one test
/// here CI runs, over the tiny guest's key and archive, `addsub`'s.
#[test]
fn a_layer_above_256_is_refused_before_any_work() {
    let setup = common::setup();
    let mut archive = common::archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    let io = common::empty_io();
    for layer in [constants::MAX_LAYER + 1, 1 << 20, u32::MAX] {
        let refused = || prover::ProverError::Layer { layer };
        assert_eq!(
            prover::prove_block_streaming(&setup, &io, common::IN_FLIGHT, layer).unwrap_err(),
            refused()
        );
        assert_eq!(
            prover::prove_block_streaming_batched(
                &setup,
                &io,
                common::IN_FLIGHT,
                BatchCut::DEFAULT,
                layer
            )
            .unwrap_err(),
            refused()
        );
        let mut handed = 0;
        assert_eq!(
            prover::prove_block_streaming_events(
                &setup,
                &io,
                common::IN_FLIGHT,
                |_: &[u32]| BatchCut::WHOLE,
                |_| handed += 1,
                layer
            )
            .unwrap_err(),
            refused()
        );
        assert_eq!(handed, 0, "layer {layer}: no batch was handed over");
        let mut planned = false;
        assert_eq!(
            prover::prove_block_streaming_planned(
                &setup,
                &io,
                common::IN_FLIGHT,
                |_: &Pass1| {
                    planned = true;
                    Ok(Pass2 {
                        cut: BatchCut::WHOLE,
                        max_in_flight: 1,
                        held: None,
                    })
                },
                |_| handed += 1,
                layer
            )
            .unwrap_err(),
            refused()
        );
        assert!(
            !planned && handed == 0,
            "layer {layer}: nothing was planned"
        );
        assert_eq!(
            prove_block(
                &setup,
                &mut archive,
                &plan,
                BatchCut::DEFAULT,
                Resume::Refuse,
                layer
            )
            .unwrap_err(),
            refused()
        );
        for until in [Phase::PostCommit, Phase::Final] {
            assert_eq!(
                advance(
                    &setup,
                    &mut archive,
                    until,
                    BatchCut::DEFAULT,
                    Resume::Refuse,
                    layer
                ),
                Err(refused())
            );
        }
        assert!(
            archive.content(Phase::PostCommit).is_none(),
            "layer {layer}: no global phase was committed"
        );
    }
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

    let global = global_commit_phase(&setup.vk, &inputs, 0);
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
/// The honest twin passes. Proved at one shard a batch, so that the twin
/// reopens the tampered shard's batch alone.
#[test]
#[ignore]
fn a7_a_corrupted_cell_in_the_second_shard_refuses_the_block() {
    let (setup, archive, honest) = proved_at(common::ALONE);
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
    twin.openings[batch] = open_batch(&ctx, position as u32, None, vec![held]).0;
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
/// must be the streamed block — proved on the global pool, under the same
/// default cut — byte for byte. `tests/streaming.rs` makes the companion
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
        .install(|| {
            prove_block(
                &setup,
                &mut archive,
                &plan,
                BatchCut::DEFAULT,
                Resume::Refuse,
                0,
            )
        })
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

/// **The cut moves the openings and nothing else** (`docs/spec/proof.md`
/// §5.1, `docs/spec/streaming.md` §2, §6). The one execution proved at one
/// shard a batch, two, and the default cut, which opens its six shards as one
/// batch: the same statement and shard proofs, byte for byte, other openings,
/// and every block verifies — the smaller the more shards a batch. At two a
/// batch, `INIT_TEARDOWN`'s shard, the statement's one leading window shard,
/// is batch 0 alone, and the five after it are cut two by two. At each cut
/// the archived path's block is the streamed one's, byte for byte. And at one
/// shard a batch every shard verifies alone through `verify_shard`, whose
/// steps `verify_block` composes, with its batch's opening.
#[test]
#[ignore]
fn the_cut_moves_the_openings_and_nothing_else() {
    let setup = common::shards_setup();
    let io = common::empty_io();
    let blocks: Vec<BlockProof> = [1, 2, MAX_BATCH_SHARDS]
        .into_iter()
        .map(|per| {
            let cut = BatchCut {
                per,
                ..BatchCut::DEFAULT
            };
            let block = common::streamed_cut(&setup, &io, cut.clone());
            assert_eq!(
                ranges(&block),
                planned(&setup, block.shard_counts(), &cut),
                "per {per}"
            );
            assert_eq!(
                verify_block(&setup.vk, &block, block.statement(), 0).map(|c| c.len()),
                Ok(block.openings().len()),
                "per {per}: one setup claim a batch"
            );
            let mut archive = common::shards_archive(&setup.program);
            let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
            let archived = prove_block(&setup, &mut archive, &plan, cut.clone(), Resume::Refuse, 0)
                .expect("the archived block proves");
            assert!(
                archived.to_bytes() == block.to_bytes(),
                "per {per}: the archived block is not the streamed one"
            );
            // Resumed, at a cut of several batches: an archive exported after
            // its post-GKR phase, or after its post-opening one, and imported,
            // finishes to the same block; resumed at another layer it is
            // refused, and after its post-opening phase under another cut
            // (`docs/spec/streaming.md` §6).
            if per == 2 {
                for until in [Phase::PostGkr, Phase::PostOpening] {
                    let mut first = common::shards_archive(&setup.program);
                    advance(&setup, &mut first, until, cut.clone(), Resume::Refuse, 0)
                        .expect("the phases prove");
                    let mut bytes = Vec::new();
                    first.export(&mut bytes).expect("exporting into memory");
                    let import = || TraceArchive::import(&bytes[..]).expect("the archive imports");
                    let mut back = import();
                    let resumed =
                        prove_block(&setup, &mut back, &plan, cut.clone(), Resume::Refuse, 0)
                            .expect("the block resumes");
                    assert!(
                        resumed.to_bytes() == block.to_bytes(),
                        "per {per}: resumed after {until:?}, the block is not the streamed one"
                    );
                    assert_eq!(
                        prove_block(&setup, &mut import(), &plan, cut.clone(), Resume::Refuse, 1)
                            .map(|_| ()),
                        Err(prover::ProverError::Archive(
                            "PostCommit: begun at layer 0, resumed at layer 1".into()
                        )),
                        "per {per}: resumed after {until:?} at another layer"
                    );
                    if until == Phase::PostOpening {
                        let other = BatchCut {
                            per: 1,
                            ..BatchCut::DEFAULT
                        };
                        assert_eq!(
                            prove_block(&setup, &mut import(), &plan, other, Resume::Refuse, 0)
                                .map(|_| ()),
                            Err(prover::ProverError::Archive(
                                "PostOpening: its batches are not the ones the cut plans for \
                                 the statement"
                                    .into()
                            )),
                            "per {per}: resumed after {until:?} under another cut"
                        );
                    }
                }
            }
            block
        })
        .collect();
    let [one, two, all] = &blocks[..] else {
        unreachable!("three cuts")
    };
    assert_eq!(ranges(one), (0..6).map(|p| [p, p + 1]).collect::<Vec<_>>());
    assert_eq!(ranges(two), [[0, 1], [1, 3], [3, 5], [5, 6]]);
    assert_eq!(ranges(all), [[0, 6]]);
    for other in [two, all] {
        assert_eq!(other.statement(), one.statement(), "the statement");
        assert!(
            other
                .shard_proofs()
                .iter()
                .map(ShardProof::to_bytes)
                .eq(one.shard_proofs().iter().map(ShardProof::to_bytes)),
            "the shard proofs, byte for byte"
        );
        assert!(other.openings() != one.openings(), "the openings");
    }
    let size = |b: &BlockProof| b.to_bytes().len();
    assert!(
        size(all) < size(two) && size(two) < size(one),
        "a block of fewer batches is smaller: {} {} {}",
        size(one),
        size(two),
        size(all)
    );
    // Each shard alone answers with its batch's setup claim, the one the
    // block's B7 held for the batch `[p, p + 1)`.
    let claims = verify_block(&setup.vk, one, one.statement(), 0)
        .unwrap_or_else(|e| panic!("the block of one shard a batch verifies: {e}"));
    for (p, shard) in one.shard_proofs().iter().enumerate() {
        assert_eq!(
            verify_shard(&setup.vk, shard, opening(one, p), one.statement(), 0),
            Ok(claims[p]),
            "shard {p} alone"
        );
    }
}

/// **A retry chooses what another cut's openings come to**
/// (`docs/spec/streaming.md` §6). `guests/shards`' archive opened at two
/// shards a batch and exported after its post-opening phase, or after its
/// final one, is resumed under one shard a batch: refused by default; under
/// `Archived` finished under its own cut, the block of two a batch; under
/// `Rebuild` opened again from its post-GKR phase, the block of one a batch,
/// byte for byte the streamed ones, its post-opening phase then the new
/// cut's, so it resumes again with nothing to choose. Exported after its
/// post-GKR phase it holds no openings: under `Archived` it opens under the
/// cut it is resumed with.
///
/// **`Archived` finishes under the archive's own cut, whatever the cut
/// asked**: opened as one batch under a menu of the statement's own shape
/// and resumed under that menu at a budget too small for its first shard, a
/// cut the statement does not plan under (`ProverError::Menu` at position
/// 0), the archive is finished under `Archived` to the block streamed under
/// the menu, byte for byte, which verifies; `Refuse` and `Rebuild`, which
/// plan under the cut asked, are refused by it.
#[test]
#[ignore = "proves the shards statement three times and its archive ten times: the dev server"]
fn a_retry_refuses_keeps_or_rebuilds_another_cuts_openings() {
    let setup = common::shards_setup();
    let io = common::empty_io();
    let cut = |per| BatchCut {
        per,
        ..BatchCut::DEFAULT
    };
    let (two, one) = (cut(2), cut(1));
    let at_two = common::streamed_cut(&setup, &io, two.clone());
    let at_one = common::streamed_cut(&setup, &io, one.clone());
    let plan = plan_shards(
        common::shards_archive(&setup.program).cycle_profile(),
        &setup.program.config,
    );
    // The archive advanced to `until` at two a batch, exported.
    let exported = |until: Phase| -> Vec<u8> {
        let mut first = common::shards_archive(&setup.program);
        advance(&setup, &mut first, until, two.clone(), Resume::Refuse, 0)
            .expect("the phases prove");
        let mut bytes = Vec::new();
        first.export(&mut bytes).expect("exporting into memory");
        bytes
    };
    let resumed = |archive: &mut TraceArchive, resume: Resume| {
        prove_block(&setup, archive, &plan, one.clone(), resume, 0)
    };
    for until in [Phase::PostOpening, Phase::Final] {
        let bytes = exported(until);
        let import = || TraceArchive::import(&bytes[..]).expect("the archive imports");
        assert_eq!(
            resumed(&mut import(), Resume::Refuse).map(|_| ()),
            Err(prover::ProverError::Archive(
                "PostOpening: its batches are not the ones the cut plans for the statement".into()
            )),
            "after {until:?}: refused by default"
        );
        let kept = resumed(&mut import(), Resume::Archived).expect("kept under its own cut");
        assert!(
            kept.to_bytes() == at_two.to_bytes(),
            "after {until:?}: kept, the block is its own cut's"
        );
        let mut rebuilt = import();
        let block = resumed(&mut rebuilt, Resume::Rebuild).expect("rebuilt under the cut");
        assert!(
            block.to_bytes() == at_one.to_bytes(),
            "after {until:?}: rebuilt, the block is the cut's"
        );
        let again = resumed(&mut rebuilt, Resume::Refuse).expect("its openings are the cut's");
        assert!(
            again.to_bytes() == at_one.to_bytes(),
            "after {until:?}: rebuilt and resumed again"
        );
    }
    let bytes = exported(Phase::PostGkr);
    let mut held = TraceArchive::import(&bytes[..]).expect("the archive imports");
    let block = resumed(&mut held, Resume::Archived).expect("no openings to keep");
    assert!(
        block.to_bytes() == at_one.to_bytes(),
        "an archive without openings opens under the cut it is resumed with"
    );

    let kinds = setup.statement_kinds(at_one.shard_counts());
    let menu = BatchCut::for_leaf(vec![kinds.clone()], BatchCut::WHOLE);
    assert_eq!(
        planned(&setup, at_one.shard_counts(), &menu),
        [[0, kinds.len() as u32]]
    );
    let tight = BatchCut {
        budget: 1,
        ..menu.clone()
    };
    let refusal = prover::ProverError::Menu {
        position: 0,
        kind: kinds[0],
    };
    assert_eq!(
        setup.statement_batches(at_one.shard_counts(), &tight),
        Err(refusal.clone())
    );
    let under_menu = common::streamed_cut(&setup, &io, menu.clone());
    let mut first = common::shards_archive(&setup.program);
    advance(&setup, &mut first, Phase::Final, menu, Resume::Refuse, 0).expect("the phases prove");
    let mut bytes = Vec::new();
    first.export(&mut bytes).expect("exporting into memory");
    let import = || TraceArchive::import(&bytes[..]).expect("the archive imports");
    let kept = prove_block(
        &setup,
        &mut import(),
        &plan,
        tight.clone(),
        Resume::Archived,
        0,
    )
    .expect("finished under its own cut");
    assert!(
        kept.to_bytes() == under_menu.to_bytes(),
        "Archived: the block is its own cut's, whatever the cut asked"
    );
    assert_eq!(
        verify_block(&setup.vk, &kept, kept.statement(), 0).map(|_| ()),
        Ok(())
    );
    for resume in [Resume::Refuse, Resume::Rebuild] {
        let refused = prove_block(&setup, &mut import(), &plan, tight.clone(), resume, 0);
        assert_eq!(refused.map(|_| ()), Err(refusal.clone()), "{resume:?}");
    }
}

/// **An upgrade resumes a checkpoint of the layout before recorded cuts**
/// (`docs/spec/streaming.md` §6), the review's reproduction.
/// `guests/shards`' archive is advanced at two shards a batch, and its
/// `PostOpening` rewritten in the layout before: the same bytes without the
/// marker, the version and the cut. With its final section or without it,
/// it resumes at two a batch under every policy to the block streamed at
/// two, byte for byte. At one a batch `Refuse` refuses it, `Archived`
/// refuses it as a section that predates recorded cuts, and `Rebuild` opens
/// it again from its post-GKR phase to the block streamed at one, its
/// post-opening phase then the new layout's. A copy emptied from
/// `PostOpening` on, the manual recovery the review used, finishes to the
/// block streamed at two.
#[test]
#[ignore = "proves the shards statement twice and its archive once, and opens it again four times: the dev server"]
fn an_upgrade_resumes_a_checkpoint_of_the_layout_before() {
    let setup = common::shards_setup();
    let io = common::empty_io();
    let cut = |per| BatchCut {
        per,
        ..BatchCut::DEFAULT
    };
    let (two, one) = (cut(2), cut(1));
    let at_two = common::streamed_cut(&setup, &io, two.clone());
    let at_one = common::streamed_cut(&setup, &io, one.clone());
    let mut archive = common::shards_archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    advance(
        &setup,
        &mut archive,
        Phase::Final,
        two.clone(),
        Resume::Refuse,
        0,
    )
    .expect("the phases prove");

    // The marker and the version, `per`, the budget and no menu, then the
    // layout before.
    let marked = archive
        .content(Phase::PostOpening)
        .expect("opened")
        .to_vec();
    let mut prefix = [
        u32::MAX.to_le_bytes(),
        1u32.to_le_bytes(),
        2u32.to_le_bytes(),
    ]
    .concat();
    prefix.extend_from_slice(&(prover::DEFAULT_BATCH_BUDGET as u64).to_le_bytes());
    prefix.push(0);
    assert!(marked.starts_with(&prefix), "the section records its cut");
    let legacy = marked[prefix.len()..].to_vec();
    let last = archive.content(Phase::Final).expect("finished").to_vec();
    let timing = trace::PhaseTiming { wall_nanos: 1 };
    let exported = |with_final: bool| -> Vec<u8> {
        let mut old = archive.clone();
        old.truncate(Phase::PostOpening).expect("emptied");
        old.fill(Phase::PostOpening, legacy.clone(), timing)
            .expect("the layout before");
        if with_final {
            old.fill(Phase::Final, last.clone(), timing)
                .expect("its final section");
        }
        let mut bytes = Vec::new();
        old.export(&mut bytes).expect("exporting into memory");
        bytes
    };
    for with_final in [false, true] {
        let bytes = exported(with_final);
        let import = || TraceArchive::import(&bytes[..]).expect("the archive imports");
        for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
            let block = prove_block(&setup, &mut import(), &plan, two.clone(), resume, 0)
                .expect("kept: the cut's batches");
            assert!(
                block.to_bytes() == at_two.to_bytes(),
                "final {with_final}, {resume:?}: kept, the block is the cut's"
            );
        }
        assert_eq!(
            prove_block(&setup, &mut import(), &plan, one.clone(), Resume::Refuse, 0).map(|_| ()),
            Err(prover::ProverError::Archive(
                "PostOpening: its batches are not the ones the cut plans for the statement".into()
            )),
            "final {with_final}: refused by default"
        );
        let refused = prove_block(
            &setup,
            &mut import(),
            &plan,
            one.clone(),
            Resume::Archived,
            0,
        );
        assert!(
            matches!(&refused, Err(prover::ProverError::Archive(e)) if e.contains("predates recorded cuts")),
            "final {with_final}: {:?}",
            refused.map(|_| ())
        );
        let mut rebuilt = import();
        let block = prove_block(&setup, &mut rebuilt, &plan, one.clone(), Resume::Rebuild, 0)
            .expect("rebuilt under the cut");
        assert!(
            block.to_bytes() == at_one.to_bytes(),
            "final {with_final}: rebuilt, the block is the cut's"
        );
        assert!(
            rebuilt
                .content(Phase::PostOpening)
                .is_some_and(|s| s.starts_with(&u32::MAX.to_le_bytes())),
            "final {with_final}: rebuilt in the new layout"
        );
        let mut emptied = import();
        emptied.truncate(Phase::PostOpening).expect("emptied");
        let block = prove_block(&setup, &mut emptied, &plan, two.clone(), Resume::Refuse, 0)
            .expect("opened again from PostGkr");
        assert!(
            block.to_bytes() == at_two.to_bytes(),
            "final {with_final}: the manual recovery"
        );
    }
}

/// **A checkpoint of the unmarked cut resumes** (`docs/spec/streaming.md`
/// §6), the review's reproduction: a genuine four-shard checkpoint in the
/// layout the revision before the marker wrote. `guests/addsub`'s archive is
/// advanced at two shards a batch, three batches, and its `PostOpening`
/// rewritten without the marker and the version: its cut, `per`, the budget
/// and no menu, then the layout before recorded cuts. With its final section
/// or without it, resumed under the original key and cut, `Refuse`,
/// `Archived` and `Rebuild` keep its openings: the block streamed at two,
/// byte for byte, which verifies. At one a batch `Refuse` refuses it and
/// `Archived` finishes it under its recorded cut, to the same block.
///
/// Then the third review's: that revision took a menu of a usable shape and
/// an empty one, and its planner passed over the empty one. The archive's
/// openings again from `PostGkr` under a menu of the statement's shape, one
/// batch, and its `PostOpening` rewritten in the unmarked cut with an empty
/// shape after that one in its menu: `Refuse` and `Archived`, under the menu
/// without it, keep its opening, the block opened under the menu, which
/// verifies.
#[test]
#[ignore = "proves the addsub statement once and its archive once: the dev server"]
fn a_checkpoint_of_the_unmarked_cut_resumes() {
    let setup = common::setup();
    let io = common::empty_io();
    let cut = |per| BatchCut {
        per,
        ..BatchCut::DEFAULT
    };
    let (two, one) = (cut(2), cut(1));
    let at_two = common::streamed_cut(&setup, &io, two.clone());
    assert_eq!(ranges(&at_two), [[0, 1], [1, 3], [3, 4]], "four shards");
    let mut archive = common::archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    advance(
        &setup,
        &mut archive,
        Phase::Final,
        two.clone(),
        Resume::Refuse,
        0,
    )
    .expect("the phases prove");

    // The marker and the version dropped: `per`, the budget and no menu,
    // then the layout before, as the revision before the marker wrote it.
    let marked = archive
        .content(Phase::PostOpening)
        .expect("opened")
        .to_vec();
    let head = [u32::MAX.to_le_bytes(), 1u32.to_le_bytes()].concat();
    assert!(marked.starts_with(&head), "the section is marked");
    let unmarked = marked[head.len()..].to_vec();
    let mut recorded = 2u32.to_le_bytes().to_vec();
    recorded.extend_from_slice(&(prover::DEFAULT_BATCH_BUDGET as u64).to_le_bytes());
    recorded.push(0);
    assert!(unmarked.starts_with(&recorded), "it begins with its cut");
    let last = archive.content(Phase::Final).expect("finished").to_vec();
    let timing = trace::PhaseTiming { wall_nanos: 1 };
    let exported = |with_final: bool| -> Vec<u8> {
        let mut old = archive.clone();
        old.truncate(Phase::PostOpening).expect("emptied");
        old.fill(Phase::PostOpening, unmarked.clone(), timing)
            .expect("the unmarked cut");
        if with_final {
            old.fill(Phase::Final, last.clone(), timing)
                .expect("its final section");
        }
        let mut bytes = Vec::new();
        old.export(&mut bytes).expect("exporting into memory");
        bytes
    };
    for with_final in [false, true] {
        let bytes = exported(with_final);
        let import = || TraceArchive::import(&bytes[..]).expect("the archive imports");
        for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
            let block = prove_block(&setup, &mut import(), &plan, two.clone(), resume, 0)
                .expect("kept: the cut's batches");
            assert!(
                block.to_bytes() == at_two.to_bytes(),
                "final {with_final}, {resume:?}: kept, the block is the cut's"
            );
            assert_eq!(
                verify_block(&setup.vk, &block, block.statement(), 0).map(|_| ()),
                Ok(()),
                "final {with_final}, {resume:?}: it verifies"
            );
        }
        assert_eq!(
            prove_block(&setup, &mut import(), &plan, one.clone(), Resume::Refuse, 0).map(|_| ()),
            Err(prover::ProverError::Archive(
                "PostOpening: its batches are not the ones the cut plans for the statement".into()
            )),
            "final {with_final}: refused by default"
        );
        let kept = prove_block(
            &setup,
            &mut import(),
            &plan,
            one.clone(),
            Resume::Archived,
            0,
        )
        .expect("finished under its recorded cut");
        assert!(
            kept.to_bytes() == at_two.to_bytes(),
            "final {with_final}: Archived, the block is its own cut's"
        );
    }

    // The menu of the statement's shape, its openings again from `PostGkr`.
    let counts: Vec<u32> = plan.shards.iter().map(|&(_, count)| count).collect();
    let usable = setup.statement_kinds(&counts);
    let menu = BatchCut::for_leaf(vec![usable.clone()], BatchCut::DEFAULT);
    let mut under = archive.clone();
    under.truncate(Phase::PostOpening).expect("emptied");
    let at_menu = prove_block(&setup, &mut under, &plan, menu.clone(), Resume::Refuse, 0)
        .expect("opened under the menu");
    assert_eq!(
        ranges(&at_menu),
        [[0, 4]],
        "one batch, the statement's shape"
    );
    // The unmarked cut with an empty shape after the usable one: `per`, the
    // budget, the presence byte and the menu's count, 1, become 2; the shape,
    // its count and four `u32`s a kind; then a shape of count 0.
    let marked = under.content(Phase::PostOpening).expect("opened").to_vec();
    assert!(marked.starts_with(&head), "the section is marked");
    let body = &marked[head.len()..];
    let shape_end = 4 + 8 + 1 + 4 + 4 + 16 * usable.len();
    assert_eq!(body[12], 1, "a menu");
    assert_eq!(body[13..17], 1u32.to_le_bytes(), "of one shape");
    let mut empty = body[..13].to_vec();
    empty.extend_from_slice(&2u32.to_le_bytes());
    empty.extend_from_slice(&body[17..shape_end]);
    empty.extend_from_slice(&0u32.to_le_bytes());
    empty.extend_from_slice(&body[shape_end..]);
    for resume in [Resume::Refuse, Resume::Archived] {
        let mut old = under.clone();
        old.truncate(Phase::PostOpening).expect("emptied");
        old.fill(Phase::PostOpening, empty.clone(), timing)
            .expect("the unmarked cut");
        let block = prove_block(&setup, &mut old, &plan, menu.clone(), resume, 0)
            .expect("kept: the empty shape dropped");
        assert!(
            block.to_bytes() == at_menu.to_bytes(),
            "{resume:?}: kept, the block is the menu's"
        );
        assert_eq!(
            verify_block(&setup.vk, &block, block.statement(), 0).map(|_| ()),
            Ok(()),
            "{resume:?}: it verifies"
        );
        assert_eq!(
            old.content(Phase::PostOpening),
            Some(&empty[..]),
            "{resume:?}: the section as it was"
        );
    }
}

/// **A bad menu is refused before any shard is proved**
/// (`docs/spec/streaming.md` §2), the review's reproduction over a real key:
/// a cut of a usable shape, the execution's shards' kinds, and an unused one
/// of `MAX_BATCH_SHARDS + 1` positions, which the planner passes over, is
/// refused, `ProverError::Cut`, by `prove_block_streaming_batched`,
/// `prove_block` and `advance` before any work, the archive keeping no
/// phase, and by `prove_block_streaming_events` and
/// `prove_block_streaming_planned` when their plan returns it, after pass 1
/// and before any shard is proved, no batch handed over.
#[test]
#[ignore = "runs pass 1 of the tiny guest twice: the dev server"]
fn a_bad_menu_is_refused_before_any_shard_is_proved() {
    let setup = common::setup();
    let mut archive = common::archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    let io = common::empty_io();
    let counts: Vec<u32> = plan.shards.iter().map(|&(_, count)| count).collect();
    let usable = setup.statement_kinds(&counts);
    let long = vec![usable[0]; MAX_BATCH_SHARDS as usize + 1];
    let bad = BatchCut::for_leaf(vec![usable, long], BatchCut::WHOLE);
    let refused = || {
        prover::ProverError::Cut("a cut's shape has more than MAX_BATCH_SHARDS positions".into())
    };
    assert_eq!(
        prover::prove_block_streaming_batched(&setup, &io, common::IN_FLIGHT, bad.clone(), 0)
            .map(|_| ()),
        Err(refused())
    );
    let block = prove_block(&setup, &mut archive, &plan, bad.clone(), Resume::Refuse, 0);
    assert_eq!(block.map(|_| ()), Err(refused()));
    for until in [Phase::PostCommit, Phase::Final] {
        let advanced = advance(&setup, &mut archive, until, bad.clone(), Resume::Rebuild, 0);
        assert_eq!(advanced, Err(refused()));
    }
    assert!(
        archive.content(Phase::PostCommit).is_none(),
        "no global phase was committed"
    );
    let mut handed = 0;
    let events = prover::prove_block_streaming_events(
        &setup,
        &io,
        common::IN_FLIGHT,
        |_: &[u32]| bad.clone(),
        |_| handed += 1,
        0,
    );
    assert_eq!(events.map(|_| ()), Err(refused()));
    let planned = prover::prove_block_streaming_planned(
        &setup,
        &io,
        common::IN_FLIGHT,
        |_: &Pass1| {
            Ok(Pass2 {
                cut: bad.clone(),
                max_in_flight: 1,
                held: None,
            })
        },
        |_| handed += 1,
        0,
    );
    assert_eq!(planned.map(|_| ()), Err(refused()));
    assert_eq!(handed, 0, "no batch was handed over");
}

/// **Eager openings are the openings at the end** (`docs/spec/streaming.md`
/// §2, §6). The streaming path opens each batch as soon as its last shard is
/// proved, and the archived path as soon as its shards' GKR passes are done;
/// the block assembled by hand from the per-shard component — every shard
/// proved first, in statement order, and every batch opened after, in batch
/// order — is both of theirs, byte for byte. At one shard a batch the first
/// add/sub shard's batch closes mid-run and opens while the execution goes
/// on, the last shards' batches close together at the exit; at two and four,
/// `INIT_TEARDOWN`'s shard is a batch alone, and the first add/sub shard's
/// batch, `[1, 3)` and `[1, 5)`, waits with it proved long before for shards
/// of the exit: the add/sub family's last, partial one, and at four the
/// input window's.
#[test]
#[ignore]
fn eager_openings_are_the_openings_at_the_end() {
    let setup = common::shards_setup();
    let io = common::empty_io();
    for per in [1, 2, 4] {
        let cut = BatchCut {
            per,
            ..BatchCut::DEFAULT
        };
        let at_the_end =
            opened_at_the_end(&setup, &common::shards_archive(&setup.program), cut.clone());
        assert_eq!(
            ranges(&at_the_end),
            planned(&setup, at_the_end.shard_counts(), &cut),
            "per {per}"
        );
        if per == 4 {
            assert_eq!(ranges(&at_the_end), [[0, 1], [1, 5], [5, 6]]);
        }
        assert_eq!(
            verify_block(&setup.vk, &at_the_end, at_the_end.statement(), 0).map(|_| ()),
            Ok(()),
            "per {per}"
        );
        let streamed = common::streamed_cut(&setup, &io, cut.clone());
        assert!(
            streamed.to_bytes() == at_the_end.to_bytes(),
            "per {per}: the streamed block's eager openings are not the openings at the end"
        );
        let mut archive = common::shards_archive(&setup.program);
        let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
        let archived = prove_block(&setup, &mut archive, &plan, cut.clone(), Resume::Refuse, 0)
            .expect("the archived block proves");
        assert!(
            archived.to_bytes() == at_the_end.to_bytes(),
            "per {per}: the archived block's eager openings are not the openings at the end"
        );
    }
}

/// The block of `archive`'s execution under `cut`, its openings made at the
/// end: every shard proved from the per-shard component in statement order
/// and held, then every batch opened in batch order, as the prover did before
/// its openings were eager.
fn opened_at_the_end(setup: &ProverSetup, archive: &TraceArchive, cut: BatchCut) -> BlockProof {
    let inputs = statement_inputs(setup, archive).expect("the statement");
    let ctx = ProvingContext {
        setup,
        global: global_commit_phase(&setup.vk, &inputs, 0),
    };
    let (proofs, held): (Vec<ShardProof>, Vec<_>) =
        statement_shards(&setup.program.config, &inputs.shard_counts)
            .into_iter()
            .map(|(family, index)| {
                let columns = shard_columns(setup, archive, family, index, &inputs.windows)
                    .expect("the shard's columns");
                let (proof, held, _) = prove_shard_columns(&ctx, family, index, columns);
                (proof, held)
            })
            .unzip();
    let mut held = held.into_iter();
    let openings = setup
        .statement_batches(&inputs.shard_counts, &cut)
        .expect("the cut cuts the statement")
        .into_iter()
        .map(|planned| {
            let [start, end] = planned.range;
            let batch = held.by_ref().take((end - start) as usize).collect();
            open_batch(&ctx, start, planned.shape, batch).0
        })
        .collect();
    BlockProof {
        config: setup.vk.config.clone(),
        statement: public_inputs(&ctx.global, &proofs),
        shards: proofs,
        openings,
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
    assert_eq!(
        verify_block(&setup.vk, &block, block.statement(), 0).map(|_| ()),
        Ok(())
    );
}
