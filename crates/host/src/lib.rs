//! The host SDK: a guest ELF and its inputs in, a `BlockProof` out.
//!
//! # What is here, and what is not
//!
//! [`prove`] and [`verify`] are **convenience wrappers and nothing more**.
//! `prover::prove_block_streaming` and `verifier::verify_block` remain the
//! protocol entry points and every test calls them; what these two save a
//! caller is the preamble that every end-to-end path in this repository writes
//! out by hand. The verifier's `(key, proof, public inputs, layer)` signature
//! holds exactly: [`verify`] takes `(&VerifyingKey, &BlockProof)`, reads the
//! statement out of the proof, which is what `verifier::verify_block`'s own
//! callers already do, and verifies at layer 0, an app's block's
//! (`docs/spec/proof.md` §2), at which [`prove`] proves. It adds nothing to the
//! verifier's inputs — there is no witness, no trace, no prover state, and no
//! second copy of the statement to disagree with the first.
//!
//! # **Streaming is the only proving path**
//!
//! [`prove`] calls `prover::prove_block_streaming` and nothing else. The
//! archived path — `prover::prove_block` over a `TraceArchive` — compiles and
//! is what `checker`'s column-fill suites and the tamper harness build their
//! columns from, but **nothing proves through it**, here or anywhere, but the
//! test that holds its block to the streamed one's bytes
//! (`docs/spec/streaming.md` §6). Two consequences a caller sees:
//!
//! - `max_in_flight` is an argument. It is the backpressure that bounds the
//!   shards being worked — the prover's worker count, each worker holding one
//!   shard at a time — and the caller is the only one that knows the machine.
//!   [`DEFAULT_MAX_IN_FLIGHT`], 8, is what every caller here passes.
//! - **There is no archive to return**, so there are no per-phase section
//!   clocks either. [`Proven::report`] carries the streaming run's own clocks
//!   instead: one wall clock per pass, and the executor's time inside each.
//!   The guest is stepped by whichever worker needs the next shard while the
//!   others prove theirs, so the executor's time overlaps the rest and is not
//!   a slice of the wall.
//!
//! The guest's execution is not timed separately here. It does not need
//! to be: `StreamingReport`'s `pass1_execute_ns` and `pass2_execute_ns` are
//! measured inside the prover, around the executor itself, which is a tighter
//! interval than this function could take. [`prove`]'s own untraced run, the
//! exit-status check before the prover starts, is in `Proven::wall_nanos`
//! alone.
//!
//! # Checking before proving
//!
//! [`check`] runs the execution [`prove`] would prove, under a cycle cap, and
//! holds every shard's witness — built by the prover's own fills — to its
//! circuit, committing and proving nothing: what a Prover Host runs on a
//! candidate batch so that one whose proof would fail is refused before any
//! proving starts (`docs/spec/streaming.md` §7). [`CheckFailure`] names what
//! failed: the executor's error, the exit status, or the family, shard, row
//! and relation or channel.
//!
//! # Many blocks, one final proof
//!
//! [`prove_final`] proves a list of blocks and joins them to one final proof
//! on a `tree::Server` (`docs/spec/orchestration.md` §4): stage 1's block and
//! leaf slots around the handover queue, the barrier, stage 2's joins over
//! the fixed tree, and `Final`, under a new job's record of the deployment's
//! admitted list, `K` and `F`. [`prove_final_as`] is a retry's, under the
//! record the job began with. Each refuses with a [`FinalError`], a value a
//! caller acts on.
//!
//! # The proof archive
//!
//! [`proof_archive`] is the files a proof leaves on disk: a block's four
//! (`write_proof`), and a final proof's four (`write_final`,
//! [`FinalProof::write`]), which are exactly what the `verifier` CLI's one
//! form, `verifier final <admitted> <dir> <stem>`, reads back
//! (`docs/tools.md` §6). **The proof is the only thing a proving run
//! archives.** It is `verifier::proof_archive`, re-exported: the format's
//! reader is the CLI, so its writer lives beside the reader and there is one
//! definition of it.

pub use check::{check, CheckFailure, CheckReport};
pub use prover::DEFAULT_MAX_IN_FLIGHT;
pub use tree::FinalProof;
pub use verifier::proof_archive;

mod check;

use std::fmt;
use std::time::Instant;

use emulator::GuestIo;
use loader::load_elf;
use program::{decode_program, ProgramParams};
use prover::{Program, ProverError, ProverSetup, StreamingReport};
use verifier_core::{BlockProof, VerifyError, VerifyingKey};

/// Everything one proving run produced, beside the proof itself.
///
/// All of it is a measurement, and none of it is evidence: the block is
/// byte-identical whatever this says, and nothing in a proof reads it.
pub struct Proven {
    /// The block proof, which carries its own statement and `VmConfig`.
    pub block: BlockProof,
    /// What the streaming run measured about itself: the two passes' wall
    /// clocks and the executor's time in each, the shard count, and the most
    /// shards it held at once.
    pub report: StreamingReport,
    /// The guest's exit status, which is `x10`'s final value: always 0, the
    /// only status [`prove`] proves.
    pub exit_code: i32,
    /// Cycles the execution took.
    pub cycles: u64,
    /// The journal, which is also `block.statement().output`.
    pub journal: Vec<u8>,
    /// Wall-clock of the whole call, all three executions included.
    pub wall_nanos: u64,
}

/// A guest ELF as a `ProverSetup`, at the standard heights,
/// `constants::family::DEFAULT_HEIGHTS` (`docs/spec/circuits.md` §1.1): the
/// one table, so a guest has one identity.
///
/// This is steps 1 to 4 of the path `crates/prover`'s module documentation
/// describes.
pub fn setup(elf: &[u8]) -> Result<ProverSetup, String> {
    let image = load_elf(elf).map_err(|e| format!("the guest ELF does not load: {e:?}"))?;
    let (tables, config) = decode_program(&image, &ProgramParams::defaults())
        .map_err(|e| format!("the guest does not decode: {e}"))?;
    ProverSetup::new(Program {
        image,
        tables,
        config,
    })
    .map_err(|e| format!("the program does not register: {e:?}"))
}

/// Execute the guest over `io` and prove the block, streaming, in batches of
/// `K = k` positions.
///
/// One untraced execution of the guest, then one call into
/// `prover::prove_block_streaming` at layer 0, an app's block's
/// (`docs/spec/proof.md` §2), which executes the guest
/// twice — once to its statement, once to prove each shard as it fills — and
/// never works more than `max_in_flight` shards at once, one per worker,
/// keeping of each proved shard what its opening batch reads until the batch
/// is opened, as soon as its last shard is proved. The batches are runs of
/// `K` in the statement's order, the execution's (`docs/spec/streaming.md`
/// §2): `k` from 1 to `verifier_core::MAX_BATCH_SHARDS`, the caller's — a
/// deployment's batch size. `max_in_flight` must be at least 1;
/// `docs/spec/streaming.md` §5 is what it bounds and why the caller chooses it.
///
/// A guest whose run is fatal — a misaligned access, a read outside the
/// addressable window, a journal past its window — returns the executor's
/// error and no proof, which is the executor's contract and not this
/// function's choice.
///
/// **Only an execution that exits 0 is proved.** Any other status — a panic's
/// 101, the SDK's 70 and 71, any `exit(n)` — is a failed execution, which no
/// verifier accepts (`docs/spec/proof.md` §6, step 0), and is refused with
/// `ProverError::NonzeroExit`, naming the status, before any proving work.
/// That is what the first execution is for: the prover refuses such a run
/// too, but the status exists only at the exit, so it learns it only after
/// its first pass has committed every shard the execution filled. The cost is
/// one run of the guest with no tracer, the cheapest of the three.
pub fn prove(
    setup: &ProverSetup,
    io: &GuestIo,
    k: u32,
    max_in_flight: usize,
) -> Result<Proven, String> {
    let started = Instant::now();
    let refused = |e: ProverError| format!("the block does not prove: {e:?}");
    // A fatal run is the error the prover would have returned for it, from the
    // same executor over the same `(image, io)`.
    let execution = emulator::run(&setup.program.image, io)
        .map_err(|e| refused(ProverError::Trace(e.to_string())))?;
    if execution.exit_code != 0 {
        return Err(refused(ProverError::NonzeroExit {
            status: execution.exit_code as u32,
        }));
    }
    // The two at layer 0: the streaming prover hands each batch over as it
    // opens, and a standalone caller collects them into the block
    // (`docs/spec/streaming.md` §1).
    let mut batches = prover::Collect::default();
    let summary = prover::prove_block_streaming(setup, io, k, max_in_flight, &mut batches, 0)
        .map_err(refused)?;
    let block = batches.into_block(&summary);
    let report = summary.report;
    // The statement is where the execution's own facts live: these are the
    // values the proof binds rather than the check's reading of them.
    // `x10`'s final value, which the statement carries as a `u32` and the
    // executor reports as an `i32`: the same 32 bits, and 0, the one status
    // the check above lets through.
    let exit_code = block.statement().exit_status as i32;
    let journal = block.statement().output.clone();
    Ok(Proven {
        block,
        cycles: report.cycles,
        report,
        exit_code,
        journal,
        wall_nanos: started.elapsed().as_nanos() as u64,
    })
}

/// `verifier::verify_block`, with the statement read out of the proof, at
/// layer 0: an app's block, which [`prove`] proves.
///
/// The one block verification path: this is a two-line call into
/// `verifier::verify_block(vk, block, block.statement(), 0)`, which is what
/// every caller of that function in this repository already writes, its
/// answer on acceptance — the batches' setup claims, each already held to the
/// key's setup there — dropped: a host acts on the block alone. It exists
/// so that a host-side caller cannot accidentally pass a statement that is not
/// the proof's — `verify_block`'s own check 1 refuses that with
/// `VerifyError::Statement`, so the mistake is caught either way, but a wrapper
/// that cannot make it is better than an error that names it.
///
/// **Identity is not checked here and cannot be.** A key recomputes its own
/// identity when it loads, so it is not its own authority for it: what makes a
/// proof a proof *of a particular program* is `vk.identity.to_bytes()` compared
/// against a value from a channel the prover does not control. That is one
/// comparison and the caller writes it, exactly as the `verifier` CLI takes
/// the identities it admits as a separate argument: `verifier final
/// <admitted> <dir> <stem>`, `<admitted>` a file of 1 to 16 lines, each an
/// identity's 64 bytes as 128 lowercase hex digits (`docs/tools.md` §6).
pub fn verify(vk: &VerifyingKey, block: &BlockProof) -> Result<(), VerifyError> {
    verifier::verify_block(vk, block, block.statement(), 0).map(|_| ())
}

/// Prove every block and join them to one final proof, a new job of
/// `server`'s deployment (`docs/spec/orchestration.md` §4.6, "Entry
/// points"): block `i` is `ios[i]` under the program setup `setups[i]`, which
/// the block slot that takes the block loads, and the blocks are submitted in
/// that order, which the final proof's claims keep. It is
/// `tree::Server::prove` under the deployment's record
/// (`tree::Deployment::record`: its admitted list, `K` and `F`).
///
/// The answer carries the job's record and a report of each job — its wall
/// clock and layer, and for a block the claims the pause rule held back and
/// its time waiting to hand over — and no admitted list to verify under:
/// whoever accepts the proof verifies it under its own trusted identities,
/// [`FinalProof::verify`]`(admitted)`, as the `verifier` CLI takes
/// `<admitted>` (`docs/tools.md` §6).
///
/// Refused, [`FinalError`], where the lengths differ, or with the tree's
/// error: a record, a workload's length or an unsupported block before any
/// job, then the earliest failing job in submission order. No partial final
/// proof is returned.
pub fn prove_final(
    server: &tree::Server,
    setups: &[&ProverSetup],
    ios: &[GuestIo],
) -> Result<FinalProof, FinalError> {
    prove_final_as(server, setups, ios, &server.deployment().record())
}

/// [`prove_final`] under `record`, the record a job began with
/// (`docs/spec/orchestration.md` §4.6, "The job's record"): a retry's. A
/// record whose list, `K` or `F` is not the server's deployment's is refused
/// before any job, `tree::TreeError::Record`: a job is retried only in the
/// deployment it began in.
pub fn prove_final_as(
    server: &tree::Server,
    setups: &[&ProverSetup],
    ios: &[GuestIo],
    record: &tree::JobRecord,
) -> Result<FinalProof, FinalError> {
    lengths(setups.len(), ios.len())?;
    let blocks: Vec<(&ProverSetup, &GuestIo)> = setups.iter().copied().zip(ios).collect();
    server.prove(&blocks, record).map_err(FinalError::Tree)
}

/// `setups` setups for `ios` inputs: one a block, or [`FinalError::Lengths`].
fn lengths(setups: usize, ios: usize) -> Result<(), FinalError> {
    if setups != ios {
        return Err(FinalError::Lengths { setups, ios });
    }
    Ok(())
}

/// Why [`prove_final`] or [`prove_final_as`] returns no final proof
/// (`docs/spec/orchestration.md` §4.6): a value a caller acts on, never text
/// it parses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FinalError {
    /// `setups` setups for `ios` inputs: not one a block.
    Lengths { setups: usize, ios: usize },
    /// The tree's refusal (`tree::TreeError`): a record's, an unsupported
    /// block's and a workload's length among them. None depends on the
    /// machine or the server's parameters: there is no capacity error.
    Tree(tree::TreeError),
}

impl fmt::Display for FinalError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            FinalError::Lengths { setups, ios } => {
                write!(f, "{setups} setups for {ios} inputs: one a block")
            }
            FinalError::Tree(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for FinalError {}

#[cfg(test)]
mod tests {
    use super::*;

    /// **The lengths are held first, and each refusal reads as the tree's**
    /// (`docs/spec/orchestration.md` §4.6): setups and inputs not one a block
    /// are refused before the server is asked; the tree's errors pass through
    /// with their own words.
    #[test]
    fn the_lengths_are_held_and_the_trees_errors_pass_through() {
        assert_eq!(
            lengths(0, 1),
            Err(FinalError::Lengths { setups: 0, ios: 1 })
        );
        assert_eq!(lengths(2, 2), Ok(()));
        assert_eq!(
            FinalError::Lengths { setups: 0, ios: 1 }.to_string(),
            "0 setups for 1 inputs: one a block"
        );
        for e in [
            tree::TreeError::Empty,
            tree::TreeError::Record(tree::RecordError::Batch),
            tree::TreeError::Unsupported {
                block: 3,
                family: 12,
                height: 1 << 18,
            },
        ] {
            assert_eq!(FinalError::Tree(e.clone()).to_string(), e.to_string());
        }
    }

    #[test]
    fn two_setups_of_one_guest_are_one_identity() {
        let elf = test_support::guest_elf("addsub");
        let one = setup(&elf).unwrap_or_else(|e| panic!("addsub: {e}"));
        let two = setup(&elf).unwrap_or_else(|e| panic!("addsub: {e}"));
        assert_eq!(one.vk.identity, two.vk.identity);
    }
}
