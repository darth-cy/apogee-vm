//! The host SDK: a guest ELF and its inputs in, a `BlockProof` out.
//!
//! # What is here, and what is not
//!
//! [`prove`] and [`verify`] are **wrappers and nothing more**, over
//! `prover::prove_block_streaming` and `verifier::verify_block`; what they
//! save a caller is the preamble that every end-to-end path in this repository
//! writes out by hand. [`prove`] does not check the block it returns.
//! [`verify`] is **the Prover Host's internal check** of an app's block, and
//! no command offers it: the one proof publicly accepted is a final proof
//! (`verifier::verify_final`).
//!
//! The verifier's `(key, proof, public inputs, layer)` signature
//! holds exactly: [`verify`] takes `(&VerifyingKey, &BlockProof)`, reads the
//! statement out of the proof, which is what `verifier::verify_block`'s own
//! callers already do, and verifies at layer 0, an app's block's
//! (`docs/spec/proof.md` §2), at which [`prove`] proves. It adds nothing to the
//! verifier's inputs — there is no witness, no trace, no prover state, and no
//! second copy of the statement to disagree with the first.
//!
//! # **Streaming is the only proving path**
//!
//! [`prove`] calls `prover::prove_block_streaming`, the prover's one way to a
//! block, and nothing else (`docs/spec/streaming.md`). Two consequences a
//! caller sees:
//!
//! - `max_in_flight` is an argument. It is the backpressure that bounds the
//!   shards being worked — the prover's worker count, each worker holding one
//!   shard at a time — and the caller is the only one that knows the machine.
//!   [`DEFAULT_MAX_IN_FLIGHT`], 8, is what every caller here passes.
//! - **There is no trace to return**, only the run's own clocks:
//!   [`Proven::report`] carries one wall clock per pass, and the executor's
//!   time inside each. The guest is stepped by whichever worker needs the
//!   next shard while the others prove theirs, so the executor's time
//!   overlaps the rest and is not a slice of the wall.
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
//! # The Ethereum proof
//!
//! [`eth::prove`] wraps a batch's final proof for Ethereum: W over it, W's
//! check built as an op list for the batch's data tape, and the Go prover,
//! a subprocess started first, 384 bytes out ([`eth::PROOF_BYTES`],
//! `docs/tools.md` §11). `host`'s binary writes a core release's files with
//! it.

pub use check::{check, CheckFailure, CheckReport};
pub use prover::DEFAULT_MAX_IN_FLIGHT;

mod check;
pub mod eth;

use std::fmt;
use std::time::Instant;

use constants::{ecall, family};
use emulator::GuestIo;
use loader::{load_elf, LoaderError};
use program::{decode_program, ProgramError, ProgramParams};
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
/// **RX and the compact `ADD_SUB_LUI_AUIPC` form are recursion's alone.** An
/// image declaring `RX_RUN` (`docs/spec/rx.md`) is refused as
/// [`SetupError::Rx`] before it is decoded; a node's image is set up through
/// recursion's own path, `recursion::NodeSetup`. The compact form
/// (`docs/spec/add-sub.md` §6) is chosen by height alone, and the assertion
/// below holds at compile time that the standard heights never choose it.
///
/// This is steps 1 to 4 of the path `crates/prover`'s module documentation
/// describes.
pub fn setup(elf: &[u8]) -> Result<ProverSetup, SetupError> {
    let image = load_elf(elf).map_err(SetupError::Load)?;
    if image.delegations.contains(&ecall::RX_RUN) {
        return Err(SetupError::Rx);
    }
    let (tables, config) =
        decode_program(&image, &ProgramParams::defaults()).map_err(SetupError::Decode)?;
    ProverSetup::new(Program {
        image,
        tables,
        config,
    })
    .map_err(SetupError::Register)
}

const _: () = assert!(
    family::DEFAULT_HEIGHTS[family::ADD_SUB_LUI_AUIPC as usize] != family::ADD_SUB_COMPACT_HEIGHT,
    "the standard heights choose ADD_SUB_LUI_AUIPC's compact form, which is recursion's alone"
);

/// Every way [`setup`] refuses a guest.
#[derive(Debug)]
pub enum SetupError {
    /// The ELF does not load.
    Load(LoaderError),
    /// The image declares `RX_RUN`, which only a recursion node calls.
    Rx,
    /// The image does not decode at the standard heights.
    Decode(ProgramError),
    /// The decoded program does not register.
    Register(ProverError),
}

impl fmt::Display for SetupError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            SetupError::Load(e) => write!(f, "the guest ELF does not load: {e:?}"),
            SetupError::Rx => write!(f, "the guest declares RX_RUN, which is recursion's alone"),
            SetupError::Decode(e) => write!(f, "the guest does not decode: {e}"),
            SetupError::Register(e) => write!(f, "the program does not register: {e:?}"),
        }
    }
}

/// Execute the guest over `io` and prove the block, streaming, in batches of
/// `constants::K` positions.
///
/// One untraced execution of the guest, then one call into
/// `prover::prove_block_streaming` at layer 0, an app's block's
/// (`docs/spec/proof.md` §2), which executes the guest
/// twice — once to its statement, once to prove each shard as it fills — and
/// never works more than `max_in_flight` shards at once, one per worker,
/// keeping of each proved shard what its opening batch reads until the batch
/// is opened, as soon as its last shard is proved. The batches are the runs
/// of `K`, 32, in the statement's order, the execution's
/// (`docs/spec/streaming.md` §2). `max_in_flight` must be at least 1;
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
pub fn prove(setup: &ProverSetup, io: &GuestIo, max_in_flight: usize) -> Result<Proven, String> {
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
    let summary = prover::prove_block_streaming(setup, io, max_in_flight, &mut batches, 0)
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
/// **The Prover Host's internal check**, and no public acceptance: no command
/// offers it, and the one proof anyone else accepts is a final proof,
/// compressed through recursion (`verifier::verify_final`).
///
/// It is a two-line call into
/// `verifier::verify_block(vk, block, block.statement(), 0)`, its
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_setups_of_one_guest_are_one_identity() {
        let elf = test_support::guest_elf("addsub");
        let one = setup(&elf).unwrap_or_else(|e| panic!("addsub: {e}"));
        let two = setup(&elf).unwrap_or_else(|e| panic!("addsub: {e}"));
        assert_eq!(one.vk.identity, two.vk.identity);
    }
}
