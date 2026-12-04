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
//! [`prove_final`] proves a list of blocks for recursion and joins them to
//! one final proof (`docs/spec/orchestration.md` §4): `tree::prove` over the
//! deployment's nodes, under a new job's record of its planning policy, at
//! this machine's options, every block's job, every leaf and join, and
//! `Final`, scheduled by `tree::Scheduler`. [`prove_final_as`] is a retry's,
//! under the record the job began with. Each refuses with a [`FinalError`],
//! a value a caller acts on: [`FinalError::capacity`] tells a job to retry
//! on a larger worker from one no worker runs.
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

/// A guest ELF and the heights it is preprocessed under, as a `ProverSetup`.
///
/// This is steps 1 to 4 of the path `crates/prover`'s module documentation
/// describes.
pub fn setup(elf: &[u8], params: &ProgramParams) -> Result<ProverSetup, String> {
    let image = load_elf(elf).map_err(|e| format!("the guest ELF does not load: {e:?}"))?;
    let (tables, config) =
        decode_program(&image, params).map_err(|e| format!("the guest does not decode: {e}"))?;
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

/// Prove every block for recursion and join them to one final proof, a new
/// job of `deployment` (`docs/spec/orchestration.md` §4): block `i` is
/// `ios[i]` under `setups[i]`, and the blocks are submitted in that order,
/// which the final proof's claims keep. The deployment's nodes are set up
/// once (`tree::NodeSetup`: each class's key, heavy), then `tree::prove`
/// runs the tree under the deployment's record (`tree::Deployment::record`:
/// its admitted list and planning policy) at this machine's options
/// (`tree::Options::machine`), the policy and the worker's limits apart:
/// each block cut by its config's profiles' shapes, each batch's leaf
/// started as soon as its inputs exist, joins formed over consecutive
/// proofs (under the default policy, `tree::Planning::REFERENCE`, in fixed
/// groups of at most six, the same on every machine), and `Final`, which
/// holds the top proof to `verify_final` under the
/// deployment's admitted list: the prover's check of its own tree. The
/// answer carries the job's record, each block's plan and each job's wall
/// clock, memory, shards in flight and layer, and no admitted list to verify
/// under: whoever accepts the proof verifies it under its own trusted
/// identities, from a channel the prover does not control,
/// [`FinalProof::verify`]`(admitted)`, as the `verifier` CLI takes
/// `<admitted>` (`docs/tools.md` §6).
///
/// Refused, [`FinalError`], where the lengths differ, the deployment's
/// nodes are not set up, a block's config has no profile, or a job fails:
/// the earliest in submission order, once every running job has ended. No
/// partial final proof is returned. A job this machine cannot run even idle
/// at one shard in flight is refused with the bytes it needs and the bytes
/// there are (`tree::TreeError::Capacity`, [`FinalError::capacity`]): the
/// caller may retry it on a larger machine, under the record it began with,
/// by [`prove_final_as`].
pub fn prove_final(
    setups: &[&ProverSetup],
    ios: &[GuestIo],
    deployment: &tree::Deployment,
) -> Result<FinalProof, FinalError> {
    prove_final_as(setups, ios, deployment, &deployment.record())
}

/// [`prove_final`] under `record`, the record a job of `deployment` began
/// with (`docs/spec/orchestration.md` §4, "The job's record"): a retry, which
/// keeps the planning policy the job began under whatever the deployment
/// sets for new jobs now, and under `tree::Planning::Pinned` makes the same
/// plan on this machine as on any other. Refused before any node is set up
/// where the record does not hold in the deployment
/// (`tree::JobRecord::check`): its admitted list or its routing not the
/// deployment's, so a job is retried only in the deployment it began in; or
/// its planning policy forming no tree, as a record restored from storage
/// may, refused and never a panic.
pub fn prove_final_as(
    setups: &[&ProverSetup],
    ios: &[GuestIo],
    deployment: &tree::Deployment,
    record: &tree::JobRecord,
) -> Result<FinalProof, FinalError> {
    preflight(setups.len(), ios.len(), deployment, record)?;
    let nodes = tree::NodeSetup::new(deployment).map_err(FinalError::Nodes)?;
    let blocks: Vec<(&ProverSetup, &GuestIo)> = setups.iter().copied().zip(ios).collect();
    tree::prove(&nodes, &blocks, record, &tree::Options::machine()).map_err(FinalError::Tree)
}

/// What [`prove_final_as`] refuses before any node is set up, each class's
/// key a commitment of every setup column of its image
/// (`docs/spec/orchestration.md` §4, "The job's record"): `setups` setups
/// for `ios` inputs, not one a block; then a record that does not hold in
/// `deployment`, `tree::JobRecord::check` over its admitted list and its
/// profiles, the routing. `tree::prove` refuses such a record too, but only
/// once the keys are built.
fn preflight(
    setups: usize,
    ios: usize,
    deployment: &tree::Deployment,
    record: &tree::JobRecord,
) -> Result<(), FinalError> {
    if setups != ios {
        return Err(FinalError::Lengths { setups, ios });
    }
    record
        .check(&deployment.admitted(), &deployment.profiles)
        .map_err(|reason| FinalError::Tree(tree::TreeError::Record(reason)))
}

/// Why [`prove_final`] or [`prove_final_as`] returns no final proof
/// (`docs/spec/orchestration.md` §4): a value a caller acts on, never text
/// it parses. Its words are those the two gave as a string before.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FinalError {
    /// `setups` setups for `ios` inputs: not one a block.
    Lengths { setups: usize, ios: usize },
    /// The deployment's nodes are not set up (`tree::NodeSetup::new`).
    Nodes(tree::NodeSetupError),
    /// The tree's refusal (`tree::prove`, `docs/spec/orchestration.md` §4,
    /// "Failure"): among them a record that does not hold in the deployment,
    /// `tree::TreeError::Record`, and a job this worker cannot run even idle
    /// at one shard in flight, `tree::TreeError::Capacity`
    /// ([`FinalError::capacity`]).
    Tree(tree::TreeError),
}

impl FinalError {
    /// `(required, available)`, the bytes a job needs at one shard in
    /// flight and the bytes this worker's budget has, where the refusal is
    /// `tree::TreeError::Capacity` (`docs/spec/orchestration.md` §4,
    /// "Capacity and unsupported"): the caller may retry the job, under its
    /// record, on a worker whose budget holds `required`. `None` for
    /// any other refusal, an unsupported workload (`tree::TreeError::NoLeaf`,
    /// a block's `ProverError::Menu`) and a refused record among them, which
    /// no worker runs.
    pub fn capacity(&self) -> Option<(u64, u64)> {
        match self {
            FinalError::Tree(tree::TreeError::Capacity {
                required,
                available,
                ..
            }) => Some((*required, *available)),
            _ => None,
        }
    }
}

impl fmt::Display for FinalError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            FinalError::Lengths { setups, ios } => {
                write!(f, "{setups} setups for {ios} inputs: one a block")
            }
            FinalError::Nodes(e) => write!(f, "the deployment's nodes: {e}"),
            FinalError::Tree(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for FinalError {}

#[cfg(test)]
mod tests {
    use super::*;

    /// **A retry under another deployment's record is refused before any
    /// node is set up** (`docs/spec/orchestration.md` §4, "The job's
    /// record"). A deployment of no class admits no identity, and has no key
    /// to build: a record admitting one is refused,
    /// `RecordError::Admitted`, before `tree::NodeSetup::new`, as it would
    /// be before a real deployment's classes' keys are built; one setup short
    /// of the inputs is refused before that. The deployment's own record, a
    /// new job's or a retry's of another policy, passes and meets the tree's
    /// next refusal: no block.
    #[test]
    fn a_retry_under_another_deployments_record_is_refused() {
        let deployment = tree::Deployment {
            classes: Vec::new(),
            profiles: Vec::new(),
            planning: tree::Planning::Eager,
        };
        let other = tree::JobRecord {
            admitted: vec![verifier_core::ProgramIdentity(verifier_core::ZERO_DIGEST)],
            routing: Vec::new(),
            planning: tree::Planning::REFERENCE,
        };
        let record = FinalError::Tree(tree::TreeError::Record(tree::RecordError::Admitted));
        assert_eq!(
            prove_final_as(&[], &[], &deployment, &other).err(),
            Some(record)
        );
        let io = GuestIo {
            input: Vec::new(),
            advice: Vec::new(),
        };
        assert_eq!(
            prove_final_as(&[], &[io], &deployment, &other).err(),
            Some(FinalError::Lengths { setups: 0, ios: 1 })
        );
        let no_block = FinalError::Tree(tree::TreeError::NoBlock);
        assert_eq!(
            prove_final(&[], &[], &deployment).err(),
            Some(no_block.clone())
        );
        let retry = tree::JobRecord {
            planning: tree::Planning::REFERENCE,
            ..deployment.record()
        };
        assert_eq!(
            prove_final_as(&[], &[], &deployment, &retry).err(),
            Some(no_block)
        );
    }

    /// **A capacity refusal is told apart without reading text**
    /// (`docs/spec/orchestration.md` §4, "Capacity and unsupported"): a job
    /// this worker cannot run even idle, `tree::TreeError::Capacity`, gives
    /// `FinalError::capacity` its bytes needed and the budget, which a caller
    /// retries on a larger worker; a refusal of the inputs' lengths, of the
    /// nodes, of a record, an unsupported workload and a failed block give
    /// `None`. Each one's words are those the string error gave.
    #[test]
    fn a_capacity_refusal_is_told_apart_without_reading_text() {
        let gib = 1u64 << 30;
        let refused = tree::TreeError::Capacity {
            job: tree::JobId(0),
            required: 32 * gib,
            available: 28 * gib,
        };
        let capacity = FinalError::Tree(refused.clone());
        assert_eq!(capacity.capacity(), Some((32 * gib, 28 * gib)));
        assert_eq!(capacity.to_string(), refused.to_string());

        let nodes = tree::NodeSetupError::Shape {
            class: recursion::class::Class::N20,
        };
        let others = [
            (
                FinalError::Lengths { setups: 0, ios: 1 },
                "0 setups for 1 inputs: one a block".to_string(),
            ),
            (
                FinalError::Nodes(nodes.clone()),
                format!("the deployment's nodes: {nodes}"),
            ),
            (
                FinalError::Tree(tree::TreeError::Record(tree::RecordError::Admitted)),
                tree::RecordError::Admitted.to_string(),
            ),
            (
                FinalError::Tree(tree::TreeError::NoLeaf { block: 0 }),
                tree::TreeError::NoLeaf { block: 0 }.to_string(),
            ),
            (
                FinalError::Tree(tree::TreeError::Block {
                    block: 0,
                    error: ProverError::NonzeroExit { status: 101 },
                }),
                format!("block 0: {:?}", ProverError::NonzeroExit { status: 101 }),
            ),
        ];
        for (error, words) in &others {
            assert_eq!(error.capacity(), None, "{error}");
            assert_eq!(&error.to_string(), words);
        }
    }

    /// **A record that does not hold in the deployment is refused before any
    /// node is set up** (`docs/spec/orchestration.md` §4, "The job's
    /// record"), the review's two cases, in the preflight, which builds no
    /// key. The deployment gives the reference profile to `N20`, then to
    /// `N22`, so its blocks route to `N20`: a record of the two in the other
    /// order, whose blocks route to `N22`, is refused,
    /// `RecordError::Routing`, though it admits the same list. A record
    /// restored with `Pinned { max_children: 1 }` beside the deployment's
    /// own list and routing is refused, `RecordError::Planning`, where it
    /// once passed, the keys were built, and the scheduler panicked.
    /// `prove_final_as` refuses each the same; the deployment's own record
    /// passes the preflight, to the tree's next refusal, no block.
    #[test]
    fn a_record_that_does_not_hold_is_refused_before_any_node_is_set_up() {
        use recursion::class::Class;
        let profile = verifier_core::Profile::reference();
        let deployment = tree::Deployment {
            classes: Vec::new(),
            profiles: vec![(profile.clone(), Class::N20), (profile.clone(), Class::N22)],
            planning: tree::Planning::REFERENCE,
        };
        let own = deployment.record();
        let rerouted = tree::JobRecord {
            routing: vec![(profile.clone(), Class::N22), (profile, Class::N20)],
            ..own.clone()
        };
        let restored = tree::JobRecord {
            planning: tree::Planning::Pinned { max_children: 1 },
            ..own.clone()
        };
        let refused = |reason| FinalError::Tree(tree::TreeError::Record(reason));
        for (record, reason) in [
            (&rerouted, tree::RecordError::Routing),
            (&restored, tree::RecordError::Planning),
        ] {
            assert_eq!(
                preflight(0, 0, &deployment, record),
                Err(refused(reason)),
                "{reason}"
            );
            assert_eq!(
                prove_final_as(&[], &[], &deployment, record).err(),
                Some(refused(reason))
            );
        }
        assert_eq!(preflight(0, 0, &deployment, &own), Ok(()));
        assert_eq!(
            prove_final_as(&[], &[], &deployment, &own).err(),
            Some(FinalError::Tree(tree::TreeError::NoBlock))
        );
    }
}
