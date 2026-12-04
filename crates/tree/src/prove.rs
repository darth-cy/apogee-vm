//! The tree proved on one machine (`docs/spec/orchestration.md` §4): its
//! options, what its jobs report, the final proof it ends in and why it may
//! not.
//!
//! **The fixed statement order's tree is superseded.** Its leaves verified
//! batches opened under the shapes of their classes' menus, and the block
//! prover now opens runs of `K` in the execution's order, as they stand
//! (`docs/spec/proof.md` §5.1), which no such leaf verifies; its planning and
//! pricing were cut by those shapes. The K-shard stages 3–5 replace it with
//! the generic batch opening, the closing split across nodes and the two
//! stages of slots (`docs/spec/orchestration.md` §4); until then [`prove`]
//! refuses every workload, [`TreeError::Superseded`], after checking its
//! record.

use std::fmt;
use std::path::Path;
use std::time::Instant;

use emulator::GuestIo;
use prover::{ProverError, ProverSetup};
use recursion::class::Class;
use recursion::ProveError;
use verifier::proof_archive::{write_final, FinalPaths};
use verifier_core::{
    BatchShape, BlockClaim, BlockProof, ProgramIdentity, PublicInputs, VerifyError, VerifyingKey,
};

use crate::job::{Job, JobId};
use crate::node::NodeSetup;
use crate::schedule::ScheduleError;
use crate::{JobRecord, RecordError};

/// The memory a machine whose memory does not read is taken to have.
pub const UNREAD_MEMORY: u64 = 64 << 30;

/// The worker's limits (`docs/spec/orchestration.md` §4, "Resources"): the
/// machine's, or a test's. The deployment's policy comes apart, in the job's
/// record ([`JobRecord`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    /// `k_max`, the most shards a job works at once: every job's under
    /// `Planning::Eager`; under `Planning::Pinned` each job's bound, below
    /// which it runs at the most its promise holds. At least 1.
    pub max_in_flight: usize,
    /// The machine's memory, in bytes: the scheduler's budget under `Eager`,
    /// and under `Pinned` its usable part, `prover::usable_memory`.
    pub memory: u64,
    /// Its cores.
    pub cores: usize,
    /// `with_shape`'s fan-in, where the eager policy's tree is fixed
    /// (`docs/spec/orchestration.md` §6). `Pinned` does not read it: its
    /// tree is its record's.
    pub shape: Option<usize>,
}

impl Options {
    /// This machine's: `prover::machine_memory` ([`UNREAD_MEMORY`] where it
    /// does not read) and `prover::machine_cores`, at
    /// `prover::DEFAULT_MAX_IN_FLIGHT` and no fixed shape.
    pub fn machine() -> Options {
        Options {
            max_in_flight: prover::DEFAULT_MAX_IN_FLIGHT,
            memory: prover::machine_memory().unwrap_or(UNREAD_MEMORY),
            cores: prover::machine_cores(),
            shape: None,
        }
    }
}

/// What a job took: a measurement, never an input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobReport {
    pub id: JobId,
    pub job: Job,
    /// The memory admission promised it.
    pub memory: u64,
    /// Its promise once its plan set it: a block's to its plan's estimate,
    /// once pass 1 has fixed its statement, lowered (`Scheduler::planned`)
    /// or, under `Planning::Pinned`, grown from the memory not yet promised
    /// (`Scheduler::grow`, `docs/spec/orchestration.md` §4, "A need above the
    /// promise"); under `Planning::Pinned` a node job's to its need at the
    /// shards it runs at, as it starts. `memory` where neither happened.
    pub planned: u64,
    /// The shards it worked at once (`docs/spec/orchestration.md` §4): a
    /// block's in pass 1 and in pass 2, pass 2's 0 until its plan; a node
    /// job's in both; none for `Final` and for a job refused as it started.
    pub in_flight: [usize; 2],
    /// A block's held floor and the held cap its pass 2 ran under, in bytes,
    /// `[floor, cap]`, from its plan under `Planning::Pinned`
    /// (`docs/spec/orchestration.md` §4); `None` for any other job, and
    /// under `Planning::Eager`, which caps nothing.
    pub held: Option<[u64; 2]>,
    /// A block's claims its held cap held back, the prover's
    /// `StreamingReport::held_waits` (`docs/spec/streaming.md` §2, "The held
    /// cap"); 0 for any other job, and for a block that ended without its
    /// proof.
    pub held_waits: u64,
    /// Its wall clock, in nanoseconds from [`FinalProof::begun`],
    /// `tree::prove`'s entry: its start; when its promise became `planned`,
    /// a block's at its plan, a node job's at its start, and its start where
    /// that never happened; and its end. Its promise was `memory` before
    /// `planned_ns` and `planned` from then.
    pub start_ns: u64,
    pub planned_ns: u64,
    pub end_ns: u64,
    /// Whether this attempt of a block ended requeued
    /// (`docs/spec/orchestration.md` §4, "A need above the promise"): ready
    /// again, its next attempt the next report of its id.
    pub requeued: bool,
}

/// A batch of a block's plan (`docs/spec/orchestration.md` §4, "The plan"):
/// its statement positions and the shape and mask it is opened under, as
/// `ProverSetup::statement_batches` plans it, and the class of its leaf, its
/// shape's route's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutedBatch {
    /// `[a, b)`.
    pub range: [u32; 2],
    /// Its shape and mask (`docs/spec/proof.md` §5.3): a batch cut by its
    /// block's routes always has one.
    pub shape: Option<BatchShape>,
    /// The class of the route that names its shape; `None` where none does,
    /// which only a cut not kept makes, and its event is refused
    /// (`TreeError::Shape`).
    pub class: Option<Class>,
}

/// A final proof (`docs/spec/proof.md` §10.4), as a tree ends: the top
/// node's key and block, the claims its journal lists, the record it was
/// proved under, each block's plan, and what each job took.
///
/// It carries no admitted list to be verified under. The list its prover
/// ran under is recorded in its top's public input, a `NodeInput`, which is
/// the prover's claim: whoever accepts the proof holds its own list
/// ([`FinalProof::verify`]). Its record's list is the same claim, kept for a
/// retry of the job, never for verifying it.
#[derive(Clone, Debug)]
pub struct FinalProof {
    pub vk: VerifyingKey,
    pub block: BlockProof,
    pub claims: Vec<BlockClaim>,
    /// The job's record (`docs/spec/orchestration.md` §4): the admitted list
    /// and the planning policy it was proved under.
    pub record: JobRecord,
    /// Each block's plan, in submission order: its batches, each with its
    /// leaf's class.
    pub plans: Vec<Vec<RoutedBatch>>,
    /// Each job's wall clock, memory, shards in flight and layer
    /// (`Job::layer`), in the order they started; a requeued block's each
    /// attempt.
    pub report: Vec<JobReport>,
    /// The instant its report's times count from, `tree::prove`'s entry
    /// (`JobReport::start_ns`): the clock a caller reads its own samples
    /// against.
    pub begun: Instant,
}

impl FinalProof {
    /// Its statement, the top block's own.
    pub fn public(&self) -> &PublicInputs {
        self.block.statement()
    }

    /// `verify_final` under `admitted`, the caller's trusted identities: its
    /// deployment's admitted list, from a channel the prover does not
    /// control, as the `verifier` CLI's `<admitted>` file is
    /// (`docs/spec/orchestration.md` §4, `docs/tools.md` §6). F1 holds the
    /// top key's identity to it and F2 the top's public input, so a proof of
    /// a program outside the caller's list is refused. Never pass the list
    /// the proof's own public input records: that is the prover's claim, and
    /// checks nothing.
    pub fn verify(&self, admitted: &[ProgramIdentity]) -> Result<Vec<BlockClaim>, VerifyError> {
        verifier::verify_final(
            admitted,
            &self.vk,
            &self.block,
            self.public(),
            self.claims.iter().copied().map(Ok),
        )?;
        Ok(self.claims.clone())
    }

    /// Its four files under `dir` (`verifier::proof_archive::write_final`).
    pub fn write(&self, dir: &Path, stem: &str) -> Result<FinalPaths, String> {
        write_final(
            dir,
            stem,
            &self.vk,
            &self.block,
            self.claims.iter().copied(),
        )
    }
}

/// Why no final proof (`docs/spec/orchestration.md` §4, "Failure"): a
/// record refused, the earliest failing job in submission order, or a tree
/// that cannot form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeError {
    /// The job's record does not hold in its nodes' deployment, for the
    /// reason it names (`docs/spec/orchestration.md` §4, "The job's
    /// record"): another admitted list or routing, the job begun in another
    /// deployment, or a planning policy that forms no tree. Refused before
    /// anything else.
    Record(RecordError),
    /// No block, or setups and inputs not one a block.
    NoBlock,
    /// The `block`-th block has no route (`docs/spec/orchestration.md` §4):
    /// no profile of the deployment serves its config, or, under
    /// `Planning::Eager`, none whose leaf class this machine affords. An
    /// unsupported workload.
    NoLeaf {
        block: usize,
    },
    Block {
        block: usize,
        error: ProverError,
    },
    /// Batch `batch` of the `block`-th block opened other than the block's
    /// plan recorded it — another batch count or another range or shape at
    /// its index — or under a shape none of the block's routes names: the
    /// plan is made with the cut the prover opens by, so only a cut not kept
    /// makes one.
    Shape {
        block: usize,
        batch: usize,
    },
    /// Job `job` does not fit this worker even idle at one shard in flight
    /// (`docs/spec/orchestration.md` §4, "Capacity and unsupported"): it
    /// needs `required` bytes there — before a block's pass 1, its smallest
    /// opening, the least any plan of it needs — and the worker's budget is
    /// `available`. Not an unsupported workload: the caller may retry the
    /// job, under its record, on a larger worker.
    Capacity {
        job: JobId,
        required: u64,
        available: u64,
    },
    /// Block job `job` needed more than its promise after it was requeued
    /// once (`docs/spec/orchestration.md` §4, "A need above the promise"):
    /// its readmission promised it the most its plan comes to, or the whole
    /// budget, which holds its price at one shard, and its pass 1 fixes the
    /// same plan, so this is the tree's own error, never a worker too small.
    Requeue {
        job: JobId,
    },
    Node {
        job: JobId,
        error: ProveError,
    },
    Final(VerifyError),
    /// A job panicked.
    Panic {
        job: JobId,
    },
    /// Nothing runs and nothing can start: no class a join may be of, under
    /// `Planning::Eager` an affordable one, holds a join of two of the proofs
    /// left.
    Stuck,
    /// The scheduler refuses to form the tree (`docs/spec/orchestration.md`
    /// §3.1, §6).
    Schedule(ScheduleError),
    /// The fixed statement order's tree is superseded (the module's notes):
    /// its leaves verify batches under their classes' shapes, and blocks are
    /// opened in runs of `K` as they stand. The K-shard stages 3–5 replace
    /// it; until then no workload is proved to a final proof.
    Superseded,
}

impl fmt::Display for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            TreeError::Record(reason) => write!(f, "{reason}"),
            TreeError::NoBlock => write!(f, "no block, or not one setup and one input a block"),
            TreeError::NoLeaf { block } => write!(
                f,
                "block {block}: no profile of its config, or none of an affordable leaf class"
            ),
            TreeError::Block { block, error } => write!(f, "block {block}: {error:?}"),
            TreeError::Shape { block, batch } => write!(
                f,
                "block {block}: batch {batch} opened other than its plan, or under a shape none \
                 of its routes names"
            ),
            TreeError::Capacity {
                job,
                required,
                available,
            } => {
                let capacity = ProverError::Capacity {
                    required: *required,
                    available: *available,
                };
                write!(f, "job {}: {capacity}", job.0)
            }
            TreeError::Requeue { job } => write!(
                f,
                "job {}: its plan needs more than its promise after a requeue: the tree's own error",
                job.0
            ),
            TreeError::Node { job, error } => write!(f, "node job {}: {error}", job.0),
            TreeError::Final(e) => write!(f, "the top proof is refused: {e}"),
            TreeError::Panic { job } => write!(f, "job {} panicked", job.0),
            TreeError::Stuck => write!(f, "no class a join may be of joins the proofs left"),
            TreeError::Schedule(e) => write!(f, "the tree cannot form: {e}"),
            TreeError::Superseded => write!(
                f,
                "the fixed statement order's tree is superseded: its leaves verify no run of K \
                 (K-shard stages 3 to 5 replace it)"
            ),
        }
    }
}

impl std::error::Error for TreeError {}

/// Prove `blocks` to one final proof under `record` (`docs/spec/orchestration.md`
/// §4): its record checked first, `TreeError::Record`, and a workload of no
/// block refused, `TreeError::NoBlock`; then, the fixed statement order's
/// tree being superseded, [`TreeError::Superseded`] (the module's notes).
pub fn prove(
    nodes: &NodeSetup,
    blocks: &[(&ProverSetup, &GuestIo)],
    record: &JobRecord,
    options: &Options,
) -> Result<FinalProof, TreeError> {
    let _ = options;
    record
        .check(&nodes.admitted, &nodes.profiles)
        .map_err(TreeError::Record)?;
    if blocks.is_empty() {
        return Err(TreeError::NoBlock);
    }
    Err(TreeError::Superseded)
}
