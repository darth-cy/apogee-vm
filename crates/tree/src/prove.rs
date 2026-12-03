//! The tree proved on one machine (`docs/spec/orchestration.md` §4): the
//! [`Scheduler`] driven by real jobs, under the planning policy of the
//! job's record. Each admitted job runs on a thread of its own, sharing
//! rayon's pool with the others: a block by `prove_block_streaming_planned`
//! at layer 0, its plan made once pass 1 has fixed its statement and its
//! batches handed back as they open; a node by [`NodeSetup::prove`];
//! `Final` by `verify_final`. The loop here decides how many shards each job
//! works at once as it starts, applies what the jobs report, keeps their
//! proofs and the blocks' plans, builds each job's items, and asks the
//! scheduler what to start next.

use std::collections::HashMap;
use std::fmt;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

use constants::memory::{READ_ROOT, WRITE_ROOT};
use emulator::GuestIo;
use field::Fp2;
use prover::{BatchCut, BatchReady, Pass1, Pass2, PlannedBatch, ProverError, ProverSetup};
use recursion::class::{class_of, Class};
use recursion::native::Item;
use recursion::node::Sink;
use recursion::{NodeProof, PlanError, ProveError};
use transcript::Digest;
use verifier::proof_archive::{write_final, FinalPaths};
use verifier_core::{
    record_chain, BatchShape, BlockClaim, BlockProof, Kind, ProgramIdentity, PublicInputs,
    VerifyError, VerifyingKey, ZERO_DIGEST,
};

use crate::job::{Closing, Job, JobId, Leaf, Unit};
use crate::node::{fan_in, NodeSetup, Route, BYTES_PER_ENTRY};
use crate::schedule::{ClassPolicy, Fit, Policy, ScheduleError, Scheduler, Started};
use crate::{JobRecord, Planning, RecordError};

/// The memory a machine whose memory does not read is taken to have: about
/// what the prover's default cut asks of one, `prover::DEFAULT_BATCH_BUDGET`
/// entries at [`BYTES_PER_ENTRY`] and its in-flight window.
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
    /// Its cores, which the eager cut reads and the pinned one does not.
    pub cores: usize,
    /// A cut in place of the policy's base under each block's shapes, the
    /// machine's (`Eager`) or `BatchCut::WHOLE` (`Pinned`): a test's way to
    /// a block of several batches.
    pub cut: Option<BatchCut>,
    /// `with_shape`'s fan-in, where the eager policy's tree is fixed
    /// (`docs/spec/orchestration.md` §6). `Pinned` does not read it: its
    /// tree is its record's.
    pub shape: Option<usize>,
}

impl Options {
    /// This machine's: `prover::machine_memory` ([`UNREAD_MEMORY`] where it
    /// does not read) and `prover::machine_cores`, at
    /// `prover::DEFAULT_MAX_IN_FLIGHT`, no cut and no fixed shape.
    pub fn machine() -> Options {
        Options {
            max_in_flight: prover::DEFAULT_MAX_IN_FLIGHT,
            memory: prover::machine_memory().unwrap_or(UNREAD_MEMORY),
            cores: prover::machine_cores(),
            cut: None,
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
    /// Its promise once lowered, at most `memory` (`Scheduler::planned`): a
    /// block's to its plan's estimate, once pass 1 has fixed its statement;
    /// under `Planning::Pinned` a node job's to its need at the shards it
    /// runs at, as it starts.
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
    /// Its wall clock, from the run's start, in nanoseconds.
    pub start_ns: u64,
    pub end_ns: u64,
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
    /// (`Job::layer`), in the order they started.
    pub report: Vec<JobReport>,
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
        verifier::verify_final(admitted, &self.vk, &self.block, self.public(), &self.claims)
    }

    /// Its four files under `dir` (`verifier::proof_archive::write_final`).
    pub fn write(&self, dir: &Path, stem: &str) -> Result<FinalPaths, String> {
        write_final(dir, stem, &self.vk, &self.block, &self.claims)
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
            TreeError::Node { job, error } => write!(f, "node job {}: {error}", job.0),
            TreeError::Final(e) => write!(f, "the top proof is refused: {e}"),
            TreeError::Panic { job } => write!(f, "job {} panicked", job.0),
            TreeError::Stuck => write!(f, "no class a join may be of joins the proofs left"),
            TreeError::Schedule(e) => write!(f, "the tree cannot form: {e}"),
        }
    }
}

impl std::error::Error for TreeError {}

/// What a job reports, and when it ended. Each moves once, from its job's
/// thread to the loop, so its size is not boxed away.
#[allow(clippy::large_enum_variant)]
enum Event {
    Batch(usize, Box<BatchReady>),
    /// The `usize`-th block's plan once pass 1 has fixed its statement
    /// ([`BlockPlan`]), pushed before any of its batches opens: recorded,
    /// and its estimate what its promise is lowered to.
    Planned(JobId, usize, BlockPlan),
    Block(JobId, usize, Result<BlockProof, ProverError>),
    Node(JobId, Result<NodeProof, ProveError>),
    Final(JobId, Result<Vec<BlockClaim>, VerifyError>),
    Panic(JobId),
}

/// The jobs' events, and the loop's wake-up: one lock, held only to push or
/// to take them.
struct Inbox {
    events: Mutex<Vec<(Event, Instant)>>,
    wake: Condvar,
}

impl Inbox {
    fn push(&self, event: Event) {
        let mut events = self.events.lock().unwrap_or_else(|e| e.into_inner());
        events.push((event, Instant::now()));
        self.wake.notify_one();
    }

    /// The events so far, waiting for one if there is none.
    fn take(&self) -> Vec<(Event, Instant)> {
        let mut events = self.events.lock().unwrap_or_else(|e| e.into_inner());
        while events.is_empty() {
            events = self.wake.wait(events).unwrap_or_else(|e| e.into_inner());
        }
        std::mem::take(&mut *events)
    }
}

/// The proofs the jobs made, as the loop keeps them: each only until the
/// last job that reads it has started (`docs/spec/orchestration.md` §4,
/// "What the loop keeps"), since admission promises a job's memory only
/// while it runs. A started job holds what it reads itself.
struct Store<'s> {
    nodes: &'s NodeSetup,
    blocks: &'s [(&'s ProverSetup, &'s GuestIo)],
    /// A block of several batches' batches, each from its event until its
    /// leaf starts. A block of one batch keeps none: its leaf is the
    /// block's (E2).
    batches: Vec<Vec<Option<Arc<BatchReady>>>>,
    /// A block of several batches' shard roots by statement position, read
    /// and write, from its batches' shard proofs as they open: what the
    /// chain `h_a` of a later batch's leaf reads, until its last leaf
    /// starts.
    roots: Vec<Vec<[Fp2; 2]>>,
    /// A block of several batches' batches whose leaf has not started.
    unled: Vec<usize>,
    /// A block of one batch's proof, from its end until its leaf starts.
    proofs: Vec<Option<Arc<BlockProof>>>,
    /// A block of several batches' statement, every shard's roots gathered,
    /// from its end until the join closing it starts: all of its proof that
    /// a closing reads (E3), its key being its setup's.
    statements: Vec<Option<Arc<PublicInputs>>>,
    /// Each node proof, from its end until the join taking it starts (E4);
    /// the top's until the final proof is made (E5).
    node_proofs: HashMap<JobId, (Class, Arc<NodeProof>)>,
}

/// A job's items' data, owned, for its thread.
enum Inputs<'s> {
    Batch {
        ready: Arc<BatchReady>,
        chain_a: Digest,
    },
    Blocks(Vec<(&'s VerifyingKey, Arc<BlockProof>)>),
    Join {
        /// Each child: its class's key, its proof, its segments' sink.
        children: Vec<(&'s VerifyingKey, Arc<NodeProof>, Vec<Sink>)>,
        /// Each block closed, by its first child, with its key and
        /// statement, and after which child it closes.
        opens: Vec<(usize, &'s VerifyingKey, Arc<PublicInputs>)>,
        closes: Vec<usize>,
    },
}

impl Inputs<'_> {
    /// The node's items (`docs/spec/orchestration.md` §3.1): a batch, blocks
    /// whole, or the children in order, each closing's `Open` before its
    /// first and `Close` after its last.
    fn items(&self) -> Vec<Item<'_>> {
        match self {
            Inputs::Batch { ready, chain_a } => vec![Item::Batch {
                vk: &ready.vk,
                public: &ready.statement,
                glob: ready.glob,
                chain_a: *chain_a,
                shards: &ready.shards,
                batch: &ready.opening,
                sink: None,
            }],
            Inputs::Blocks(blocks) => blocks
                .iter()
                .map(|(vk, block)| Item::Block { vk, block })
                .collect(),
            Inputs::Join {
                children,
                opens,
                closes,
            } => {
                let mut items = Vec::new();
                for (t, (vk, child, sinks)) in children.iter().enumerate() {
                    for (_, vk, public) in opens.iter().filter(|o| o.0 == t) {
                        items.push(Item::Open { vk, public });
                    }
                    items.push(Item::Child {
                        vk,
                        block: &child.block,
                        lists: &child.lists,
                        sinks: Some(sinks),
                    });
                    if closes.contains(&t) {
                        items.push(Item::Close);
                    }
                }
                items
            }
        }
    }
}

/// `h_a` of `ready`'s batch (`docs/spec/proof.md` §10.1): the record chain
/// over every position below its start, `roots` its block's shard roots by
/// position, those below it from the shard proofs of the batches before it.
fn chain_at(ready: &BatchReady, roots: &[[Fp2; 2]]) -> Digest {
    let a = ready.opening.start as usize;
    if a == 0 {
        return ZERO_DIGEST;
    }
    let mut public = (*ready.statement).clone();
    let mut below = vec![[Fp2::ZERO; 2]; public.memory_commitments.len()];
    below[..a].copy_from_slice(&roots[..a]);
    public.memory_roots = below;
    record_chain(&ready.vk, &public)[a]
}

impl<'s> Store<'s> {
    fn vk(&self, class: Class) -> &'s VerifyingKey {
        let nodes: &'s NodeSetup = self.nodes;
        nodes.get(class).expect("a class of the deployment").vk()
    }

    /// Batch `ready` of the `b`-th block opened: kept, and its shards' roots
    /// with it, if the block has several batches; a block of one batch's is
    /// dropped, its leaf being the block's.
    fn opened(&mut self, b: usize, ready: BatchReady) {
        let (k, n) = (ready.batch, ready.batches);
        self.batches[b].resize(n, None);
        if n < 2 {
            return;
        }
        if self.roots[b].is_empty() {
            let positions = ready.statement.memory_commitments.len();
            self.roots[b] = vec![[Fp2::ZERO; 2]; positions];
            self.unled[b] = n;
        }
        let start = ready.opening.start as usize;
        for (i, shard) in ready.shards.iter().enumerate() {
            self.roots[b][start + i] = [shard.outputs[READ_ROOT], shard.outputs[WRITE_ROOT]];
        }
        self.batches[b][k] = Some(Arc::new(ready));
    }

    /// The `b`-th block's proof, at its end: a block of one batch's kept for
    /// its leaf; of a block of several, only its statement, for the join
    /// closing it, the rest dropped.
    fn ended(&mut self, b: usize, block: BlockProof) {
        if self.batches[b].len() < 2 {
            self.proofs[b] = Some(Arc::new(block));
        } else {
            self.statements[b] = Some(Arc::new(block.statement));
        }
    }

    fn leaf(&self, leaf: &Leaf) -> Inputs<'s> {
        match leaf {
            Leaf::Batch(u) => {
                let ready = self.batches[u.block][u.batch]
                    .clone()
                    .expect("an opened batch");
                let chain_a = chain_at(&ready, &self.roots[u.block]);
                Inputs::Batch { ready, chain_a }
            }
            Leaf::Blocks(bs) => Inputs::Blocks(
                bs.iter()
                    .map(|&b| {
                        let proof = self.proofs[b].clone().expect("an ended block");
                        let setup: &'s ProverSetup = self.blocks[b].0;
                        (&setup.vk, proof)
                    })
                    .collect(),
            ),
        }
    }

    fn join(&self, children: &[JobId], closes: &[Closing]) -> Inputs<'s> {
        let children = children
            .iter()
            .enumerate()
            .map(|(t, id)| {
                let (class, proof) = self.node_proofs[id].clone();
                let closing = closes.iter().any(|c| (c.first..=c.last).contains(&t));
                let sink = if closing { Sink::Ctx(1) } else { Sink::Segs };
                let sinks = vec![sink; proof.lists.segments.len()];
                (self.vk(class), proof, sinks)
            })
            .collect();
        let opens = closes
            .iter()
            .map(|c| {
                let statement = self.statements[c.block]
                    .clone()
                    .expect("an ended block's statement");
                let setup: &'s ProverSetup = self.blocks[c.block].0;
                (c.first, &setup.vk, statement)
            })
            .collect();
        Inputs::Join {
            children,
            opens,
            closes: closes.iter().map(|c| c.last).collect(),
        }
    }

    /// A leaf's inputs, taken as it starts, and the store's own copies
    /// dropped, the leaf being the last to read them: its batch, and its
    /// block's roots once it is the block's last leaf; or its blocks'
    /// proofs.
    fn take_leaf(&mut self, leaf: &Leaf) -> Inputs<'s> {
        let inputs = self.leaf(leaf);
        match leaf {
            Leaf::Batch(u) => {
                self.batches[u.block][u.batch] = None;
                self.unled[u.block] -= 1;
                if self.unled[u.block] == 0 {
                    self.roots[u.block] = Vec::new();
                }
            }
            Leaf::Blocks(bs) => bs.iter().for_each(|&b| self.proofs[b] = None),
        }
        inputs
    }

    /// A join's inputs, taken as it starts, and the store's own copies
    /// dropped, the join being the last to read them: its children's
    /// proofs, and the statements of the blocks it closes.
    fn take_join(&mut self, children: &[JobId], closes: &[Closing]) -> Inputs<'s> {
        let inputs = self.join(children, closes);
        for id in children {
            self.node_proofs.remove(id);
        }
        for c in closes {
            self.statements[c.block] = None;
        }
        inputs
    }
}

/// A candidate's key, for the capacity's memo.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    Leaf(Class, Vec<usize>),
    Join(Class, u32, Vec<JobId>, Vec<Closing>),
}

/// The capacity of a class over real items (`docs/spec/orchestration.md`
/// §1.4): `recursion::cost`'s `Cost::fits`, each candidate's native run
/// once. A class whose table lacks a call's program does not hold it; a
/// refusal of the items is the job's to meet, when its plan refuses them.
struct Capacity<'a, 's> {
    store: &'a Store<'s>,
    memo: &'a mut HashMap<Key, bool>,
}

impl Capacity<'_, '_> {
    fn holds<'i>(
        &mut self,
        key: Key,
        class: Class,
        layer: u32,
        inputs: impl FnOnce() -> Inputs<'i>,
    ) -> bool {
        if let Some(&fits) = self.memo.get(&key) {
            return fits;
        }
        let node = self
            .store
            .nodes
            .get(class)
            .expect("a class of the deployment");
        let inputs = inputs();
        let fits =
            match recursion::cost(&node.table, &self.store.nodes.input(layer), &inputs.items()) {
                Ok(cost) => cost.fits(),
                Err(PlanError::NoProgram(_)) => false,
                Err(_) => true,
            };
        self.memo.insert(key, fits);
        fits
    }
}

impl Fit for Capacity<'_, '_> {
    fn leaf(&mut self, class: Class, leaf: &Leaf) -> bool {
        let key = match leaf {
            Leaf::Blocks(bs) => Key::Leaf(class, bs.clone()),
            Leaf::Batch(_) => return true,
        };
        let store = self.store;
        self.holds(key, class, 1, || store.leaf(leaf))
    }

    fn join(&mut self, class: Class, layer: u32, children: &[JobId], closes: &[Closing]) -> bool {
        let key = Key::Join(class, layer, children.to_vec(), closes.to_vec());
        let store = self.store;
        self.holds(key, class, layer, || store.join(children, closes))
    }
}

/// The policy of `nodes` under `planning` on a worker of `options`
/// (`docs/spec/orchestration.md` §4): its budget, the machine's memory under
/// `Eager` and its usable part, `prover::usable_memory`, under `Pinned`; and
/// each class's node job's memory at `options.max_in_flight`, and its
/// fan-in.
pub fn policy(nodes: &NodeSetup, planning: Planning, options: &Options) -> Policy {
    Policy {
        memory: budget(planning, options),
        classes: nodes
            .classes
            .iter()
            .map(|n| ClassPolicy {
                class: n.class(),
                memory: nodes
                    .memory(n.class(), options.max_in_flight)
                    .expect("a deployed class"),
                fan_in: fan_in(&n.table),
            })
            .collect(),
    }
}

/// What the scheduler promises its jobs on a worker of `options` under
/// `planning` (`docs/spec/orchestration.md` §4, "Resources").
fn budget(planning: Planning, options: &Options) -> u64 {
    match planning {
        Planning::Eager => options.memory,
        Planning::Pinned { .. } => prover::usable_memory(options.memory),
    }
}

/// `k` shards of each of `setup`'s program's families: the statement a
/// window bound is taken over before pass 1 has fixed the real one.
fn bound_counts(setup: &ProverSetup, k: usize) -> Vec<u32> {
    let families = setup.vk.config.families.len();
    vec![u32::try_from(k).unwrap_or(u32::MAX); families]
}

/// A bound on a block's in-flight window before pass 1 has fixed its
/// statement (`docs/spec/orchestration.md` §4): `max_in_flight` shards of
/// each of its program's families, `ProverSetup::window_bytes` at those
/// counts. Admission's alone: the cut is made at the statement's own window.
fn window_bound(setup: &ProverSetup, max_in_flight: usize) -> u64 {
    setup.window_bytes(&bound_counts(setup, max_in_flight), max_in_flight)
}

/// Pass 1's bound on a block's in-flight window at `k` shards in flight,
/// before it has fixed the statement (`docs/spec/orchestration.md` §4,
/// "Admission under `Pinned`"): `ProverSetup::pass1_window_bytes` of `k`
/// shards of each family (`docs/spec/streaming.md` §1).
fn pass1_bound(setup: &ProverSetup, k: usize) -> u64 {
    setup.pass1_window_bytes(&bound_counts(setup, k), k)
}

/// The root class of each route's shape, in the routes' order.
fn route_classes(routes: &[Route]) -> Vec<usize> {
    routes.iter().map(|r| class_of(&r.shape)).collect()
}

/// The bytes a batch's opening of root class `class` costs while it is held
/// and opened: [`BYTES_PER_ENTRY`] an entry.
fn opening(class: usize) -> u64 {
    BYTES_PER_ENTRY.saturating_mul(class as u64)
}

/// The bytes an entry of a batch's root class costs while it is opened under
/// a held cap (`docs/spec/orchestration.md` §4, "Admission under
/// `Pinned`"): the opening's tables, the half of [`BYTES_PER_ENTRY`] that is
/// not the held shards, which the cap prices instead.
const TABLE_BYTES_PER_ENTRY: u64 = BYTES_PER_ENTRY / 2;

/// The tables of a batch's opening of root class `class`:
/// [`TABLE_BYTES_PER_ENTRY`] an entry.
fn tables(class: usize) -> u64 {
    TABLE_BYTES_PER_ENTRY.saturating_mul(class as u64)
}

/// The largest `k ≤ k_max` whose `need(k)` is within `promise`, with that
/// need (`docs/spec/orchestration.md` §4, "Admission under `Pinned`"): the
/// most shards a job works at once in what it was promised. `need` grows
/// with `k`. Where even `k = 1` needs more, the job cannot run on this
/// worker, idle or not: `ProverError::Capacity`, its need at 1 and the
/// promise. `k_max` is at least 1, as at every entry point.
fn concurrency(
    k_max: usize,
    promise: u64,
    need: impl Fn(usize) -> u64,
) -> Result<(usize, u64), ProverError> {
    assert!(k_max >= 1, "max_in_flight must be at least 1");
    (1..=k_max)
        .rev()
        .map(|k| (k, need(k)))
        .find(|&(_, n)| n <= promise)
        .ok_or_else(|| ProverError::Capacity {
            required: need(1),
            available: promise,
        })
}

/// What a pinned block is submitted at (`docs/spec/orchestration.md` §4,
/// "Admission under `Pinned`"): `bound`, its window's at `k_max`
/// ([`window_bound`]), and the opening of the largest of its routes' root
/// classes `classes`. The most its plan can come to at any `k ≤ k_max`: a
/// batch is opened under one of the routes' shapes, and `k` shards of the
/// statement hold no more than `k` of the costliest family's.
fn pinned_reserve(classes: &[usize], bound: u64) -> u64 {
    let largest = classes.iter().copied().max().unwrap_or(0);
    bound.saturating_add(opening(largest))
}

/// A pinned block as it starts (`docs/spec/orchestration.md` §4, "Admission
/// under `Pinned`"), promised `promise`, its routes of root classes
/// `classes`: refused where the smallest class's opening alone exceeds the
/// promise, since no plan of it fits, `ProverError::Capacity` naming that
/// opening; otherwise pass 1's shards in flight, the largest `k ≤ k_max`
/// whose bound `pass1(k)` ([`pass1_bound`]) fits the promise — `k_max`
/// wherever the whole estimate was promised — or `Capacity`.
fn pinned_pass1(
    classes: &[usize],
    k_max: usize,
    promise: u64,
    pass1: impl Fn(usize) -> u64,
) -> Result<usize, ProverError> {
    let least = opening(classes.iter().copied().min().unwrap_or(0));
    if least > promise {
        return Err(ProverError::Capacity {
            required: least,
            available: promise,
        });
    }
    concurrency(k_max, promise, pass1).map(|(k, _)| k)
}

/// A block's plan for pass 2, made once pass 1 has fixed its statement
/// (`docs/spec/orchestration.md` §4, "The plan"): the cut its shards are
/// opened in, its batches each with its leaf's class, the shards pass 2
/// works at once, under `Pinned` its held floor and cap, `[floor, cap]`, and
/// the block's estimate there, which its promise falls to.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BlockPlan {
    cut: BatchCut,
    batches: Vec<RoutedBatch>,
    in_flight: usize,
    held: Option<[u64; 2]>,
    memory: u64,
}

/// What pricing a pinned block's pass 2 reads of its statement, once pass 1
/// has fixed it (`docs/spec/orchestration.md` §4, "Admission under
/// `Pinned`"): at `k` shards in flight, its in-flight window beside a held
/// cap (`ProverSetup::window_beside_held`) and the `k` largest held bounds
/// (`ProverSetup::held_window`); and over its batches' ranges, the held
/// floor with `b` batches behind (`ProverSetup::held_floor`).
struct Pass2Model<W, H, F> {
    window: W,
    held: H,
    floor: F,
}

/// `batches`, a statement's as the prover plans them under its block's cut,
/// each with its leaf's class: the class of the route that names its shape,
/// the routes each shape once (`docs/spec/orchestration.md` §3.1, §4).
fn routed(batches: Vec<PlannedBatch>, routes: &[Route]) -> Vec<RoutedBatch> {
    batches
        .into_iter()
        .map(|b| {
            let class = b
                .shape
                .as_ref()
                .and_then(|s| routes.iter().find(|r| r.shape == s.kinds))
                .map(|r| r.class);
            RoutedBatch {
                range: b.range,
                shape: b.shape,
                class,
            }
        })
        .collect()
}

/// The pinned plan of a block of routes `routes` on a worker of `options`,
/// promised `promise` (`docs/spec/orchestration.md` §4): the cut
/// `BatchCut::for_leaf` of the routes' shapes over `BatchCut::WHOLE`, or a
/// test's `options.cut`; its batches, `batches` of that cut — the statement's
/// as `ProverSetup::statement_batches` plans them, a `ProverError::Menu`
/// there an unsupported workload — each with its leaf's class; pass 2's
/// shards in flight and its held cap, priced by `model`:
///
/// - `k`, the largest `≤ options.max_in_flight` whose need fits the
///   promise: the window beside the cap at `k`, the largest batch's
///   opening's tables, and the held floor with room for the other `k − 1`
///   shards in flight, the `k − 1` largest held bounds;
/// - the cap, that floor and room and, of what the promise leaves at `k`,
///   up to what the floor one batch behind adds, so that a batch can fill
///   and close while the one before it opens;
/// - the block's estimate, the window, the tables and the cap.
///
/// Where no `k` fits, `ProverError::Capacity`, the need at `k = 1`: the
/// window of one, the tables and the floor. The cut and batches are a
/// function of the routes and the statement: no worker's memory or cores
/// reach them, and its promise moves only the shards in flight and the cap
/// above its floor.
fn pinned_plan(
    routes: &[Route],
    options: &Options,
    promise: u64,
    batches: impl FnOnce(&BatchCut) -> Result<Vec<PlannedBatch>, ProverError>,
    model: Pass2Model<
        impl Fn(usize) -> u64,
        impl Fn(usize) -> u64,
        impl Fn(&[[u32; 2]], usize) -> u64,
    >,
) -> Result<BlockPlan, ProverError> {
    let shapes = routes.iter().map(|r| r.shape.clone()).collect();
    let cut = BatchCut::for_leaf(shapes, options.cut.clone().unwrap_or(BatchCut::WHOLE));
    let batches = routed(batches(&cut)?, routes);
    // A batch cut by a menu always names its shape (`opening_batches`).
    let opened = batches
        .iter()
        .filter_map(|b| b.shape.as_ref())
        .map(|s| tables(class_of(&s.kinds)))
        .max()
        .unwrap_or(0);
    let ranges: Vec<[u32; 2]> = batches.iter().map(|b| b.range).collect();
    let floor = (model.floor)(&ranges, 0);
    let behind = (model.floor)(&ranges, 1).max(floor);
    // The floor, and room for the other shards in flight, which a claim
    // reserves.
    let cap_at = |k: usize| floor.saturating_add((model.held)(k - 1));
    let (in_flight, need) = concurrency(options.max_in_flight, promise, |k| {
        (model.window)(k)
            .saturating_add(opened)
            .saturating_add(cap_at(k))
    })?;
    let slack = (behind - floor).min(promise - need);
    Ok(BlockPlan {
        cut,
        batches,
        in_flight,
        held: Some([floor, cap_at(in_flight) + slack]),
        memory: need + slack,
    })
}

/// The eager plan of a block of routes `routes` on a machine of `options`
/// (`docs/spec/orchestration.md` §4): [`leaf_cut`] at `window`, the
/// statement's `window_bytes` at `options.max_in_flight`, its estimate
/// there; its batches, `batches` of that cut, each with its leaf's class;
/// and pass 2 at `options.max_in_flight`, as pass 1.
fn eager_plan(
    routes: &[Route],
    options: &Options,
    batches: impl FnOnce(&BatchCut) -> Result<Vec<PlannedBatch>, ProverError>,
    window: u64,
) -> Result<BlockPlan, ProverError> {
    let shapes: Vec<Vec<Kind>> = routes.iter().map(|r| r.shape.clone()).collect();
    let (cut, memory) = leaf_cut(&shapes, options, window);
    let batches = routed(batches(&cut)?, routes);
    Ok(BlockPlan {
        cut,
        batches,
        in_flight: options.max_in_flight,
        held: None,
        memory,
    })
}

/// The class of the leaf of batch `batch` of `batches`, opened over `range`
/// under `shape` (`docs/spec/orchestration.md` §4, "The plan"): that of its
/// block's plan's batch at its index, where that batch is the one opened —
/// the plan's batch count, the batch's range and shape — and a route names
/// its shape; `None` otherwise.
fn matched(
    plan: &[RoutedBatch],
    batch: usize,
    batches: usize,
    range: [u32; 2],
    shape: Option<&BatchShape>,
) -> Option<Class> {
    let planned = plan.get(batch)?;
    let same = plan.len() == batches && planned.range == range;
    (same && planned.shape.as_ref() == shape)
        .then_some(planned.class)
        .flatten()
}

/// A job's refusal as the tree reports it (`docs/spec/orchestration.md` §4,
/// "Failure"): a capacity refusal is job `job`'s, which a larger worker may
/// take; any other is the `block`-th block's.
fn refused(job: JobId, block: usize, error: ProverError) -> TreeError {
    match error {
        ProverError::Capacity {
            required,
            available,
        } => TreeError::Capacity {
            job,
            required,
            available,
        },
        error => TreeError::Block { block, error },
    }
}

/// The machine's cut at an in-flight window of `window` bytes
/// (`BatchCut::for_machine`), or `options.cut` where a test gives one.
fn machine_cut(options: &Options, window: u64) -> BatchCut {
    options
        .cut
        .clone()
        .unwrap_or_else(|| BatchCut::for_machine(options.memory, options.cores, window))
}

/// A block's memory estimate at an in-flight window of `window` bytes
/// (`docs/spec/orchestration.md` §4), its routes' shapes of root classes
/// `classes`: the window with [`BYTES_PER_ENTRY`] an entry of the largest
/// class the cut's budget admits there.
fn leaf_estimate(classes: &[usize], options: &Options, window: u64) -> u64 {
    let budget = machine_cut(options, window).budget;
    let largest = classes
        .iter()
        .copied()
        .filter(|&c| c <= budget)
        .max()
        .unwrap_or(0);
    window.saturating_add(BYTES_PER_ENTRY.saturating_mul(largest as u64))
}

/// A block's cut and memory estimate at an in-flight window of `window`
/// bytes (`docs/spec/orchestration.md` §4): `BatchCut::for_leaf` of
/// `shapes`, its routes', over [`machine_cut`] at that window, and
/// [`leaf_estimate`] there. Made once pass 1 has fixed the statement, at its
/// own window, `ProverSetup::window_bytes` of its shard counts: the
/// machine's cut the prover itself would make there. Its estimate is at
/// most what admission reserved ([`leaf_reserve`]) and lowers the promise
/// ([`Scheduler::planned`]).
fn leaf_cut(shapes: &[Vec<Kind>], options: &Options, window: u64) -> (BatchCut, u64) {
    let classes: Vec<usize> = shapes.iter().map(|s| class_of(s)).collect();
    let cut = BatchCut::for_leaf(shapes.to_vec(), machine_cut(options, window));
    (cut, leaf_estimate(&classes, options, window))
}

/// What admission reserves for a block whose in-flight window is at most
/// `bound`, [`window_bound`], before pass 1 has fixed it, its routes'
/// shapes of root classes `classes` (`docs/spec/orchestration.md` §4): the
/// most [`leaf_estimate`] can come to at any window up to the bound. Under
/// the machine's cut a smaller window leaves a larger budget, which may
/// admit a larger shape: the estimate peaks at the bound, or at the largest
/// window that still admits some class (`BatchCut::max_window`), whichever
/// is more. Under a test's cut the budget is fixed, and it peaks at the
/// bound. So the cut pass 1 allows always fits what was reserved, and the
/// promise only falls.
fn leaf_reserve(classes: &[usize], options: &Options, bound: u64) -> u64 {
    let at = |window: u64| leaf_estimate(classes, options, window);
    classes
        .iter()
        .filter(|_| options.cut.is_none())
        .filter_map(|&c| BatchCut::max_window(options.memory, c))
        .filter(|&window| window < bound)
        .map(at)
        .fold(at(bound), u64::max)
}

/// Every block of `blocks`, `(setup, io)` in submission order, proved for
/// recursion and joined to one final proof (`docs/spec/orchestration.md`
/// §2–§4) in `nodes`' deployment, under `record`'s planning policy, on a
/// worker of `options`: the deployment's policy and the worker's limits
/// apart. Under `Planning::Eager` the eager tree, or `with_shape`'s where
/// `options.shape` fixes it, every job at `options.max_in_flight`; under
/// `Planning::Pinned` the pinned tree, its batches and nodes the same on
/// every worker, each job at the most shards in flight its promise holds.
///
/// Refused before anything else where `record` does not hold in the nodes'
/// deployment, its admitted list or its routing not theirs, or its policy
/// forms no tree (`JobRecord::check`, `TreeError::Record`), and before any
/// job where a block has no route; otherwise the earliest failure in submission order
/// once every running job has ended — among them a job this worker cannot
/// run even idle at one shard in flight (`TreeError::Capacity`), whose
/// promise is released as any job's end releases it — and no partial final
/// proof.
pub fn prove(
    nodes: &NodeSetup,
    blocks: &[(&ProverSetup, &GuestIo)],
    record: &JobRecord,
    options: &Options,
) -> Result<FinalProof, TreeError> {
    record
        .check(&nodes.admitted, &nodes.profiles)
        .map_err(TreeError::Record)?;
    if blocks.is_empty() {
        return Err(TreeError::NoBlock);
    }
    let planning = record.planning;
    let policy = policy(nodes, planning, options);
    // Each block's routes: its cut's menu, each shape with its batches'
    // leaf class, chosen here and recorded in each batch's plan.
    let mut routes: Vec<Vec<Route>> = Vec::with_capacity(blocks.len());
    let mut scheduler = match (planning, options.shape) {
        (Planning::Pinned { max_children }, _) => Scheduler::pinned(policy.clone(), max_children),
        (Planning::Eager, Some(f)) => Scheduler::with_shape(policy.clone(), f),
        (Planning::Eager, None) => Scheduler::new(policy.clone()),
    };
    for (b, (setup, _)) in blocks.iter().enumerate() {
        let routed = nodes.routes(&setup.vk.config, |c| match planning {
            Planning::Eager => policy.affordable(c).is_some(),
            Planning::Pinned { .. } => true,
        });
        if routed.is_empty() {
            return Err(TreeError::NoLeaf { block: b });
        }
        let classes = route_classes(&routed);
        let bound = window_bound(setup, options.max_in_flight);
        routes.push(routed);
        scheduler.submit(match planning {
            Planning::Eager => leaf_reserve(&classes, options, bound),
            Planning::Pinned { .. } => pinned_reserve(&classes, bound),
        });
    }
    scheduler.close();
    let run = Run {
        planning,
        options,
        routes: &routes,
    };

    let inbox = Inbox {
        events: Mutex::new(Vec::new()),
        wake: Condvar::new(),
    };
    let mut store = Store {
        nodes,
        blocks,
        batches: vec![Vec::new(); blocks.len()],
        roots: vec![Vec::new(); blocks.len()],
        unled: vec![0; blocks.len()],
        proofs: vec![None; blocks.len()],
        statements: vec![None; blocks.len()],
        node_proofs: HashMap::new(),
    };
    let mut memo = HashMap::new();
    let begun = Instant::now();
    let ns = |at: Instant| at.saturating_duration_since(begun).as_nanos() as u64;
    let mut report: Vec<JobReport> = Vec::new();
    // Each block's plan, from its `Planned` event, which comes before any
    // of its batches'.
    let mut plans: Vec<Option<Vec<RoutedBatch>>> = vec![None; blocks.len()];
    let mut failed: Option<(Unit, TreeError)> = None;
    let mut verdict: Option<Vec<BlockClaim>> = None;

    std::thread::scope(|scope| {
        let mut events = Vec::new();
        loop {
            for (event, at) in events.drain(..) {
                let id = match event {
                    Event::Batch(b, ready) => {
                        let (k, n) = (ready.batch, ready.batches);
                        // The batch is its block's plan's `k`-th, its range
                        // checked: its leaf's class is the one recorded
                        // there, its shape's route's.
                        let range = [ready.opening.start, ready.opening.end];
                        let shape = ready.opening.shape.as_ref();
                        let class = plans[b]
                            .as_deref()
                            .and_then(|plan| matched(plan, k, n, range, shape));
                        store.opened(b, *ready);
                        match class {
                            Some(class) => scheduler.opened(b, k, n, class),
                            None => earliest(
                                &mut failed,
                                Unit { block: b, batch: k },
                                TreeError::Shape { block: b, batch: k },
                            ),
                        }
                        continue;
                    }
                    Event::Planned(id, b, plan) => {
                        scheduler.planned(id, plan.memory);
                        if let Some(r) = report.iter_mut().find(|r| r.id == id) {
                            r.planned = scheduler.graph().memory(id);
                            r.in_flight[1] = plan.in_flight;
                            r.held = plan.held;
                        }
                        plans[b] = Some(plan.batches);
                        continue;
                    }
                    Event::Block(id, b, Ok(block)) => {
                        store.ended(b, block);
                        id
                    }
                    Event::Block(id, b, Err(error)) => {
                        let at = Unit { block: b, batch: 0 };
                        earliest(&mut failed, at, refused(id, b, error));
                        id
                    }
                    Event::Node(id, Ok(proof)) => {
                        let class = scheduler.graph().job(id).class().expect("a node job");
                        store.node_proofs.insert(id, (class, Arc::new(proof)));
                        id
                    }
                    Event::Node(id, Err(error)) => {
                        let at = first_unit(&scheduler, id);
                        earliest(&mut failed, at, TreeError::Node { job: id, error });
                        id
                    }
                    Event::Final(id, Ok(claims)) => {
                        verdict = Some(claims);
                        id
                    }
                    Event::Final(id, Err(e)) => {
                        earliest(&mut failed, first_unit(&scheduler, id), TreeError::Final(e));
                        id
                    }
                    Event::Panic(id) => {
                        let at = first_unit(&scheduler, id);
                        earliest(&mut failed, at, TreeError::Panic { job: id });
                        id
                    }
                };
                scheduler.done(id);
                if let Some(r) = report.iter_mut().find(|r| r.id == id) {
                    r.end_ns = ns(at);
                }
            }
            if scheduler.finished().is_some() {
                break;
            }
            if failed.is_none() {
                let started = scheduler.start(&mut Capacity {
                    store: &store,
                    memo: &mut memo,
                });
                match started {
                    Ok(started) => {
                        for s in started {
                            let start_ns = ns(Instant::now());
                            // How many shards it works at once, and what its
                            // promise falls to as it starts; or it cannot run
                            // on this worker at all, and ends here, its
                            // promise released.
                            let launched = launch(&run, &store, &s);
                            if let Ok(Launch {
                                memory: Some(memory),
                                ..
                            }) = launched
                            {
                                scheduler.planned(s.id, memory);
                            }
                            let in_flight = match (&launched, &s.job) {
                                (Err(_), _) | (_, Job::Final(_)) => [0, 0],
                                (Ok(l), Job::Block(_)) => [l.in_flight, 0],
                                (Ok(l), _) => [l.in_flight; 2],
                            };
                            report.push(JobReport {
                                id: s.id,
                                job: s.job.clone(),
                                memory: s.memory,
                                planned: scheduler.graph().memory(s.id),
                                in_flight,
                                held: None,
                                start_ns,
                                end_ns: 0,
                            });
                            match launched {
                                Ok(l) => spawn(scope, &inbox, &mut store, &run, s, l.in_flight),
                                Err(error) => {
                                    let at = first_unit(&scheduler, s.id);
                                    earliest(&mut failed, at, refused(s.id, at.block, error));
                                    scheduler.done(s.id);
                                    if let Some(r) = report.last_mut() {
                                        r.end_ns = start_ns;
                                    }
                                }
                            }
                        }
                        if scheduler.running() == 0 {
                            earliest(&mut failed, LAST, TreeError::Stuck);
                        }
                    }
                    // Nothing was admitted: what runs ends, and the run
                    // with it.
                    Err(e) => earliest(&mut failed, LAST, TreeError::Schedule(e)),
                }
            }
            if scheduler.running() == 0 {
                break;
            }
            events = inbox.take();
        }
    });

    if let Some((_, error)) = failed {
        return Err(error);
    }
    let top = scheduler.finished().ok_or(TreeError::Stuck)?;
    let claims = verdict.ok_or(TreeError::Stuck)?;
    let (class, proof) = store.node_proofs.remove(&top).expect("the top proof");
    let proof = Arc::try_unwrap(proof).unwrap_or_else(|p| (*p).clone());
    Ok(FinalProof {
        vk: nodes.get(class).expect("a deployed class").vk().clone(),
        block: proof.block,
        claims,
        record: record.clone(),
        plans: plans.into_iter().map(Option::unwrap_or_default).collect(),
        report,
    })
}

/// What every job of a run reads beside its own inputs: the policy of the
/// job's record, the worker's limits and each block's routes.
struct Run<'r> {
    planning: Planning,
    options: &'r Options,
    routes: &'r [Vec<Route>],
}

/// How a started job runs (`docs/spec/orchestration.md` §4): the shards it
/// works at once — a block's in pass 1, whose pass 2 its plan sets — and
/// what its promise falls to as it starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Launch {
    in_flight: usize,
    memory: Option<u64>,
}

/// How `s` runs under `run`'s policy, its promise `s.memory`
/// (`docs/spec/orchestration.md` §4). Under `Eager` every job at
/// `options.max_in_flight`. Under `Pinned` a block as [`pinned_pass1`]
/// decides, and a node job of class `c` at the largest `k` whose
/// `NodeSetup::memory(c, k)` its promise holds, the promise lowered to
/// that; where none does, `ProverError::Capacity`, and the job does not
/// run. `Final` works no shards.
fn launch(run: &Run, store: &Store, s: &Started) -> Result<Launch, ProverError> {
    let k_max = run.options.max_in_flight;
    let at = |in_flight| Launch {
        in_flight,
        memory: None,
    };
    match (run.planning, &s.job) {
        (_, Job::Final(_)) => Ok(at(0)),
        (Planning::Eager, _) => Ok(at(k_max)),
        (Planning::Pinned { .. }, Job::Block(b)) => {
            let setup = store.blocks[*b].0;
            let classes = route_classes(&run.routes[*b]);
            pinned_pass1(&classes, k_max, s.memory, |k| pass1_bound(setup, k)).map(at)
        }
        (Planning::Pinned { .. }, job) => {
            let class = job.class().expect("a node job");
            let memory = |k| store.nodes.memory(class, k).expect("a deployed class");
            let (in_flight, need) = concurrency(k_max, s.memory, memory)?;
            Ok(Launch {
                in_flight,
                memory: Some(need),
            })
        }
    }
}

/// A unit past every block's: where `Final` and a tree that cannot form
/// fall in submission order.
const LAST: Unit = Unit {
    block: usize::MAX,
    batch: 0,
};

/// Keep `error` if it is the earliest in submission order, at `at`.
fn earliest(failed: &mut Option<(Unit, TreeError)>, at: Unit, error: TreeError) {
    if failed.as_ref().is_none_or(|(u, _)| at < *u) {
        *failed = Some((at, error));
    }
}

/// A job's first unit: a block's own, a node's span's start.
fn first_unit(scheduler: &Scheduler, id: JobId) -> Unit {
    match scheduler.graph().job(id) {
        Job::Block(b) => Unit {
            block: *b,
            batch: 0,
        },
        _ => scheduler.graph().node(id).map_or(LAST, |n| n.span.0),
    }
}

/// Run `work` and report its event, or the job's panic.
fn guarded(inbox: &Inbox, id: JobId, work: impl FnOnce() -> Event) {
    let event = catch_unwind(AssertUnwindSafe(work)).unwrap_or(Event::Panic(id));
    inbox.push(event);
}

/// Start `s` on a thread of `scope` at `in_flight` shards at once
/// ([`launch`]), its inputs taken from `store` now, and what it is the last
/// to read dropped from the store: the job holds its own
/// (`docs/spec/orchestration.md` §4, "What the loop keeps").
fn spawn<'scope, 's: 'scope>(
    scope: &'scope std::thread::Scope<'scope, '_>,
    inbox: &'scope Inbox,
    store: &mut Store<'s>,
    run: &Run,
    s: Started,
    in_flight: usize,
) {
    let (id, nodes, mif) = (s.id, store.nodes, in_flight);
    match s.job {
        Job::Block(b) => {
            let (setup, io) = store.blocks[b];
            let routes = run.routes[b].clone();
            let (planning, options, promise) = (run.planning, run.options.clone(), s.memory);
            scope.spawn(move || {
                guarded(inbox, id, || {
                    // The block's plan, once pass 1 has fixed its statement
                    // (§4, "The plan"): handed to the loop before pass 2
                    // opens any batch, its estimate within the promise and
                    // lowering it; a `Capacity` refuses the block here.
                    let plan = |pass1: &Pass1| {
                        let counts = &pass1.counts;
                        let batches = |cut: &BatchCut| setup.statement_batches(counts, cut);
                        let plan = match planning {
                            Planning::Eager => {
                                let window = setup.window_bytes(counts, options.max_in_flight);
                                eager_plan(&routes, &options, batches, window)
                            }
                            Planning::Pinned { .. } => {
                                let model = Pass2Model {
                                    window: |k| setup.window_beside_held(counts, k),
                                    held: |k| setup.held_window(counts, k),
                                    floor: |ranges: &[[u32; 2]], behind| {
                                        setup.held_floor(pass1, ranges, behind)
                                    },
                                };
                                pinned_plan(&routes, &options, promise, batches, model)
                            }
                        }?;
                        let pass2 = Pass2 {
                            cut: plan.cut.clone(),
                            max_in_flight: plan.in_flight,
                            held: plan.held.map(|[_, cap]| cap),
                        };
                        inbox.push(Event::Planned(id, b, plan));
                        Ok(pass2)
                    };
                    let on_batch = |ready: BatchReady| inbox.push(Event::Batch(b, Box::new(ready)));
                    let result =
                        prover::prove_block_streaming_planned(setup, io, mif, plan, on_batch, 0);
                    Event::Block(id, b, result.map(|(block, _)| block))
                })
            });
        }
        Job::Leaf { class, leaf } => {
            let inputs = store.take_leaf(&leaf);
            scope.spawn(move || {
                guarded(inbox, id, || {
                    Event::Node(id, nodes.prove(class, 1, &inputs.items(), mif))
                })
            });
        }
        Job::Join {
            class,
            layer,
            children,
            closes,
        } => {
            let inputs = store.take_join(&children, &closes);
            scope.spawn(move || {
                guarded(inbox, id, || {
                    Event::Node(id, nodes.prove(class, layer, &inputs.items(), mif))
                })
            });
        }
        Job::Final(top) => {
            // The top stays in the store: the final proof is made of it.
            let (class, proof) = store.node_proofs[&top].clone();
            let vk = store.vk(class);
            scope.spawn(move || {
                guarded(inbox, id, || {
                    // The prover's check of its own tree, under its
                    // deployment's list; a verifier holds its own.
                    let claims = verifier::verify_final(
                        &nodes.admitted,
                        vk,
                        &proof.block,
                        proof.public(),
                        &proof.lists.claims,
                    );
                    Event::Final(id, claims)
                })
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::routes;
    use crate::schedule::Unbounded;
    use crate::Deployment;
    use constants::family;
    use field::Fp;
    use prover::{
        held_floor_of, held_window_of, opening_batches, pass1_window_bytes_of,
        window_beside_held_of, window_bytes_of, FamilyRegistration,
    };
    use verifier_core::{Profile, VmConfig};

    const GIB: u64 = 1 << 30;

    /// The reference block: its config, its families registered, its shard
    /// counts in config order, its leading window shards and its shape, the
    /// reference profile's (`Profile::reference`).
    struct Reference {
        config: VmConfig,
        registered: Vec<FamilyRegistration>,
        counts: Vec<u32>,
        lead: usize,
        shape: Vec<Kind>,
    }

    impl Reference {
        fn new() -> Reference {
            let profile = Profile::reference();
            let mut families: Vec<(u32, u32)> =
                profile.families.iter().map(|&(f, h, _)| (f, h)).collect();
            families.sort_unstable();
            let config = VmConfig {
                families,
                bytecode_size_words: 0,
            };
            let registered = prover::register(&config).expect("every family registers");
            let count = |f: u32| {
                profile
                    .families
                    .iter()
                    .find(|p| p.0 == f)
                    .map_or(0, |p| p.2)
            };
            let counts = config.families.iter().map(|&(f, _)| count(f)).collect();
            let lead = (count(family::INIT_TEARDOWN) + count(family::ZERO_WINDOWS)) as usize;
            let shape = profile.shape().expect("the reference shape");
            Reference {
                config,
                registered,
                counts,
                lead,
                shape,
            }
        }

        /// Admission's bound on the window at `mif` shards in flight
        /// ([`window_bound`]'s counts), and the statement's own window.
        fn windows(&self, mif: usize) -> (u64, u64) {
            let at = |counts: &[u32]| {
                prover::window_bytes_of(&self.registered, &self.config, counts, mif)
            };
            (at(&self.bounds(mif)), at(&self.counts))
        }

        /// `k` shards of each family ([`bound_counts`]).
        fn bounds(&self, k: usize) -> Vec<u32> {
            vec![u32::try_from(k).unwrap(); self.config.families.len()]
        }

        /// The reference statement with `add` shards of `ADD_SUB_LUI_AUIPC`:
        /// its counts in config order, and its shards' kinds in statement
        /// order, its profile's shape (`ProverSetup::statement_kinds`).
        fn with_add(&self, add: u32) -> (Vec<u32>, Vec<Kind>) {
            let mut profile = Profile::reference();
            for f in profile.families.iter_mut() {
                if f.0 == family::ADD_SUB_LUI_AUIPC {
                    f.2 = add;
                }
            }
            let count = |f: u32| {
                profile
                    .families
                    .iter()
                    .find(|p| p.0 == f)
                    .map_or(0, |p| p.2)
            };
            let counts = self
                .config
                .families
                .iter()
                .map(|&(f, _)| count(f))
                .collect();
            (counts, profile.shape().expect("a shape"))
        }

        /// The reference deployment's routes for a block of its config: the
        /// reference shape in `N20`, whatever the worker affords.
        fn routes(&self) -> Vec<Route> {
            routes(&[(Profile::reference(), Class::N20)], &self.config, |_| {
                true
            })
        }

        /// A claim order of the statement of `counts`: its execution's
        /// shards in statement order, then its window shards, as pass 2
        /// claims them after the execution ends.
        fn order(&self, counts: &[u32]) -> Vec<u32> {
            let window = |f: u32| {
                [
                    family::INIT_TEARDOWN,
                    family::ZERO_WINDOWS,
                    family::PUBLIC_INPUT,
                    family::PUBLIC_OUTPUT,
                    family::ADVICE_WINDOWS,
                ]
                .contains(&f)
            };
            let shards = verifier_core::statement_shards(&self.config, counts);
            let at = |w: bool| (0u32..).zip(&shards).filter(move |(_, s)| window(s.0) == w);
            at(false).chain(at(true)).map(|(p, _)| p).collect()
        }

        /// Pass 2's price model over the statement of `counts`, claimed in
        /// [`Reference::order`].
        #[allow(clippy::type_complexity)]
        fn model<'a>(
            &'a self,
            counts: &'a [u32],
        ) -> Pass2Model<
            impl Fn(usize) -> u64 + 'a,
            impl Fn(usize) -> u64 + 'a,
            impl Fn(&[[u32; 2]], usize) -> u64 + 'a,
        > {
            let (families, config) = (&self.registered, &self.config);
            let order = self.order(counts);
            Pass2Model {
                window: move |k| window_beside_held_of(families, config, counts, k),
                held: move |k| held_window_of(families, config, counts, k),
                floor: move |ranges: &[[u32; 2]], behind| {
                    held_floor_of(families, config, counts, &order, ranges, behind)
                },
            }
        }
    }

    /// A machine of `memory` bytes and 18 cores, at `mif` shards in flight.
    fn machine(memory: u64, mif: usize) -> Options {
        Options {
            max_in_flight: mif,
            memory,
            cores: 18,
            cut: None,
            shape: None,
        }
    }

    /// **The reference block is one batch on an idle machine its model fits**
    /// (`docs/spec/orchestration.md` §4): the reference profile's config,
    /// its shape the block's one route, 43 shards at `2^30` entries, 32 GiB
    /// of opening. On 96 GiB at eight shards in flight, admission's bound,
    /// about 124.5 GiB, is past the machine: the block runs alone, the
    /// machine promised. On 64 GiB at two, the bound, about 31.1 GiB, leaves
    /// 24.9 GiB of the usable 56, short of the opening, but any window up to
    /// 24 GiB would admit the shape: admission reserves 56 GiB, which the
    /// idle machine admits. A cut made at either bound refuses the block.
    /// Once pass 1 has fixed the statement, its own window, about 49.4 GiB
    /// at eight and 22.8 GiB at two, admits the shape: one batch of all 43
    /// shards, at an estimate of the window and 32 GiB, 81.4 and 54.8 GiB,
    /// within the promise, which falls to it.
    #[test]
    fn the_reference_block_is_one_batch_on_an_idle_machine_its_model_fits() {
        let r = Reference::new();
        let shapes = [r.shape.clone()];
        let class = class_of(&r.shape) as u64;
        assert_eq!((r.shape.len(), class), (43, 1 << 30));
        for (memory, mif) in [(96 * GIB, 8), (64 * GIB, 2)] {
            let options = machine(memory, mif);
            let (bound, window) = r.windows(mif);
            let (before, at_bound) = leaf_cut(&shapes, &options, bound);
            assert_eq!(at_bound, bound, "no shape within the bound's budget");
            assert!(matches!(
                opening_batches(&r.shape, r.lead, &before),
                Err(ProverError::Menu { .. })
            ));

            let promised = leaf_reserve(&[class as usize], &options, bound).min(memory);
            let (after, estimate) = leaf_cut(&shapes, &options, window);
            let planned = opening_batches(&r.shape, r.lead, &after).expect("the shape fits");
            assert_eq!(PlannedBatch::ranges(&planned), [[0, 43]]);
            assert_eq!(estimate, window + BYTES_PER_ENTRY * class);
            assert!(estimate <= promised, "within the promise");
            let gib = |b: u64| b as f64 / GIB as f64;
            println!(
                "{} GiB, {mif} in flight: bound {:.2}, promised {:.2}, window {:.2}, estimate {:.2}",
                memory / GIB,
                gib(bound),
                gib(promised),
                gib(window),
                gib(estimate)
            );
        }
        let (bound, _) = r.windows(8);
        let reserved = leaf_reserve(&[class as usize], &machine(96 * GIB, 8), bound);
        assert_eq!(reserved, bound, "past the machine: alone");
        let (bound, _) = r.windows(2);
        let reserved = leaf_reserve(&[class as usize], &machine(64 * GIB, 2), bound);
        assert!(bound + BYTES_PER_ENTRY * class > 56 * GIB);
        assert_eq!(
            reserved,
            56 * GIB,
            "the usable memory, at a window of 24 GiB"
        );
    }

    /// **The reserve bounds every estimate pass 1 can give**
    /// (`docs/spec/orchestration.md` §4): on machines of 16 to 256 GiB, at
    /// one to eight shards in flight, for the reference shape alone and
    /// beside a smaller one, the estimate at every window up to admission's
    /// bound — every sixteenth of a GiB, the bound, and each class's largest
    /// window (`BatchCut::max_window`) within it — is at most the reserve,
    /// which one of them reaches. A test's cut, its budget fixed, peaks at
    /// the bound. `leaf_cut`'s estimate is `leaf_estimate`'s.
    #[test]
    fn the_reserve_bounds_every_estimate_pass_1_can_give() {
        let r = Reference::new();
        let small = r.shape[..22].to_vec();
        let (big, little) = (class_of(&r.shape), class_of(&small));
        assert!(little < big);
        for memory in [16, 32, 64, 96, 128, 192, 256] {
            for mif in [1, 2, 4, 8] {
                let (bound, window) = r.windows(mif);
                for classes in [vec![big], vec![little, big]] {
                    let mut options = machine(memory * GIB, mif);
                    let mut windows: Vec<u64> = (0..=bound / (GIB / 16))
                        .map(|k| k * (GIB / 16))
                        .chain([bound])
                        .collect();
                    windows.extend(
                        classes
                            .iter()
                            .filter_map(|&c| BatchCut::max_window(memory * GIB, c))
                            .filter(|&w| w <= bound),
                    );
                    let most = |options: &Options| {
                        let at = |&w: &u64| leaf_estimate(&classes, options, w);
                        windows.iter().map(at).max().expect("a window")
                    };
                    let what = format!("{memory} GiB, {mif} in flight, {classes:?}");
                    assert_eq!(
                        most(&options),
                        leaf_reserve(&classes, &options, bound),
                        "{what}"
                    );
                    options.cut = Some(BatchCut::DEFAULT);
                    assert_eq!(
                        most(&options),
                        leaf_reserve(&classes, &options, bound),
                        "{what}"
                    );
                    assert_eq!(leaf_estimate(&classes, &options, bound), most(&options));
                }
                let options = machine(memory * GIB, mif);
                let shapes = [small.clone(), r.shape.clone()];
                for w in [0, window, bound] {
                    let estimate = leaf_estimate(&[little, big], &options, w);
                    assert_eq!(leaf_cut(&shapes, &options, w).1, estimate);
                }
            }
        }
    }

    /// GiB, as a figure.
    fn gib(bytes: u64) -> f64 {
        bytes as f64 / GIB as f64
    }

    /// **A pinned plan is the same on every worker**
    /// (`docs/spec/orchestration.md` §1.2, §4): the reference deployment's
    /// one route, the reference shape in `N20`, cut over `BatchCut::WHOLE`.
    /// The reference counts, 43 shards, are one batch `[0, 43)`, every
    /// position marked; with a second `ADD_SUB_LUI_AUIPC` shard, 44 shards,
    /// two, `[0, 8)` and `[8, 44)`, each under the reference shape, the first
    /// marked at its first eight positions and the second at all but its
    /// first seven, each of `N20`. The cut, the batches and the held floor
    /// are the same on workers of 64 and 96 GiB, of 8, 18 and 64 cores, at
    /// 1, 2 and 8 shards in flight, each promised its whole budget: only
    /// pass 2's shards in flight, and so the cap above the floor and the
    /// estimate, follow the worker.
    #[test]
    fn a_pinned_plan_is_the_same_on_every_worker() {
        let r = Reference::new();
        let routes = r.routes();
        let route = Route {
            shape: r.shape.clone(),
            class: Class::N20,
        };
        assert_eq!(routes, [route]);
        let positions = r.shape.len();
        let batch = |range: [u32; 2], marked: std::ops::Range<usize>| RoutedBatch {
            range,
            shape: Some(BatchShape {
                kinds: r.shape.clone(),
                mask: (0..positions).map(|g| marked.contains(&g)).collect(),
            }),
            class: Some(Class::N20),
        };
        let cases = [
            (1, vec![batch([0, 43], 0..43)]),
            (2, vec![batch([0, 8], 0..8), batch([8, 44], 7..43)]),
        ];
        let whole = BatchCut::for_leaf(vec![r.shape.clone()], BatchCut::WHOLE);
        let mut floors = std::collections::BTreeMap::new();
        for (add, want) in cases {
            let (counts, kinds) = r.with_add(add);
            assert_eq!(kinds.len(), 42 + add as usize);
            for memory in [64, 96] {
                for cores in [8, 18, 64] {
                    for k in [1, 2, 8] {
                        let options = Options {
                            cores,
                            ..machine(memory * GIB, k)
                        };
                        let promise = prover::usable_memory(options.memory);
                        let what = format!("{add} add shards, {memory} GiB, {cores} cores, {k}");
                        let plan = pinned_plan(
                            &routes,
                            &options,
                            promise,
                            |cut| opening_batches(&kinds, r.lead, cut),
                            r.model(&counts),
                        )
                        .unwrap_or_else(|e| panic!("{what}: {e}"));
                        assert_eq!(plan.cut, whole, "{what}");
                        assert_eq!(plan.batches, want, "{what}");
                        assert!(plan.in_flight <= k && plan.memory <= promise, "{what}");
                        let floor = plan.held.expect("a pinned plan caps")[0];
                        assert_eq!(
                            *floors.entry(add).or_insert(floor),
                            floor,
                            "{what}: the floor is the statement's, not the worker's"
                        );
                    }
                }
            }
        }
    }

    /// **Pinned admission turns only the shards in flight**
    /// (`docs/spec/orchestration.md` §4, "Admission under `Pinned`"), at the
    /// model's own figures for the reference block. Its estimate, the window
    /// bound at `k_max` and its route's 32 GiB opening, is past each budget
    /// here, so a pinned scheduler starts it alone, the whole budget
    /// promised. Its plan is one batch `[0, 43)` each time, its held floor
    /// every shard, 8.49 GiB, and no batch behind it; its price at `k` is the
    /// window beside the cap, the opening's 16 GiB of tables, and the cap,
    /// the floor with room for the other `k − 1` shards in flight. On 96
    /// GiB, 84 usable, at eight, pass 1 runs at eight and pass 2 at eight,
    /// 73.78 GiB, its cap 15.44 GiB; on 64 GiB, 56 usable, at eight, pass 1
    /// at eight and pass 2 at three, 53.23 GiB, its cap 11.94 GiB; at two,
    /// both at two, 46.19 GiB, its cap 10.87 GiB. The promise falls to the
    /// price. On 32 GiB, 28 usable, the 32 GiB opening alone exceeds the
    /// budget: refused before pass 1, `Capacity` naming 32 and 28 GiB, the
    /// job's, which a larger worker may take, where a menu refusal is its
    /// block's, an unsupported workload.
    #[test]
    fn pinned_admission_turns_only_the_shards_in_flight() {
        let r = Reference::new();
        let routes = r.routes();
        let classes = route_classes(&routes);
        assert_eq!(classes, [1 << 30]);
        let beside = |k| window_beside_held_of(&r.registered, &r.config, &r.counts, k);
        let room = |k| held_window_of(&r.registered, &r.config, &r.counts, k);
        let pass1 = |k| pass1_window_bytes_of(&r.registered, &r.config, &r.bounds(k), k);
        // The reference block, one batch, holds every shard at its last
        // claim, and no batch behind it: its floor is every shard held.
        let floor = prover::held_bytes_of(&r.registered, &r.config, &r.counts);
        for (memory, k_max, first, second, need, cap) in [
            (96, 8, 8, 8, "73.78", "15.44"),
            (64, 8, 8, 3, "53.23", "11.94"),
            (64, 2, 2, 2, "46.19", "10.87"),
        ] {
            let options = machine(memory * GIB, k_max);
            let budget = prover::usable_memory(options.memory);
            let bound = window_bytes_of(&r.registered, &r.config, &r.bounds(k_max), k_max);
            let estimate = pinned_reserve(&classes, bound);
            assert_eq!(estimate, bound + 32 * GIB);
            let policy = Policy {
                memory: budget,
                classes: vec![ClassPolicy {
                    class: Class::N20,
                    memory: GIB,
                    fan_in: 6,
                }],
            };
            let mut s = Scheduler::pinned(policy, 6);
            let id = s.submit(estimate);
            s.close();
            let started = s.start(&mut Unbounded).expect("admits");
            let alone = Started {
                id,
                job: Job::Block(0),
                memory: budget,
            };
            assert_eq!(started, [alone], "alone, the whole budget promised");

            let promise = started[0].memory;
            assert_eq!(pinned_pass1(&classes, k_max, promise, pass1), Ok(first));
            let plan = pinned_plan(
                &routes,
                &options,
                promise,
                |cut| opening_batches(&r.shape, r.lead, cut),
                r.model(&r.counts),
            )
            .expect("the plan fits");
            let ranges: Vec<[u32; 2]> = plan.batches.iter().map(|b| b.range).collect();
            assert_eq!(ranges, [[0, 43]]);
            assert_eq!(plan.in_flight, second);
            let held = floor + room(second - 1);
            assert_eq!(
                plan.held,
                Some([floor, held]),
                "the floor and room for the rest"
            );
            assert_eq!(plan.memory, beside(second) + 16 * GIB + held);
            assert_eq!(format!("{:.2}", gib(plan.memory)), need);
            assert_eq!(format!("{:.2}", gib(held)), cap);
            s.planned(id, plan.memory);
            assert_eq!(
                s.free(),
                budget - plan.memory,
                "the promise falls to the price"
            );
            println!(
                "{memory} GiB at {k_max}: budget {:.2}, estimate {:.2}, pass 1 at {first} \
                 (bound {:.2}), pass 2 at {second}, {:.2}: beside the cap {:.2}, tables 16, \
                 cap {:.2} (floor {:.2}, room {:.2})",
                gib(budget),
                gib(estimate),
                gib(pass1(first)),
                gib(plan.memory),
                gib(beside(second)),
                gib(held),
                gib(floor),
                gib(room(second - 1))
            );
        }

        let budget = prover::usable_memory(32 * GIB);
        assert_eq!(budget, 28 * GIB);
        let capacity = ProverError::Capacity {
            required: 32 * GIB,
            available: 28 * GIB,
        };
        assert_eq!(
            pinned_pass1(&classes, 8, budget, pass1),
            Err(capacity.clone())
        );
        assert_eq!(
            refused(JobId(0), 0, capacity),
            TreeError::Capacity {
                job: JobId(0),
                required: 32 * GIB,
                available: 28 * GIB
            }
        );
        let menu = ProverError::Menu {
            position: 0,
            kind: r.shape[0],
        };
        assert_eq!(
            refused(JobId(0), 0, menu.clone()),
            TreeError::Block {
                block: 0,
                error: menu
            }
        );
    }

    /// **A block of many batches is priced at its held cap, not at every
    /// shard** (`docs/spec/orchestration.md` §4, "Admission under
    /// `Pinned`"). The reference statement with 64 `2^22` add/sub shards,
    /// 106 shards, which without a cap may hold every shard at once, is 64
    /// batches under the reference route, each opened at its `2^30` class's
    /// 16 GiB of tables. Its floor is 10.86 GiB, against 158.62 GiB every
    /// shard held. On 64 GiB at eight, pass 2 runs at two, its cap the floor,
    /// room for the other shard in flight and part of the slack one batch
    /// behind would add, what the promise leaves: 13.64 GiB, the estimate the
    /// whole promise; on 256 GiB at eight, at eight, all of that slack, 29.92
    /// GiB. Each estimate, the window beside the cap, the tables and the
    /// cap, is within the promise, and the cap far below every shard held.
    #[test]
    fn a_block_of_many_batches_is_priced_at_its_cap_not_at_every_shard() {
        let r = Reference::new();
        let routes = r.routes();
        let (counts, kinds) = r.with_add(64);
        let model = r.model(&counts);
        let every = prover::held_bytes_of(&r.registered, &r.config, &counts);
        for (memory, slack, at, figure) in [(64, false, 2, "13.64"), (256, true, 8, "29.92")] {
            let options = machine(memory * GIB, 8);
            let promise = prover::usable_memory(options.memory);
            let plan = pinned_plan(
                &routes,
                &options,
                promise,
                |cut| opening_batches(&kinds, r.lead, cut),
                r.model(&counts),
            )
            .expect("the plan fits");
            assert_eq!(plan.batches.len(), 64);
            let k = plan.in_flight;
            let [floor, cap] = plan.held.expect("a pinned plan caps");
            let ranges: Vec<[u32; 2]> = plan.batches.iter().map(|b| b.range).collect();
            assert_eq!(floor, (model.floor)(&ranges, 0));
            let room = (model.held)(k - 1);
            let behind = (model.floor)(&ranges, 1) - floor;
            assert!(
                behind > 0,
                "a batch can be opening while the next one fills"
            );
            let least = floor + room;
            let need = (model.window)(k) + 16 * GIB + least;
            assert_eq!(cap - least, behind.min(promise - need));
            assert_eq!(cap == least + behind, slack, "{memory} GiB");
            assert_eq!(k, at, "{memory} GiB");
            assert_eq!(format!("{:.2}", gib(floor)), "10.86");
            assert_eq!(format!("{:.2}", gib(cap)), figure, "{memory} GiB");
            assert_eq!(plan.memory, (model.window)(k) + 16 * GIB + cap);
            assert!(plan.memory <= promise && cap < every / 4);
            println!(
                "106 shards in 64 batches on {memory} GiB: pass 2 at {k}, {:.2} GiB: cap {:.2} \
                 (floor {:.2}, room {:.2}, slack {:.2} of {:.2}), against {:.2} every shard",
                gib(plan.memory),
                gib(cap),
                gib(floor),
                gib(room),
                gib(cap - least),
                gib(behind),
                gib(every)
            );
        }
    }

    /// **A node job runs at the most shards its promise holds**
    /// (`docs/spec/orchestration.md` §4, "Admission under `Pinned`"): over
    /// needs of 10, 18, 25, 31 and 36 at one to five shards in flight, a
    /// promise of 40 runs five, 30 three, 18 two and 10 one, each at its
    /// need; `k_max` caps it; 9 holds none, `Capacity` naming the need at one
    /// and the promise. Through a pinned scheduler of 30 whose class asks 36,
    /// the leaf of a block of one batch starts alone, all 30 promised, runs
    /// at three, and its promise falls to 25.
    #[test]
    fn a_node_job_runs_at_the_most_shards_its_promise_holds() {
        let needs = [10, 18, 25, 31, 36];
        let need = |k: usize| needs[k - 1];
        for (k_max, promise, want) in [
            (5, 40, (5, 36)),
            (5, 36, (5, 36)),
            (5, 35, (4, 31)),
            (5, 30, (3, 25)),
            (5, 18, (2, 18)),
            (5, 10, (1, 10)),
            (2, 40, (2, 18)),
            (1, 40, (1, 10)),
        ] {
            assert_eq!(concurrency(k_max, promise, need), Ok(want), "{promise}");
        }
        assert_eq!(
            concurrency(5, 9, need),
            Err(ProverError::Capacity {
                required: 10,
                available: 9
            })
        );

        let policy = Policy {
            memory: 30,
            classes: vec![ClassPolicy {
                class: Class::N20,
                memory: need(5),
                fan_in: 6,
            }],
        };
        let mut s = Scheduler::pinned(policy, 6);
        let block = s.submit(5);
        s.close();
        let started = s.start(&mut Unbounded).expect("admits");
        assert_eq!(started.iter().map(|x| x.id).collect::<Vec<_>>(), [block]);
        s.opened(0, 0, 1, Class::N20);
        s.done(block);
        let started = s.start(&mut Unbounded).expect("admits");
        assert!(matches!(
            started[..],
            [Started {
                job: Job::Leaf { .. },
                memory: 30,
                ..
            }]
        ));
        let (k, memory) = concurrency(5, started[0].memory, need).expect("it fits");
        assert_eq!((k, memory), (3, 25));
        s.planned(started[0].id, memory);
        assert_eq!(s.free(), 5);
    }

    /// **An opening is matched to its plan by its index**
    /// (`docs/spec/orchestration.md` §4, "The plan"): the 44-shard plan's
    /// batches, each opened at its index, over its range and under its shape,
    /// are `N20`'s. Another index, a batch count other than the plan's, a
    /// range or a mask moved, or a batch past the plan, match nothing, nor
    /// does a batch whose shape no route names.
    #[test]
    fn an_opening_is_matched_to_its_plan_by_its_index() {
        let r = Reference::new();
        let routes = r.routes();
        let (counts, kinds) = r.with_add(2);
        let plan = pinned_plan(
            &routes,
            &machine(96 * GIB, 8),
            u64::MAX,
            |cut| opening_batches(&kinds, r.lead, cut),
            r.model(&counts),
        )
        .expect("the plan")
        .batches;
        let shape = |k: usize| plan[k].shape.clone().expect("a shape");
        for (k, range) in [(0, [0, 8]), (1, [8, 44])] {
            assert_eq!(
                matched(&plan, k, 2, range, Some(&shape(k))),
                Some(Class::N20)
            );
            assert_eq!(matched(&plan, 1 - k, 2, range, Some(&shape(k))), None);
            assert_eq!(matched(&plan, k, 3, range, Some(&shape(k))), None);
            let moved = [range[0], range[1] - 1];
            assert_eq!(matched(&plan, k, 2, moved, Some(&shape(k))), None);
            let mut other = shape(k);
            other.mask[0] = !other.mask[0];
            assert_eq!(matched(&plan, k, 2, range, Some(&other)), None);
            assert_eq!(matched(&plan, k, 2, range, None), None);
        }
        assert_eq!(matched(&plan, 2, 2, [44, 45], Some(&shape(1))), None);
        let unrouted = routed(
            vec![PlannedBatch {
                range: [0, 43],
                shape: plan[0].shape.clone(),
            }],
            &[],
        );
        assert_eq!(unrouted[0].class, None);
        assert_eq!(matched(&unrouted, 0, 1, [0, 43], Some(&shape(0))), None);
    }

    /// **A record of another deployment is refused before anything else**
    /// (`docs/spec/orchestration.md` §1.5, §4, "The job's record"): nodes
    /// whose admitted list is two identities refuse a record of one of them,
    /// of the two in the other order, of three or of none,
    /// `RecordError::Admitted`, before they look for a block. Their own
    /// record, a new job's, and one of another policy, a retry's, pass that
    /// check and meet the next: no block. A deployment's record is its list,
    /// its profiles as its routing and its policy: by default `REFERENCE`,
    /// pinned at six, version 2, and `Eager`, version 1, where it sets that.
    #[test]
    fn a_record_of_another_deployment_is_refused() {
        let (a, b) = (ProgramIdentity(ZERO_DIGEST), ProgramIdentity([Fp::ONE; 8]));
        let nodes = NodeSetup {
            classes: Vec::new(),
            profiles: vec![(Profile::reference(), Class::N20)],
            admitted: vec![a, b],
            planning: Planning::Eager,
        };
        let options = machine(64 * GIB, 8);
        let refusal = |record: &JobRecord| prove(&nodes, &[], record, &options).err();
        let own = nodes.record();
        assert_eq!(
            own,
            JobRecord {
                admitted: vec![a, b],
                routing: vec![(Profile::reference(), Class::N20)],
                planning: Planning::Eager
            }
        );
        assert_eq!(refusal(&own), Some(TreeError::NoBlock));
        let retry = JobRecord {
            planning: Planning::REFERENCE,
            ..own.clone()
        };
        assert_eq!(refusal(&retry), Some(TreeError::NoBlock), "a retry's");
        for admitted in [vec![a], vec![b, a], vec![a, b, a], Vec::new()] {
            let other = JobRecord {
                admitted,
                ..own.clone()
            };
            let refused = Some(TreeError::Record(RecordError::Admitted));
            assert_eq!(refusal(&other), refused, "{other:?}");
        }

        let deployment = Deployment {
            classes: Vec::new(),
            profiles: Vec::new(),
            planning: Planning::Eager,
        };
        let eager = deployment.record();
        assert_eq!((eager.admitted.len(), eager.planning.version()), (0, 1));
        assert!(eager.routing.is_empty(), "its profiles, none");
        let pinned = deployment.with_planning(Planning::REFERENCE).record();
        assert_eq!(pinned.planning, Planning::Pinned { max_children: 6 });
        assert_eq!(pinned.planning.version(), 2);
        assert_eq!(Planning::default(), Planning::REFERENCE, "the default");
    }

    /// **A record holds its deployment's routing** (`docs/spec/orchestration.md`
    /// §4, "The cut for recursion", "The job's record"), the review's case:
    /// one profile, the reference, given to `N20` and to `N22`, in the two
    /// orders. Each class's menu holds its shape either way, so the two
    /// deployments' menus, and so their tables, identities and admitted
    /// lists, are one; yet `routes` sends a block of its config to `N20` in
    /// one order and to `N22` in the other, the first profile naming the
    /// shape winning. Their records differ in their routing alone. Each
    /// deployment's nodes refuse the other's record, `RecordError::Routing`,
    /// before they look for a block, so a retry cannot change its leaves'
    /// class; their own pass, to the next refusal, no block. A deployment's
    /// record holds its profiles in its order, as its nodes' does.
    #[test]
    fn a_record_holds_its_deployments_routing() {
        let (a, b) = (ProgramIdentity(ZERO_DIGEST), ProgramIdentity([Fp::ONE; 8]));
        let r = Reference::new();
        let profile = Profile::reference();
        let first = vec![(profile.clone(), Class::N20), (profile.clone(), Class::N22)];
        let second = vec![(profile.clone(), Class::N22), (profile, Class::N20)];
        let classes = [Class::N20, Class::N22];
        for class in classes {
            assert_eq!(
                Deployment::menu(&classes, &first, class),
                Deployment::menu(&classes, &second, class),
                "{}: one menu, one table and identity",
                class.name()
            );
        }
        let routed = |profiles: &[(Profile, Class)]| {
            let routed = routes(profiles, &r.config, |_| true);
            assert_eq!(routed.len(), 1, "one shape, one route");
            assert_eq!(routed[0].shape, r.shape);
            routed[0].class
        };
        assert_eq!(routed(&first), Class::N20);
        assert_eq!(routed(&second), Class::N22);

        let nodes = |profiles: &[(Profile, Class)]| NodeSetup {
            classes: Vec::new(),
            profiles: profiles.to_vec(),
            admitted: vec![a, b],
            planning: Planning::REFERENCE,
        };
        let (one, two) = (nodes(&first), nodes(&second));
        assert_ne!(one.record(), two.record(), "two routings, two records");
        let swapped = JobRecord {
            routing: first.clone(),
            ..two.record()
        };
        assert_eq!(swapped, one.record(), "they differ in their routing alone");
        let options = machine(64 * GIB, 8);
        let refusal =
            |nodes: &NodeSetup, record: &JobRecord| prove(nodes, &[], record, &options).err();
        let routing = Some(TreeError::Record(RecordError::Routing));
        assert_eq!(refusal(&one, &two.record()), routing);
        assert_eq!(refusal(&two, &one.record()), routing);
        let mut fewer = one.record();
        fewer.routing.pop();
        assert_eq!(refusal(&one, &fewer), routing, "a profile fewer");
        assert_eq!(refusal(&one, &one.record()), Some(TreeError::NoBlock));
        assert_eq!(refusal(&two, &two.record()), Some(TreeError::NoBlock));

        let deployment = |profiles: &[(Profile, Class)]| Deployment {
            classes: Vec::new(),
            profiles: profiles.to_vec(),
            planning: Planning::REFERENCE,
        };
        assert_eq!(deployment(&first).record().routing, first);
        assert_ne!(deployment(&first).record(), deployment(&second).record());
    }

    /// **A record whose planning forms no tree is refused, never a panic**
    /// (`docs/spec/orchestration.md` §4, "The job's record"), the review's
    /// case: `Pinned { max_children: 1 }`, and 0, beside the nodes' own
    /// admitted list and routing, as a record restored from storage may hold
    /// them. `tree::prove` refuses each, `RecordError::Planning`, before
    /// anything else: before the empty block list, and so before
    /// `Scheduler::pinned`, whose assertion such a record reached once it
    /// had a block. Pinned at two, the reference's six and `Eager` pass to
    /// the next refusal, no block.
    #[test]
    fn a_record_whose_planning_forms_no_tree_is_refused() {
        let nodes = NodeSetup {
            classes: Vec::new(),
            profiles: vec![(Profile::reference(), Class::N20)],
            admitted: vec![ProgramIdentity(ZERO_DIGEST)],
            planning: Planning::REFERENCE,
        };
        let options = machine(64 * GIB, 8);
        let refusal = |planning: Planning| {
            let record = JobRecord {
                planning,
                ..nodes.record()
            };
            prove(&nodes, &[], &record, &options).err()
        };
        for max_children in [0, 1] {
            let planning = Planning::Pinned { max_children };
            assert!(!planning.is_valid(), "{planning:?}");
            let refused = Some(TreeError::Record(RecordError::Planning));
            assert_eq!(refusal(planning), refused, "{planning:?}");
        }
        let pinned = Planning::Pinned { max_children: 2 };
        for planning in [pinned, Planning::REFERENCE, Planning::Eager] {
            assert!(planning.is_valid(), "{planning:?}");
            assert_eq!(refusal(planning), Some(TreeError::NoBlock), "{planning:?}");
        }
    }
}
