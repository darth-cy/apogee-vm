//! The tree proved on one machine (`docs/spec/orchestration.md` §4): the
//! [`Scheduler`] driven by real jobs. Each admitted job runs on a thread of
//! its own, sharing rayon's pool with the others: a block by
//! `prove_block_streaming_events` at layer 0, its batches handed back as
//! they open; a node by [`NodeSetup::prove`]; `Final` by `verify_final`.
//! The loop here applies what they report, keeps their proofs, builds each
//! job's items, and asks the scheduler what to start next.

use std::collections::HashMap;
use std::fmt;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

use constants::memory::{READ_ROOT, WRITE_ROOT};
use emulator::GuestIo;
use field::Fp2;
use prover::{BatchCut, BatchReady, ProverError, ProverSetup};
use recursion::class::{class_of, Class};
use recursion::native::Item;
use recursion::node::Sink;
use recursion::{NodeProof, PlanError, ProveError};
use transcript::Digest;
use verifier::proof_archive::{write_final, FinalPaths};
use verifier_core::{
    record_chain, BlockClaim, BlockProof, Kind, ProgramIdentity, PublicInputs, VerifyError,
    VerifyingKey, ZERO_DIGEST,
};

use crate::job::{Closing, Job, JobId, Leaf, Unit};
use crate::node::{fan_in, NodeSetup, Route, BYTES_PER_ENTRY};
use crate::schedule::{ClassPolicy, Fit, Policy, ScheduleError, Scheduler, Started};

/// The memory a machine whose memory does not read is taken to have: about
/// what the prover's default cut asks of one, `prover::DEFAULT_BATCH_BUDGET`
/// entries at [`BYTES_PER_ENTRY`] and its in-flight window.
pub const UNREAD_MEMORY: u64 = 64 << 30;

/// How a tree is proved: the machine's, or a test's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    /// Every job's `max_in_flight`, the machine's.
    pub max_in_flight: usize,
    /// The machine's memory, in bytes.
    pub memory: u64,
    pub cores: usize,
    /// A cut in place of the machine's, under each block's shapes: a test's
    /// way to a block of several batches.
    pub cut: Option<BatchCut>,
    /// `with_shape`'s fan-in, where the tree is fixed
    /// (`docs/spec/orchestration.md` §6).
    pub shape: Option<usize>,
}

impl Options {
    /// This machine's: `prover::machine_memory` ([`UNREAD_MEMORY`] where it
    /// does not read) and `prover::machine_cores`, at
    /// `prover::DEFAULT_MAX_IN_FLIGHT`, the eager tree.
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
    /// Its wall clock, from the run's start, in nanoseconds.
    pub start_ns: u64,
    pub end_ns: u64,
}

/// A final proof (`docs/spec/proof.md` §10.4), as a tree ends: the top
/// node's key and block, the claims its journal lists, and what each job
/// took.
///
/// It carries no admitted list to be verified under. The list its prover
/// ran under is recorded in its top's public input, a `NodeInput`, which is
/// the prover's claim: whoever accepts the proof holds its own list
/// ([`FinalProof::verify`]).
#[derive(Clone, Debug)]
pub struct FinalProof {
    pub vk: VerifyingKey,
    pub block: BlockProof,
    pub claims: Vec<BlockClaim>,
    /// Each job's wall clock, memory and layer (`Job::layer`), in the order
    /// they started.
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

/// Why no final proof (`docs/spec/orchestration.md` §4, "Failure"): the
/// earliest failing job in submission order, or a tree that cannot form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeError {
    /// No block, or setups and inputs not one a block.
    NoBlock,
    /// The `block`-th block has no route (`docs/spec/orchestration.md` §4):
    /// no profile of the deployment serves its config, or none whose leaf
    /// class this machine affords.
    NoLeaf {
        block: usize,
    },
    Block {
        block: usize,
        error: ProverError,
    },
    /// A batch opened under a shape none of its block's routes names: the
    /// block's cut is the routes' shapes, so only a cut not kept makes one.
    Shape {
        block: usize,
        batch: usize,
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
    /// Nothing runs and nothing can start: no affordable class holds a join
    /// of two of the proofs left.
    Stuck,
    /// The scheduler refuses to form the tree (`docs/spec/orchestration.md`
    /// §3.1, §6).
    Schedule(ScheduleError),
}

impl fmt::Display for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            TreeError::NoBlock => write!(f, "no block, or not one setup and one input a block"),
            TreeError::NoLeaf { block } => write!(
                f,
                "block {block}: no profile of its config, or none of an affordable leaf class"
            ),
            TreeError::Block { block, error } => write!(f, "block {block}: {error:?}"),
            TreeError::Shape { block, batch } => write!(
                f,
                "block {block}: batch {batch} opened under a shape none of its routes names"
            ),
            TreeError::Node { job, error } => write!(f, "node job {}: {error}", job.0),
            TreeError::Final(e) => write!(f, "the top proof is refused: {e}"),
            TreeError::Panic { job } => write!(f, "job {} panicked", job.0),
            TreeError::Stuck => write!(f, "no affordable class joins the proofs left"),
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
    /// A block's estimate once pass 1 has fixed its statement, made with its
    /// cut ([`leaf_cut`]): what its promise is lowered to.
    Planned(JobId, u64),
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

/// The policy of `nodes` on a machine of `options` (`docs/spec/orchestration.md`
/// §4): each class's node job's memory and fan-in.
pub fn policy(nodes: &NodeSetup, options: &Options) -> Policy {
    Policy {
        memory: options.memory,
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

/// A bound on a block's in-flight window before pass 1 has fixed its
/// statement (`docs/spec/orchestration.md` §4): `max_in_flight` shards of
/// each of its program's families, `ProverSetup::window_bytes` at those
/// counts. Admission's alone: the cut is made at the statement's own window.
fn window_bound(setup: &ProverSetup, max_in_flight: usize) -> u64 {
    let families = setup.vk.config.families.len();
    let bound = vec![u32::try_from(max_in_flight).unwrap_or(u32::MAX); families];
    setup.window_bytes(&bound, max_in_flight)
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
/// §2–§4) in `nodes`' deployment, on a machine of `options`: the eager
/// tree, or `with_shape`'s. Refused before any job where a block has no
/// route, no profile serving its config with an affordable leaf class;
/// otherwise the earliest failure in submission order once every running
/// job has ended, and no partial final proof.
pub fn prove(
    nodes: &NodeSetup,
    blocks: &[(&ProverSetup, &GuestIo)],
    options: &Options,
) -> Result<FinalProof, TreeError> {
    if blocks.is_empty() {
        return Err(TreeError::NoBlock);
    }
    let policy = policy(nodes, options);
    // Each block's routes: its cut's menu, each shape with its batches'
    // leaf class, chosen here and carried to each batch's leaf.
    let mut routes: Vec<Vec<Route>> = Vec::with_capacity(blocks.len());
    let mut scheduler = match options.shape {
        Some(f) => Scheduler::with_shape(policy.clone(), f),
        None => Scheduler::new(policy.clone()),
    };
    for (b, (setup, _)) in blocks.iter().enumerate() {
        let routed = nodes.routes(&setup.vk.config, |c| policy.affordable(c).is_some());
        if routed.is_empty() {
            return Err(TreeError::NoLeaf { block: b });
        }
        let shapes: Vec<Vec<Kind>> = routed.iter().map(|r| r.shape.clone()).collect();
        let bound = window_bound(setup, options.max_in_flight);
        routes.push(routed);
        let classes: Vec<usize> = shapes.iter().map(|s| class_of(s)).collect();
        scheduler.submit(leaf_reserve(&classes, options, bound));
    }
    scheduler.close();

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
    let mut failed: Option<(Unit, TreeError)> = None;
    let mut verdict: Option<Vec<BlockClaim>> = None;

    std::thread::scope(|scope| {
        let mut events = Vec::new();
        loop {
            for (event, at) in events.drain(..) {
                let id = match event {
                    Event::Batch(b, ready) => {
                        let (k, n) = (ready.batch, ready.batches);
                        // The batch names the menu entry it was cut under,
                        // one of its block's routes, each shape once: its
                        // leaf's class is that route's.
                        let class = ready.opening.shape.as_ref().and_then(|s| {
                            routes[b]
                                .iter()
                                .find(|r| r.shape == s.kinds)
                                .map(|r| r.class)
                        });
                        store.opened(b, *ready);
                        match class {
                            Some(class) => scheduler.opened(b, k, n, class),
                            None => record(
                                &mut failed,
                                Unit { block: b, batch: k },
                                TreeError::Shape { block: b, batch: k },
                            ),
                        }
                        continue;
                    }
                    Event::Planned(id, memory) => {
                        scheduler.planned(id, memory);
                        continue;
                    }
                    Event::Block(id, b, Ok(block)) => {
                        store.ended(b, block);
                        id
                    }
                    Event::Block(id, b, Err(error)) => {
                        let at = Unit { block: b, batch: 0 };
                        record(&mut failed, at, TreeError::Block { block: b, error });
                        id
                    }
                    Event::Node(id, Ok(proof)) => {
                        let class = scheduler.graph().job(id).class().expect("a node job");
                        store.node_proofs.insert(id, (class, Arc::new(proof)));
                        id
                    }
                    Event::Node(id, Err(error)) => {
                        let at = first_unit(&scheduler, id);
                        record(&mut failed, at, TreeError::Node { job: id, error });
                        id
                    }
                    Event::Final(id, Ok(claims)) => {
                        verdict = Some(claims);
                        id
                    }
                    Event::Final(id, Err(e)) => {
                        record(&mut failed, first_unit(&scheduler, id), TreeError::Final(e));
                        id
                    }
                    Event::Panic(id) => {
                        let at = first_unit(&scheduler, id);
                        record(&mut failed, at, TreeError::Panic { job: id });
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
                            report.push(JobReport {
                                id: s.id,
                                job: s.job.clone(),
                                memory: s.memory,
                                start_ns: ns(Instant::now()),
                                end_ns: 0,
                            });
                            spawn(scope, &inbox, &mut store, &routes, options, s);
                        }
                        if scheduler.running() == 0 {
                            record(&mut failed, LAST, TreeError::Stuck);
                        }
                    }
                    // Nothing was admitted: what runs ends, and the run
                    // with it.
                    Err(e) => record(&mut failed, LAST, TreeError::Schedule(e)),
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
        report,
    })
}

/// A unit past every block's: where `Final` and a tree that cannot form
/// fall in submission order.
const LAST: Unit = Unit {
    block: usize::MAX,
    batch: 0,
};

/// Keep `error` if it is the earliest in submission order, at `at`.
fn record(failed: &mut Option<(Unit, TreeError)>, at: Unit, error: TreeError) {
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

/// Start `s` on a thread of `scope`, its inputs taken from `store` now, and
/// what it is the last to read dropped from the store: the job holds its
/// own (`docs/spec/orchestration.md` §4, "What the loop keeps").
fn spawn<'scope, 's: 'scope>(
    scope: &'scope std::thread::Scope<'scope, '_>,
    inbox: &'scope Inbox,
    store: &mut Store<'s>,
    routes: &[Vec<Route>],
    options: &Options,
    s: Started,
) {
    let (id, nodes, mif) = (s.id, store.nodes, options.max_in_flight);
    match s.job {
        Job::Block(b) => {
            let (setup, io) = store.blocks[b];
            let shapes: Vec<Vec<Kind>> = routes[b].iter().map(|r| r.shape.clone()).collect();
            let options = options.clone();
            scope.spawn(move || {
                guarded(inbox, id, || {
                    // The block's cut, once pass 1 has fixed its statement:
                    // at the statement's own in-flight window, its estimate
                    // there, within what admission reserved, lowering the
                    // job's promise.
                    let cut = |counts: &[u32]| {
                        let window = setup.window_bytes(counts, mif);
                        let (cut, memory) = leaf_cut(&shapes, &options, window);
                        inbox.push(Event::Planned(id, memory));
                        cut
                    };
                    let on_batch = |ready: BatchReady| inbox.push(Event::Batch(b, Box::new(ready)));
                    let result =
                        prover::prove_block_streaming_events(setup, io, mif, cut, on_batch, 0);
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
    use constants::family;
    use prover::{opening_batches, FamilyRegistration, PlannedBatch};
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
            let bounds = vec![u32::try_from(mif).unwrap(); self.config.families.len()];
            let at = |counts: &[u32]| {
                prover::window_bytes_of(&self.registered, &self.config, counts, mif)
            };
            (at(&bounds), at(&self.counts))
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
}
