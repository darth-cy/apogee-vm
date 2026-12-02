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

/// The proofs the jobs made, as the loop keeps them.
struct Store<'s> {
    nodes: &'s NodeSetup,
    blocks: &'s [(&'s ProverSetup, &'s GuestIo)],
    /// Each block's batches, as they opened.
    batches: Vec<Vec<Option<Arc<BatchReady>>>>,
    proofs: Vec<Option<Arc<BlockProof>>>,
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
        /// Each block closed, by its first child, and after which child it
        /// closes.
        opens: Vec<(usize, &'s VerifyingKey, Arc<BlockProof>)>,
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
                    for (_, vk, block) in opens.iter().filter(|o| o.0 == t) {
                        items.push(Item::Open {
                            vk,
                            public: block.statement(),
                        });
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
/// over every position below its start, the roots from the shard proofs of
/// the batches `before` it, which cover those positions.
fn chain_at(ready: &BatchReady, before: &[Arc<BatchReady>]) -> Digest {
    let a = ready.opening.start as usize;
    if a == 0 {
        return ZERO_DIGEST;
    }
    let mut public = (*ready.statement).clone();
    let mut roots = vec![[Fp2::ZERO; 2]; public.memory_commitments.len()];
    for batch in before {
        for (i, shard) in batch.shards.iter().enumerate() {
            roots[batch.opening.start as usize + i] =
                [shard.outputs[READ_ROOT], shard.outputs[WRITE_ROOT]];
        }
    }
    public.memory_roots = roots;
    record_chain(&ready.vk, &public)[a]
}

impl<'s> Store<'s> {
    fn vk(&self, class: Class) -> &'s VerifyingKey {
        let nodes: &'s NodeSetup = self.nodes;
        nodes.get(class).expect("a class of the deployment").vk()
    }

    fn leaf(&self, leaf: &Leaf) -> Inputs<'s> {
        match leaf {
            Leaf::Batch(u) => {
                let batches = &self.batches[u.block];
                let ready = batches[u.batch].clone().expect("an opened batch");
                let before: Vec<Arc<BatchReady>> = batches[..u.batch]
                    .iter()
                    .map(|b| b.clone().expect("the batches before it opened"))
                    .collect();
                let chain_a = chain_at(&ready, &before);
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
                let proof = self.proofs[c.block].clone().expect("an ended block");
                let setup: &'s ProverSetup = self.blocks[c.block].0;
                (c.first, &setup.vk, proof)
            })
            .collect();
        Inputs::Join {
            children,
            opens,
            closes: closes.iter().map(|c| c.last).collect(),
        }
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
                fan_in: fan_in(n.class()),
            })
            .collect(),
    }
}

/// A block's cut and memory estimate (`docs/spec/orchestration.md` §4):
/// `BatchCut::for_leaf` of its routes' shapes over the machine's cut, its
/// window bounded by `max_in_flight` shards of each of its program's
/// families before pass 1 fixes it; and that window with [`BYTES_PER_ENTRY`]
/// an entry of the largest root class among its shapes the budget admits.
fn block_cut(setup: &ProverSetup, shapes: Vec<Vec<Kind>>, options: &Options) -> (BatchCut, u64) {
    let families = setup.vk.config.families.len();
    let bound = vec![u32::try_from(options.max_in_flight).unwrap_or(u32::MAX); families];
    let window = setup.window_bytes(&bound, options.max_in_flight);
    let machine = options
        .cut
        .clone()
        .unwrap_or_else(|| BatchCut::for_machine(options.memory, options.cores, window));
    let largest = shapes
        .iter()
        .map(|s| class_of(s))
        .filter(|&c| c <= machine.budget)
        .max()
        .unwrap_or(0);
    let memory = window.saturating_add(BYTES_PER_ENTRY.saturating_mul(largest as u64));
    (BatchCut::for_leaf(shapes, machine), memory)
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
    let mut cuts = Vec::with_capacity(blocks.len());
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
        let shapes = routed.iter().map(|r| r.shape.clone()).collect();
        let (cut, memory) = block_cut(setup, shapes, options);
        cuts.push(cut);
        routes.push(routed);
        scheduler.submit(memory);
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
        proofs: vec![None; blocks.len()],
        node_proofs: HashMap::new(),
    };
    let mut memo = HashMap::new();
    let begun = Instant::now();
    let ns = |at: Instant| at.saturating_duration_since(begun).as_nanos() as u64;
    let mut report: Vec<JobReport> = Vec::new();
    let mut failed: Option<(Unit, TreeError)> = None;
    let mut verdict: Option<Vec<BlockClaim>> = None;
    let mif = options.max_in_flight;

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
                        let batches = &mut store.batches[b];
                        batches.resize(n, None);
                        batches[k] = Some(Arc::from(ready));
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
                    Event::Block(id, b, Ok(block)) => {
                        store.proofs[b] = Some(Arc::new(block));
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
                            spawn(scope, &inbox, &store, &cuts, s, mif);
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

/// Start `s` on a thread of `scope`, its inputs taken from `store` now.
fn spawn<'scope, 's: 'scope>(
    scope: &'scope std::thread::Scope<'scope, '_>,
    inbox: &'scope Inbox,
    store: &Store<'s>,
    cuts: &[BatchCut],
    s: Started,
    mif: usize,
) {
    let (id, nodes) = (s.id, store.nodes);
    match s.job {
        Job::Block(b) => {
            let (setup, io) = store.blocks[b];
            let cut = cuts[b].clone();
            scope.spawn(move || {
                guarded(inbox, id, || {
                    let on_batch = |ready: BatchReady| inbox.push(Event::Batch(b, Box::new(ready)));
                    let result =
                        prover::prove_block_streaming_events(setup, io, mif, cut, on_batch, 0);
                    Event::Block(id, b, result.map(|(block, _)| block))
                })
            });
        }
        Job::Leaf { class, leaf } => {
            let inputs = store.leaf(&leaf);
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
            let inputs = store.join(&children, &closes);
            scope.spawn(move || {
                guarded(inbox, id, || {
                    Event::Node(id, nodes.prove(class, layer, &inputs.items(), mif))
                })
            });
        }
        Job::Final(top) => {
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
