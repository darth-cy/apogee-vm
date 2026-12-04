//! A workload's run on one server (`docs/spec/orchestration.md` §4): stage 1,
//! block slots and leaf slots around the handover queue; the barrier; stage
//! 2, join slots over the fixed tree; then `Final`, alone.
//!
//! The run decides only when each job starts and beside which others
//! (§6): what a job does is its [`Work`]'s, so the same run drives the real
//! provers ([`crate::Server`]) and a test's stand-ins. Nothing about memory is
//! estimated or decided here: the slot counts and the queue's bound are the
//! server's, held to the machine once as it starts (§4.4).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;
use std::time::Instant;

use prover::ProverError;
use transcript::Digest;
use verifier_core::{BlockClaim, VerifyError};

use crate::claims::{Claims, ClaimsError, NodeStore, Storage, Stored};
use crate::fixed::{FixedError, FixedTree, Join, Proof};
use crate::queue::{Age, Halt, Queue};
use crate::RecordError;

/// The most blocks a workload holds (`docs/spec/orchestration.md` §4.6, "The
/// workload's length"): each node's `nblocks` fits the journal's `u32`.
pub const MAX_WORKLOAD_BLOCKS: u64 = u32::MAX as u64;

/// What a server's jobs do (`docs/spec/orchestration.md` §2): the run decides
/// when each starts; this does each.
pub trait Work: Sync {
    /// A handed-over batch, `prover::BatchReady`.
    type Batch: Send;
    /// What a block's job leaves in storage for the join closing it: its
    /// closing inputs and its key's handle.
    type Closing: Stored;
    /// A node proof and its lists, in storage until its reader starts: a
    /// leaf's or a join's job writes it there and frees it, and its reader
    /// loads it (§4.3).
    type Proof: Stored;
    /// The final proof.
    type Final;

    /// Prove block `block` at layer 0, handing each batch to `out` in batch
    /// order as it is opened, returning once its last batch is handed over
    /// (§4.1). An `out` that refuses ([`Halt`]) ends the block: the prover
    /// stops and returns any error, which the run sets aside for the cause.
    fn block(
        &self,
        block: u64,
        out: &mut (dyn Out<Self::Batch> + Send),
    ) -> Result<BlockDone<Self::Closing>, ProverError>;

    /// Prove the leaf of batch `batch` of block `block` (§2.1, §4.2): it needs
    /// that batch and its block's key, which it loads by the batch's handle,
    /// and nothing else.
    fn leaf(&self, block: u64, batch: usize, item: Self::Batch) -> Result<Self::Proof, NodeError>;

    /// Prove `join` of the fixed tree over its children's proofs, in order,
    /// and the closing inputs of each block it closes, in order, each with the
    /// claims chain's value before it (§3.1, §4.3).
    fn join(
        &self,
        join: &Join,
        children: Vec<Self::Proof>,
        closings: Vec<Closing<Self::Closing>>,
    ) -> Result<Self::Proof, NodeError>;

    /// `Final` (§3.1): `verify_final` of the top under the deployment's
    /// admitted list, the claims streamed from their record, and the final
    /// proof.
    fn finish(&self, top: Self::Proof, claims: &Arc<Claims>) -> Result<Self::Final, TreeError>;
}

/// Where a block's batches go: the run's handover queue.
pub trait Out<B> {
    /// Hand batch `batch` over, of `bytes` bytes, returning once the queue
    /// has admitted it (§4.2).
    fn hand_over(&mut self, batch: usize, bytes: u64, item: B) -> Result<(), Halt>;
}

/// What a block's job leaves (`docs/spec/orchestration.md` §2): its closing
/// inputs and key for the join closing it, its claim, persisted once at its
/// place, and its batch count.
#[derive(Clone, Debug)]
pub struct BlockDone<C> {
    pub closing: C,
    pub claim: BlockClaim,
    pub batches: u64,
    /// The claims the pause rule held back.
    pub paused: u64,
}

/// A block a join closes, as the join reads it from storage.
#[derive(Clone, Debug)]
pub struct Closing<C> {
    pub block: u64,
    pub inputs: C,
    /// The claims chain's value before the block, `h_b`.
    pub chain: Digest,
}

/// Why a node job fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeError {
    /// `recursion`'s refusal: its plan's, its prover's or its proof's.
    Prove(recursion::ProveError),
    /// What this build does not prove yet, named: the K-shard stages that
    /// build it.
    NotBuilt(&'static str),
    /// A batch or a closing names a key, by its handle, that no block of the
    /// job holds.
    Key(transcript::Digest),
    /// Any other, by its words: a stand-in's.
    Other(String),
}

impl fmt::Display for NodeError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            NodeError::Prove(e) => write!(f, "{e}"),
            NodeError::NotBuilt(what) => write!(f, "not built yet: {what}"),
            NodeError::Key(handle) => write!(f, "no block of the job holds the key {handle:?}"),
            NodeError::Other(why) => write!(f, "{why}"),
        }
    }
}

/// A job (`docs/spec/orchestration.md` §2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Job {
    Block(u64),
    Leaf { block: u64, batch: usize },
    Join { level: u32, index: usize },
    Final,
}

/// What a job took: a measurement, never an input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobReport {
    pub job: Job,
    /// The layer it proved at: a block's 0, a leaf's 1, a join's its own;
    /// `Final`'s 0, proving nothing.
    pub layer: u32,
    /// Its wall clock, in nanoseconds from [`Run::begun`].
    pub start_ns: u64,
    pub end_ns: u64,
    /// A block's claims the pause rule held back; 0 for any other job.
    pub paused: u64,
    /// A block's time waiting to hand over; 0 for any other job.
    pub handover_ns: u64,
}

/// Why a run returns no final proof (`docs/spec/orchestration.md` §4.6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeError {
    /// The job's record does not hold in the server's deployment.
    Record(RecordError),
    /// A workload of no block.
    Empty,
    /// A workload of more than [`MAX_WORKLOAD_BLOCKS`] blocks.
    Workload { blocks: u64 },
    /// Block `block`'s config has `family` at `height`, not a supported pair.
    Unsupported {
        block: u64,
        family: u32,
        height: u32,
    },
    /// Block `block`'s prover refused.
    Block { block: u64, error: ProverError },
    /// The leaf of batch `batch` of block `block` failed.
    Leaf {
        block: u64,
        batch: usize,
        error: NodeError,
    },
    /// The `index`-th join of level `level` failed.
    Join {
        level: u32,
        index: usize,
        error: NodeError,
    },
    /// A sizing invariant broken (§4.6, §7.1): batch `batch` of block
    /// `block` is `size`, past `bound`, its handed-over bytes past `P` or its
    /// opening allowance past `O_K`. The derivation's defect, never the
    /// workload's.
    Sizing {
        block: u64,
        batch: usize,
        size: u64,
        bound: u64,
    },
    /// `verify_final` refused the top.
    Final(VerifyError),
    /// A job panicked.
    Panic { job: Job },
    /// Storage refused: the claims' record or a node proof's.
    Storage(String),
    /// No fixed tree forms over the blocks' batches.
    Tree(FixedError),
    /// A block's batch was never handed over or proved: the server's own
    /// error.
    Missing { block: u64, batch: usize },
}

impl fmt::Display for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            TreeError::Record(reason) => write!(f, "{reason}"),
            TreeError::Empty => write!(f, "a workload of no block: no final proof is made"),
            TreeError::Workload { blocks } => write!(
                f,
                "a workload of {blocks} blocks, more than {MAX_WORKLOAD_BLOCKS}"
            ),
            TreeError::Unsupported {
                block,
                family,
                height,
            } => write!(
                f,
                "block {block}: family {family} at height {height} is not a supported pair"
            ),
            TreeError::Block { block, error } => write!(f, "block {block}: {error}"),
            TreeError::Leaf {
                block,
                batch,
                error,
            } => write!(f, "the leaf of block {block}'s batch {batch}: {error}"),
            TreeError::Join {
                level,
                index,
                error,
            } => write!(f, "join {index} of level {level}: {error}"),
            TreeError::Sizing {
                block,
                batch,
                size,
                bound,
            } => write!(
                f,
                "block {block}'s batch {batch} is {size} bytes, past its derived bound {bound}: \
                 a defect of the deployment's derivation"
            ),
            TreeError::Final(e) => write!(f, "the top proof is refused: {e}"),
            TreeError::Panic { job } => write!(f, "job {job:?} panicked"),
            TreeError::Storage(why) => write!(f, "storage: {why}"),
            TreeError::Tree(e) => write!(f, "{e}"),
            TreeError::Missing { block, batch } => write!(
                f,
                "block {block}'s batch {batch} was never handed over or proved"
            ),
        }
    }
}

impl std::error::Error for TreeError {}

impl From<ClaimsError> for TreeError {
    fn from(e: ClaimsError) -> TreeError {
        TreeError::Storage(e.to_string())
    }
}

/// What a run is held to: the server's slot counts and queue bound, the
/// deployment's `P` and `F` (`docs/spec/orchestration.md` §4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunParams {
    /// `B`, block slots.
    pub b: usize,
    /// `n_L`, leaf slots.
    pub n_l: usize,
    /// `Q`, the queue's bound in bytes.
    pub q: u64,
    /// `P`, the most a legal batch holds.
    pub p: u64,
    /// `n_J`, join slots.
    pub n_j: usize,
    /// `F`, the join's fan-in.
    pub f: u32,
    /// Keep every admission's age in order ([`Run::admissions`]).
    pub log: bool,
}

/// A run's answer: its final proof and what its jobs took.
pub struct Run<F> {
    pub output: F,
    /// Each job's report, in the order they ended.
    pub report: Vec<JobReport>,
    pub tree: FixedTree,
    /// The most bytes the queue held at once.
    pub queue_max: u64,
    /// Every admission's age, in order, where kept.
    pub admissions: Option<Vec<Age>>,
    /// The instant its reports count from.
    pub begun: Instant,
    /// When the barrier fell: stage 1's end, from [`Run::begun`].
    pub barrier_ns: u64,
}

/// A failing job's place in submission order: stage 1's blocks and their
/// leaves by block, each block before its leaves; then the joins by level
/// and order; then `Final`.
type Key = (u8, u64, u64);

fn key(job: Job) -> Key {
    match job {
        Job::Block(b) => (0, b, 0),
        Job::Leaf { block, batch } => (0, block, 1 + batch as u64),
        Job::Join { level, index } => (1, u64::from(level), index as u64),
        Job::Final => (2, 0, 0),
    }
}

/// The run's first failure in submission order, and its stop.
struct Failure<'a, B> {
    first: Mutex<Option<(Key, TreeError)>>,
    queue: &'a Queue<B>,
}

impl<B> Failure<'_, B> {
    /// Record `error` of `job` and stop the run: every wait ends.
    fn fail(&self, job: Job, error: TreeError) {
        let k = key(job);
        let mut first = lock(&self.first);
        if first.as_ref().is_none_or(|(at, _)| k < *at) {
            *first = Some((k, error));
        }
        drop(first);
        self.queue.stop();
    }

    fn take(&self) -> Option<TreeError> {
        lock(&self.first).take().map(|(_, e)| e)
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn ns(begun: Instant) -> u64 {
    begun.elapsed().as_nanos() as u64
}

/// A block's hook into the queue: it hands each batch over at the block's
/// age, timing the waits, and keeps why the queue refused, if it did.
struct Hook<'a, B> {
    queue: &'a Queue<B>,
    failure: &'a Failure<'a, B>,
    block: u64,
    handed: usize,
    wait_ns: u64,
    halted: Option<Halt>,
}

impl<B> Out<B> for Hook<'_, B> {
    fn hand_over(&mut self, batch: usize, bytes: u64, item: B) -> Result<(), Halt> {
        assert_eq!(
            batch, self.handed,
            "a block's batches are handed over in batch order"
        );
        let t = Instant::now();
        let r = self.queue.hand_over((self.block, batch), bytes, item);
        self.wait_ns += t.elapsed().as_nanos() as u64;
        match r {
            Ok(()) => {
                self.handed += 1;
                Ok(())
            }
            Err(halt) => {
                if let Halt::Sizing { size, bound } = halt {
                    self.failure.fail(
                        Job::Block(self.block),
                        TreeError::Sizing {
                            block: self.block,
                            batch,
                            size,
                            bound,
                        },
                    );
                }
                self.halted = Some(halt);
                Err(halt)
            }
        }
    }
}

/// Run `blocks` blocks of `work` to one final proof under `params`, the
/// claims' record in `storage` (`docs/spec/orchestration.md` §4).
///
/// **Stage 1.** `B` block slots take the blocks in submission order, none
/// while a hand-over waits, and hand their batches to the queue, of at most
/// `Q` bytes; `n_L` leaf slots take the oldest batch in it, each proving its
/// leaf. Each block's claim is persisted at its place as its job ends.
/// **The barrier**: stage 2 starts once every block has ended, the queue is
/// empty and every leaf has finished. **Stage 2.** The fixed tree over the
/// blocks' batch counts at `F`; the claims chain's value before each block,
/// in one pass; `n_J` join slots, a join ready once all its children exist,
/// ready joins started by level, then in order. Then `Final`, alone.
///
/// **Failure** (§4.6): a job's error stops the run, every wait ending; no job
/// starts after it; a running job runs to its end; and the run returns the
/// earliest error in submission order among the jobs that failed. An empty
/// workload is [`TreeError::Empty`] and a longer one than
/// [`MAX_WORKLOAD_BLOCKS`] [`TreeError::Workload`], before any job.
pub fn run<W: Work>(
    work: &W,
    blocks: u64,
    params: &RunParams,
    storage: &Arc<Storage>,
) -> Result<Run<W::Final>, TreeError> {
    if blocks == 0 {
        return Err(TreeError::Empty);
    }
    if blocks > MAX_WORKLOAD_BLOCKS {
        return Err(TreeError::Workload { blocks });
    }
    assert!(
        params.b >= 1 && params.n_l >= 1 && params.n_j >= 1,
        "a server has a slot of each kind"
    );
    let begun = Instant::now();
    let claims = Arc::new(Claims::create(storage, blocks)?);
    let queue: Queue<W::Batch> = Queue::new(params.q, params.p, blocks, params.log);
    let failure = Failure {
        first: Mutex::new(None),
        queue: &queue,
    };
    let reports: Mutex<Vec<JobReport>> = Mutex::new(Vec::new());
    // Storage of stage 1's outputs (§4.3): each block's closing inputs and
    // key and each leaf's proof, written as its job ends and freed, read back
    // by the join that reads it. Memory keeps a block's batch count alone.
    let nodes = NodeStore::create(storage).map_err(|e| TreeError::Storage(e.to_string()))?;
    let ended: Mutex<BTreeMap<u64, u64>> = Mutex::new(BTreeMap::new());
    let leaves: Mutex<BTreeSet<Age>> = Mutex::new(BTreeSet::new());

    thread::scope(|scope| {
        for _ in 0..params.b {
            scope.spawn(|| {
                while let Some(b) = queue.next_block() {
                    let start_ns = ns(begun);
                    let mut hook = Hook {
                        queue: &queue,
                        failure: &failure,
                        block: b,
                        handed: 0,
                        wait_ns: 0,
                        halted: None,
                    };
                    let result = catch_unwind(AssertUnwindSafe(|| work.block(b, &mut hook)));
                    let job = Job::Block(b);
                    match result {
                        Ok(Ok(done)) => {
                            if done.batches != hook.handed as u64 {
                                failure.fail(
                                    job,
                                    TreeError::Missing {
                                        block: b,
                                        batch: hook.handed,
                                    },
                                );
                            } else if let Err(e) = claims.write(b, &done.claim) {
                                failure.fail(job, e.into());
                            } else if let Err(e) = nodes.put(&closing_name(b), &done.closing) {
                                failure.fail(job, TreeError::Storage(e.to_string()));
                            } else {
                                lock(&ended).insert(b, done.batches);
                            }
                            lock(&reports).push(JobReport {
                                job,
                                layer: 0,
                                start_ns,
                                end_ns: ns(begun),
                                paused: done.paused,
                                handover_ns: hook.wait_ns,
                            });
                        }
                        // The queue refused: a stop's consequence, or a sizing
                        // error the hook has recorded.
                        Ok(Err(_)) if hook.halted.is_some() => {}
                        Ok(Err(ProverError::Sizing {
                            batch, size, bound, ..
                        })) => failure.fail(
                            job,
                            TreeError::Sizing {
                                block: b,
                                batch,
                                size,
                                bound,
                            },
                        ),
                        Ok(Err(error)) => failure.fail(job, TreeError::Block { block: b, error }),
                        Err(_) => failure.fail(job, TreeError::Panic { job }),
                    }
                    queue.block_ended();
                }
            });
        }
        for _ in 0..params.n_l {
            scope.spawn(|| {
                while let Some(((b, j), item)) = queue.take() {
                    let start_ns = ns(begun);
                    let job = Job::Leaf { block: b, batch: j };
                    match catch_unwind(AssertUnwindSafe(|| work.leaf(b, j, item))) {
                        // The proof to storage, and freed.
                        Ok(Ok(proof)) => match nodes.put(&leaf_name(b, j), &proof) {
                            Ok(()) => {
                                lock(&leaves).insert((b, j));
                            }
                            Err(e) => failure.fail(job, TreeError::Storage(e.to_string())),
                        },
                        Ok(Err(error)) => failure.fail(
                            job,
                            TreeError::Leaf {
                                block: b,
                                batch: j,
                                error,
                            },
                        ),
                        Err(_) => failure.fail(job, TreeError::Panic { job }),
                    }
                    lock(&reports).push(JobReport {
                        job,
                        layer: 1,
                        start_ns,
                        end_ns: ns(begun),
                        paused: 0,
                        handover_ns: 0,
                    });
                }
            });
        }
    });
    if let Some(e) = failure.take() {
        return Err(e);
    }

    // The barrier: every block has ended, the queue is empty and every leaf
    // has finished.
    let barrier_ns = ns(begun);
    let queue_max = queue.max_used();
    let admissions = queue.log();
    let ended = ended.into_inner().unwrap_or_else(|e| e.into_inner());
    let leaves = leaves.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut batches = Vec::with_capacity(blocks as usize);
    for b in 0..blocks {
        let Some(&n) = ended.get(&b) else {
            return Err(TreeError::Missing { block: b, batch: 0 });
        };
        batches.push(n);
    }
    let tree = FixedTree::new(&batches, params.f).map_err(TreeError::Tree)?;
    for (b, &n) in batches.iter().enumerate() {
        for j in 0..n as usize {
            if !leaves.contains(&(b as u64, j)) {
                return Err(TreeError::Missing {
                    block: b as u64,
                    batch: j,
                });
            }
        }
    }
    drop(leaves);
    let chain = claims.chain()?;

    // Stage 2: the fixed tree's joins, then `Final`. Each join loads its
    // children and its closings from storage, and writes its proof there.
    let joins = tree.joins();
    let state = Mutex::new(Stage2 {
        done: vec![false; joins.len()],
        started: vec![false; joins.len()],
    });
    let changed = Condvar::new();
    let leaf_name_of = |l: u64| {
        let b = tree.block_of(l) as u64;
        let first = tree.leaf(b, 0).expect("a block has a leaf");
        leaf_name(b, (l - first) as usize)
    };
    thread::scope(|scope| {
        for _ in 0..params.n_j {
            scope.spawn(|| loop {
                let mut s = lock(&state);
                let next = loop {
                    if queue.stopped() || s.started.iter().all(|&x| x) {
                        break None;
                    }
                    let ready = (0..joins.len()).find(|&i| {
                        !s.started[i]
                            && joins[i].children.iter().all(|c| match *c {
                                Proof::Leaf(_) => true,
                                Proof::Join(j) => s.done[j],
                            })
                    });
                    match ready {
                        Some(i) => break Some(i),
                        None => s = changed.wait(s).unwrap_or_else(|e| e.into_inner()),
                    }
                };
                let Some(i) = next else {
                    drop(s);
                    changed.notify_all();
                    return;
                };
                s.started[i] = true;
                drop(s);
                let join = &joins[i];
                let job = Job::Join {
                    level: join.level,
                    index: join.index,
                };
                let start_ns = ns(begun);
                let result = (|| {
                    let storage = |e: std::io::Error| TreeError::Storage(e.to_string());
                    let mut children = Vec::with_capacity(join.children.len());
                    for c in &join.children {
                        let name = match *c {
                            Proof::Leaf(l) => leaf_name_of(l),
                            Proof::Join(j) => join_name(j),
                        };
                        children.push(nodes.take::<W::Proof>(&name).map_err(storage)?);
                    }
                    let mut closing = Vec::with_capacity(join.closes.len());
                    for &block in &join.closes {
                        closing.push(Closing {
                            block,
                            inputs: nodes
                                .take::<W::Closing>(&closing_name(block))
                                .map_err(storage)?,
                            chain: chain.before(block)?,
                        });
                    }
                    let proof =
                        match catch_unwind(AssertUnwindSafe(|| work.join(join, children, closing)))
                        {
                            Ok(Ok(p)) => p,
                            Ok(Err(error)) => {
                                return Err(TreeError::Join {
                                    level: join.level,
                                    index: join.index,
                                    error,
                                })
                            }
                            Err(_) => return Err(TreeError::Panic { job }),
                        };
                    // The proof to storage, and freed.
                    nodes.put(&join_name(i), &proof).map_err(storage)
                })();
                lock(&reports).push(JobReport {
                    job,
                    layer: join.layer,
                    start_ns,
                    end_ns: ns(begun),
                    paused: 0,
                    handover_ns: 0,
                });
                let mut s = lock(&state);
                match result {
                    Ok(()) => s.done[i] = true,
                    Err(e) => failure.fail(job, e),
                }
                drop(s);
                changed.notify_all();
            });
        }
    });
    if let Some(e) = failure.take() {
        return Err(e);
    }
    let top = nodes
        .take::<W::Proof>(&join_name(tree.top()))
        .map_err(|e| TreeError::Storage(e.to_string()))?;
    let start_ns = ns(begun);
    let output = match catch_unwind(AssertUnwindSafe(|| work.finish(top, &claims))) {
        Ok(r) => r?,
        Err(_) => return Err(TreeError::Panic { job: Job::Final }),
    };
    let mut report = reports.into_inner().unwrap_or_else(|e| e.into_inner());
    report.push(JobReport {
        job: Job::Final,
        layer: 0,
        start_ns,
        end_ns: ns(begun),
        paused: 0,
        handover_ns: 0,
    });
    Ok(Run {
        output,
        report,
        tree,
        queue_max,
        admissions,
        begun,
        barrier_ns,
    })
}

/// A leaf's proof's name in storage.
fn leaf_name(block: u64, batch: usize) -> String {
    format!("leaf-{block}-{batch}")
}

/// A join's proof's name in storage.
fn join_name(join: usize) -> String {
    format!("join-{join}")
}

/// A block's closing inputs' name in storage.
fn closing_name(block: u64) -> String {
    format!("closing-{block}")
}

/// Stage 2's progress: which joins have started and which are in storage.
struct Stage2 {
    done: Vec<bool>,
    started: Vec<bool>,
}
