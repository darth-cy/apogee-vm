//! The scheduler on one machine (`docs/spec/orchestration.md` §3.1, §4,
//! §6): it holds the [`JobGraph`], forms leaves and joins as their inputs
//! come to exist, and admits ready jobs against the machine's memory,
//! downstream first.
//!
//! It runs nothing and keeps no clock: a caller tells it what happened — a
//! block submitted, a batch opened, a job done, a promise grown, a block
//! requeued — and asks it what to start ([`Scheduler::start`]), or learns
//! that the tree cannot form ([`ScheduleError`]). `tree::prove` drives it
//! with threads and proofs;
//! `tests/schedule.rs` drives it on a simulated clock with stub jobs. The
//! capacity of a class, which only a native run over real items knows, is
//! asked of a [`Fit`].

use std::fmt;

use recursion::class::Class;

use crate::graph::{Formed, JobGraph, State, Why};
use crate::job::{Closing, Job, JobId, Leaf, Unit};

/// What a deployment's class is to the scheduler (`docs/spec/orchestration.md`
/// §4): its node job's memory estimate, and its fan-in, the most children a
/// join of it takes (§1.4, its table's estimate; its capacity, [`Fit`],
/// holds each join).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassPolicy {
    pub class: Class,
    pub memory: u64,
    pub fan_in: usize,
}

/// The machine and the deployment as the scheduler sees them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    /// The machine's memory, in bytes, which admission promises to running
    /// jobs.
    pub memory: u64,
    /// The deployment's classes, smallest first.
    pub classes: Vec<ClassPolicy>,
}

impl Policy {
    /// `class`'s, where it is affordable: its node job's estimate within the
    /// machine's memory (`docs/spec/orchestration.md` §4). Never asked under
    /// [`Scheduler::pinned`], whose classes are the deployment's (§6).
    pub fn affordable(&self, class: Class) -> Option<&ClassPolicy> {
        self.classes
            .iter()
            .find(|c| c.class == class && c.memory <= self.memory)
    }

    /// `F`, the largest affordable class's fan-in: the eager joins' cap.
    pub fn fan_in(&self) -> usize {
        self.classes
            .iter()
            .filter(|c| c.memory <= self.memory)
            .map(|c| c.fan_in)
            .max()
            .unwrap_or(0)
    }
}

/// The capacity of a class (`docs/spec/orchestration.md` §1.4): whether a
/// node of it holds a candidate's items, `recursion::cost`'s `Cost::fits`
/// over them. Asked as a shared leaf or a join forms, smallest class first.
pub trait Fit {
    /// Whether a leaf of `class` holds `leaf`'s items.
    fn leaf(&mut self, class: Class, leaf: &Leaf) -> bool;
    /// Whether a join of `class` at `layer` over `children`, closing
    /// `closes`, holds its items.
    fn join(&mut self, class: Class, layer: u32, children: &[JobId], closes: &[Closing]) -> bool;
}

/// A [`Fit`] that holds every candidate: the fan-ins are the only bound.
pub struct Unbounded;

impl Fit for Unbounded {
    fn leaf(&mut self, _: Class, _: &Leaf) -> bool {
        true
    }

    fn join(&mut self, _: Class, _: u32, _: &[JobId], _: &[Closing]) -> bool {
        true
    }
}

/// A job admitted: what to run, and the memory promised it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Started {
    pub id: JobId,
    pub job: Job,
    pub memory: u64,
}

/// Why the scheduler cannot form the tree (`docs/spec/orchestration.md`
/// §3.1, §6). [`Scheduler::start`] answers one before it admits anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScheduleError {
    /// `with_shape` or `pinned`: the proofs of the top level, from the first
    /// unit, are the ones that were there at the level below, with no join
    /// since.
    /// Passing a proof up changes its level and nothing a join of it holds,
    /// so every level above would repeat them: no class joins them.
    NoProgress { level: u32 },
    /// A join the order allows over the proofs left is at `layer`, above
    /// [`NODE_LAYER_MAX`]: its child at 255 is not the top, and no join can
    /// take it (`docs/spec/orchestration.md` §3.1, "Depth").
    Layer { layer: u32 },
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            ScheduleError::NoProgress { level } => write!(
                f,
                "the fixed tree cannot progress: its proofs at level {level} are passed up \
                 unjoined as they were at the level below"
            ),
            ScheduleError::Layer { layer } => write!(
                f,
                "a join at layer {layer}, above the {NODE_LAYER_MAX} a node takes"
            ),
        }
    }
}

impl std::error::Error for ScheduleError {}

/// The highest layer a node proof is made at (`docs/spec/recursion.md`
/// §1.1, `docs/spec/proof.md` §2): 255, one below `MAX_LAYER`, the wrap's.
pub const NODE_LAYER_MAX: u32 = constants::MAX_LAYER - 1;

/// Whether a join at `layer` over `leaves` leaves is balanced
/// (`docs/spec/orchestration.md` §3.1, "Depth"): `leaves ≥ 2^(layer − 1)`,
/// so `layer ≤ 1 + ⌊log₂ leaves⌋`. A join above layer 64 never is, nor one
/// above 255.
fn balanced(layer: u32, leaves: u64) -> bool {
    leaves.checked_ilog2().is_some_and(|log| layer <= log + 1)
}

/// A join to form, as [`Scheduler::fitted`] found it: its children, its
/// class, and what it makes.
type Fitted = (Vec<JobId>, Class, Formed);

/// What a join must be of the depth it adds (`docs/spec/orchestration.md`
/// §3.1, "Depth").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Depth {
    /// Balanced: the eager joins until the end, and every idle worker's.
    Balanced,
    /// Any layer up to [`NODE_LAYER_MAX`]: the eager joins at the end, and
    /// the fixed trees', `with_shape`'s and `pinned`'s.
    Any,
}

/// How the scheduler forms the tree (`docs/spec/orchestration.md` §3.1,
/// §6), and which classes a join may be of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    /// `new`: the eager joins, in the classes the machine affords.
    Eager,
    /// `with_shape`: joins by level at this fan-in, in the classes the
    /// machine affords.
    Shape(usize),
    /// `pinned`: joins by level, a group at most this many proofs, in the
    /// deployment's classes, affordable or not.
    Pinned(usize),
}

/// Why a prefix of a run stops where it does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stop {
    /// It reached the fan-in of the class that would take it.
    Cap,
    /// The next proof would break the order (§3.1).
    Broken,
    /// The next proof would carry every segment of a block not yet ended.
    Pending,
    /// No proof follows it in the run.
    End,
}

/// `tree::Scheduler` (`docs/spec/orchestration.md` §4).
#[derive(Clone, Debug)]
pub struct Scheduler {
    policy: Policy,
    /// Eager, or a fixed tree's joins by level, each waiting for its group.
    mode: Mode,
    graph: JobGraph,
    /// The memory promised to running jobs.
    promised: u64,
    /// The `Final` job, once made.
    last: Option<JobId>,
    /// A fixed tree's: the first unit of each level's next group, the
    /// leaves' first.
    cursors: Vec<Unit>,
}

impl Scheduler {
    /// The eager scheduler (`docs/spec/orchestration.md` §3.1, §4).
    pub fn new(policy: Policy) -> Scheduler {
        Scheduler {
            policy,
            mode: Mode::Eager,
            graph: JobGraph::default(),
            promised: 0,
            last: None,
            cursors: Vec::new(),
        }
    }

    /// The scheduler of a fixed tree (`docs/spec/orchestration.md` §6): a
    /// leaf a batch or a block of one batch, never shared; and joins by
    /// level, `fan_in` proofs of one level at a time, each formed once all
    /// its proofs exist, fewer at the level's end or where the order or a
    /// class's capacity cuts the group, a group of one passed up unjoined.
    /// Its classes are those the machine affords, so the tree is fixed on
    /// one machine and may differ on another.
    pub fn with_shape(policy: Policy, fan_in: usize) -> Scheduler {
        assert!(fan_in >= 2, "a join takes two proofs at least");
        Scheduler {
            mode: Mode::Shape(fan_in),
            ..Scheduler::new(policy)
        }
    }

    /// The scheduler of the tree a deployment pins
    /// (`docs/spec/orchestration.md` §6): `with_shape`'s, at most
    /// `max_children` proofs a join, each join's class chosen from the
    /// deployment alone: its classes in order, smallest first, each up to
    /// its own fan-in, the class a block's closing needs, and the capacity
    /// over the join's children ([`Fit`]). A group is at most the largest
    /// class's fan-in too, two at least, so it never waits for proofs no
    /// class joins. Whether the machine affords a class is never asked, so
    /// the tree is the same on every machine at any timing; only admission
    /// reads the machine's memory, and a job of a class above it starts
    /// when nothing runs, all of it promised.
    pub fn pinned(policy: Policy, max_children: usize) -> Scheduler {
        assert!(max_children >= 2, "a join takes two proofs at least");
        let largest = policy.classes.iter().map(|c| c.fan_in).max();
        let group = max_children.min(largest.unwrap_or(0)).max(2);
        Scheduler {
            mode: Mode::Pinned(group),
            ..Scheduler::new(policy)
        }
    }

    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    pub fn graph(&self) -> &JobGraph {
        &self.graph
    }

    /// The memory not yet promised to running jobs.
    pub fn free(&self) -> u64 {
        self.policy.memory - self.promised
    }

    /// The jobs running.
    pub fn running(&self) -> usize {
        self.graph
            .jobs()
            .filter(|(id, _)| self.graph.state(*id) == State::Running)
            .count()
    }

    /// The top proof, once `Final` has run on it.
    pub fn finished(&self) -> Option<JobId> {
        let last = self.last?;
        match (self.graph.state(last), self.graph.job(last)) {
            (State::Done, Job::Final(top)) => Some(*top),
            _ => None,
        }
    }

    // -----------------------------------------------------------------------
    // What happened
    // -----------------------------------------------------------------------

    /// A block submitted, its `Block` job's memory estimate `memory`: the
    /// job, ready. Blocks are numbered in the order submitted.
    pub fn submit(&mut self, memory: u64) -> JobId {
        let id = self.graph.submit();
        self.graph.set(id, State::Ready, memory);
        id
    }

    /// No block follows: the last unit is known once its batches are.
    pub fn close(&mut self) {
        self.graph.close();
    }

    /// Batch `batch` of the `block`-th block, one of `batches`, has opened
    /// (`on_batch`), its leaf of `class`, the class whose menu holds its
    /// shape.
    pub fn opened(&mut self, block: usize, batch: usize, batches: usize, class: Class) {
        self.graph.opened(block, batch, batches, class);
    }

    /// Running job `id` has estimated its memory again, `memory`, knowing
    /// more than at admission: a block once pass 1 has fixed its statement
    /// (`docs/spec/orchestration.md` §4). Its promise is lowered to it, and
    /// what that frees admits other jobs. Never raised here: admission
    /// reserved the most the estimate can come to (a block's, the most at any
    /// window up to its bound, and under `Pinned` with its floor within the
    /// allowance), so a larger one changes nothing; a pinned block whose plan
    /// needs more asks [`Scheduler::grow`].
    pub fn planned(&mut self, id: JobId, memory: u64) {
        let promised = self.graph.memory(id);
        if self.graph.state(id) == State::Running && memory < promised {
            self.promised -= promised - memory;
            self.graph.set(id, State::Running, memory);
        }
    }

    /// Running job `id`'s promise raised to `memory`, where what that adds
    /// fits the memory not yet promised (`docs/spec/orchestration.md` §4, "A
    /// need above the promise"): a pinned block whose plan, once pass 1 has
    /// fixed its statement, prices more than admission reserved. Whether its
    /// promise now holds `memory`; where it would not fit, or the job does
    /// not run, `false`, and nothing changes. Never past the budget: what is
    /// promised stays within `policy.memory`.
    pub fn grow(&mut self, id: JobId, memory: u64) -> bool {
        if self.graph.state(id) != State::Running {
            return false;
        }
        let promised = self.graph.memory(id);
        if memory <= promised {
            return true;
        }
        if memory - promised > self.free() {
            return false;
        }
        self.promised += memory - promised;
        self.graph.set(id, State::Running, memory);
        true
    }

    /// Running block `id`'s attempt has ended without its proof, its plan
    /// needing more than the loop could promise it
    /// (`docs/spec/orchestration.md` §4, "A need above the promise"): its
    /// promise is freed, as an end frees it, and it is ready again, its
    /// estimate `memory`, its price, admitted as a new block is, its pass 1
    /// run again. It opened no batch: its plan is made before pass 2. A job
    /// that is not a running block is the caller's bug, and a panic.
    pub fn requeue(&mut self, id: JobId, memory: u64) {
        assert_eq!(self.graph.state(id), State::Running, "a running job");
        let Job::Block(b) = *self.graph.job(id) else {
            panic!("only a block is requeued");
        };
        assert_eq!(
            self.graph.batches(b),
            None,
            "a requeued block opened no batch"
        );
        self.promised -= self.graph.memory(id);
        self.graph.set(id, State::Ready, memory);
    }

    /// Job `id` has ended: a block's proof, a node proof or the final proof
    /// exists, and its memory is free.
    pub fn done(&mut self, id: JobId) {
        assert_eq!(self.graph.state(id), State::Running, "a job ends once");
        self.promised -= self.graph.memory(id);
        let memory = self.graph.memory(id);
        self.graph.set(id, State::Done, memory);
    }

    // -----------------------------------------------------------------------
    // What to start
    // -----------------------------------------------------------------------

    /// Form what can be formed and admit what fits
    /// (`docs/spec/orchestration.md` §3.1, §4): joins full or that cannot
    /// grow, `Final` once the top exists; then, downstream first and within
    /// a kind in order, `Final`, the joins, the leaves whose inputs exist
    /// (a leaf of a block of one batch taking the shareable blocks after
    /// it), and new blocks, each started where its estimate fits the memory
    /// not yet promised; and last, while memory remains, the joins a run of
    /// two or more proofs would wait for (an idle node worker's). Refused,
    /// with nothing admitted, where the tree cannot form ([`ScheduleError`]):
    /// every join this pass may form is found before anything is admitted.
    pub fn start(&mut self, fit: &mut dyn Fit) -> Result<Vec<Started>, ScheduleError> {
        let idle = match self.mode {
            Mode::Eager => self.joins(fit)?,
            Mode::Shape(fan_in) | Mode::Pinned(fan_in) => {
                self.levels(fan_in, fit)?;
                Vec::new()
            }
        };
        if self.last.is_none() {
            if let Some(top) = self.graph.top() {
                self.last = Some(self.graph.last(top));
            }
        }

        let mut started = Vec::new();
        // `Final` and the joins, in order.
        let mut ready: Vec<JobId> = self
            .graph
            .jobs()
            .filter(|(id, job)| self.graph.state(*id) == State::Ready && job.rank() <= 1)
            .map(|(id, _)| id)
            .collect();
        ready.sort_by_key(|&id| {
            let job = self.graph.job(id);
            (job.rank(), self.graph.node(id).map(|n| n.span.0), id)
        });
        for id in ready {
            let memory = match self.graph.job(id) {
                Job::Final(_) => 0,
                job => self.class_memory(job.class().expect("a join's class")),
            };
            self.admit(id, memory, &mut started);
        }

        // The leaves.
        for (unit, class) in self.graph.leaves() {
            let memory = self.class_memory(class);
            if !self.fits(memory) || self.taken(unit) {
                continue;
            }
            let leaf = match self.graph.batches(unit.block) {
                Some(1) => Leaf::Blocks(self.shared(unit.block, class, fit)),
                _ => Leaf::Batch(unit),
            };
            let id = self.graph.leaf(class, leaf);
            self.admit(id, memory, &mut started);
        }

        // New blocks.
        for b in 0..self.graph.blocks() {
            let id = self.graph.block_job(b);
            if self.graph.state(id) == State::Ready {
                let memory = self.graph.memory(id);
                self.admit(id, memory, &mut started);
            }
        }

        // An idle node worker's joins, found as the pass began.
        for (children, class, formed) in idle {
            let memory = self.class_memory(class);
            if self.fits(memory) {
                let id = self.graph.join(class, &children, formed);
                self.admit(id, memory, &mut started);
            }
        }
        Ok(started)
    }

    /// A class's node job's memory. The scheduler names only the
    /// deployment's classes.
    fn class_memory(&self, class: Class) -> u64 {
        self.policy
            .classes
            .iter()
            .find(|c| c.class == class)
            .map(|c| c.memory)
            .expect("a class of the deployment")
    }

    /// Whether `memory` fits what is not yet promised; one above the
    /// machine's fits only when nothing runs, and then runs alone.
    fn fits(&self, memory: u64) -> bool {
        if memory > self.policy.memory {
            self.running() == 0
        } else {
            memory <= self.free()
        }
    }

    /// Start `id` if `memory` fits.
    fn admit(&mut self, id: JobId, memory: u64, started: &mut Vec<Started>) -> bool {
        if !self.fits(memory) {
            return false;
        }
        let memory = memory.min(self.policy.memory);
        self.promised += memory;
        self.graph.set(id, State::Running, memory);
        started.push(Started {
            id,
            job: self.graph.job(id).clone(),
            memory,
        });
        true
    }

    /// Whether a leaf made earlier in this pass took `unit`.
    fn taken(&self, unit: Unit) -> bool {
        !self.graph.leaves().iter().any(|(u, _)| *u == unit)
    }

    /// The blocks a leaf of the `b`-th block takes (`docs/spec/orchestration.md`
    /// §3.1): it, then each next block of one batch that has ended and waits
    /// for a leaf of `class`, while the class holds them. Under `with_shape`
    /// and `pinned`, it alone.
    fn shared(&self, b: usize, class: Class, fit: &mut dyn Fit) -> Vec<usize> {
        let mut blocks = vec![b];
        if self.mode != Mode::Eager {
            return blocks;
        }
        let mut next = b + 1;
        while self.graph.shareable(next, class) {
            blocks.push(next);
            if !fit.leaf(class, &Leaf::Blocks(blocks.clone())) {
                blocks.pop();
                break;
            }
            next += 1;
        }
        blocks
    }

    /// A class a join may be of, its policy (`docs/spec/orchestration.md`
    /// §3.1, §6): under `pinned`, any of the deployment's, which its fan-in
    /// and capacity alone decide; otherwise one the machine affords.
    fn joinable(&self, class: Class) -> Option<&ClassPolicy> {
        match self.mode {
            Mode::Pinned(_) => self.policy.classes.iter().find(|c| c.class == class),
            Mode::Eager | Mode::Shape(_) => self.policy.affordable(class),
        }
    }

    /// How far a join over `run`'s start reaches by the order and the
    /// fan-ins alone, at most `cap` proofs, and why it stops there: one that
    /// closes a block, at most the fan-in of the class closing it, where a
    /// join may be of it ([`Scheduler::joinable`]).
    fn reach(&self, run: &[JobId], cap: usize) -> (usize, Stop) {
        let mut best = 1;
        for m in 2..=run.len() {
            match self.graph.formed(&run[..m]) {
                Err(Why::Pending) => return (best, Stop::Pending),
                Err(Why::Broken) => return (best, Stop::Broken),
                Ok(formed) => {
                    let room = match formed.class {
                        Some(c) => self.joinable(c).map_or(0, |c| c.fan_in),
                        None => cap,
                    }
                    .min(cap);
                    if m > room {
                        return (best, Stop::Cap);
                    }
                    best = m;
                    // Full: its class's fan-in reached.
                    if m == room {
                        return (best, Stop::Cap);
                    }
                }
            }
        }
        (best, Stop::End)
    }

    /// The longest join over `run`'s start, of two proofs or more, that a
    /// class holds: the smallest class a join may be of
    /// ([`Scheduler::joinable`]: affordable, or under `pinned` any of the
    /// deployment's) whose fan-in reaches it, the one its closings need if
    /// it closes a block, and whose capacity holds it ([`Fit`]); where
    /// `depth` is [`Depth::Balanced`], one balanced too
    /// (`docs/spec/orchestration.md` §3.1, "Depth"), and no capacity is
    /// asked of one that is not.
    ///
    /// Refused, [`ScheduleError::Layer`], under [`Depth::Any`], where the
    /// longest join the order allows is above [`NODE_LAYER_MAX`], the first
    /// asked and the highest: a child of it at 255 is not the top and no
    /// join can take it. A balanced join is never above 64.
    fn fitted(
        &self,
        run: &[JobId],
        fit: &mut dyn Fit,
        depth: Depth,
    ) -> Result<Option<(usize, Class, Formed)>, ScheduleError> {
        for m in (2..=run.len()).rev() {
            let Ok(formed) = self.graph.formed(&run[..m]) else {
                continue;
            };
            let children = run[..m]
                .iter()
                .map(|&c| self.graph.node(c).expect("a node"));
            let layer = 1 + children.clone().map(|n| n.layer).max().expect("children");
            match depth {
                Depth::Balanced => {
                    let leaves = children.fold(0u64, |w, n| w.saturating_add(n.leaves));
                    if !balanced(layer, leaves) {
                        continue;
                    }
                }
                Depth::Any if layer > NODE_LAYER_MAX => {
                    return Err(ScheduleError::Layer { layer });
                }
                Depth::Any => {}
            }
            let classes: Vec<Class> = match formed.class {
                Some(c) => vec![c],
                None => self.policy.classes.iter().map(|c| c.class).collect(),
            };
            let found = classes.into_iter().find(|&c| {
                self.joinable(c).is_some_and(|p| p.fan_in >= m)
                    && fit.join(c, layer, &run[..m], &formed.closes)
            });
            if let Some(class) = found {
                return Ok(Some((m, class, formed)));
            }
        }
        Ok(None)
    }

    /// Whether the end has come (`docs/spec/orchestration.md` §3.1,
    /// "Depth"): every block submitted and ended, and `pool`, the done
    /// node proofs no join has taken, one run over every unit, so that no
    /// node job is ready or running and no proof will exist but their joins.
    fn at_end(&self, pool: &[JobId]) -> bool {
        let (Some(&first), Some(&last)) = (pool.first(), pool.last()) else {
            return false;
        };
        self.graph.closed()
            && (0..self.graph.blocks())
                .all(|b| self.graph.state(self.graph.block_job(b)) == State::Done)
            && self.graph.span(first).0 == Unit { block: 0, batch: 0 }
            && self.graph.is_last(self.graph.span(last).1)
            && self.graph.runs(pool).len() == 1
    }

    /// The eager formation (`docs/spec/orchestration.md` §3.1): over each run
    /// of consecutive ready proofs, from its start, a join over the longest
    /// prefix, formed where it is full or cannot grow, balanced until the
    /// end; a proof that starts no join of two waits. Answers the joins an
    /// idle worker would form over the prefixes that wait, each read from
    /// its first proof the same way, balanced: found now, formed once
    /// admission has left memory for them.
    fn joins(&mut self, fit: &mut dyn Fit) -> Result<Vec<Fitted>, ScheduleError> {
        let cap = self.policy.fan_in();
        let mut idle = Vec::new();
        let pool = self.graph.pool();
        let depth = if self.at_end(&pool) {
            Depth::Any
        } else {
            Depth::Balanced
        };
        for run in self.graph.runs(&pool) {
            let mut i = 0;
            while i < run.len() {
                let (m, stop) = self.reach(&run[i..], cap);
                if m < 2 {
                    i += 1;
                    continue;
                }
                let prefix = &run[i..i + m];
                let now = match stop {
                    Stop::Cap | Stop::Broken => true,
                    Stop::End => self.graph.is_last(self.graph.span(prefix[m - 1]).1),
                    Stop::Pending => false,
                };
                if !now {
                    let mut j = 0;
                    while j + 1 < m {
                        match self.fitted(&prefix[j..], fit, Depth::Balanced)? {
                            Some((k, class, formed)) => {
                                idle.push((prefix[j..j + k].to_vec(), class, formed));
                                j += k;
                            }
                            None => j += 1,
                        }
                    }
                    i += m;
                    continue;
                }
                match self.fitted(prefix, fit, depth)? {
                    Some((k, class, formed)) => {
                        self.graph.join(class, &prefix[..k], formed);
                        i += k;
                    }
                    None => i += 1,
                }
            }
        }
        Ok(idle)
    }

    /// A fixed tree's formation, `with_shape`'s and `pinned`'s
    /// (`docs/spec/orchestration.md` §6): at each level, from its cursor,
    /// the next group of `fan_in` proofs once they all exist, fewer at the
    /// level's end or where the order or the capacity cuts it, and one alone
    /// passed up unjoined.
    ///
    /// Refused, [`ScheduleError::NoProgress`], where the top level, read
    /// from the first unit, holds the same proofs as the top level last read
    /// that way, a lower one, with no join since. Levels are read lowest
    /// first, so every level below that one was waiting and still is, and
    /// the proofs passed up from it are its own, whose joins hold what they
    /// held: every level above would pass them up again, without end.
    fn levels(&mut self, fan_in: usize, fit: &mut dyn Fit) -> Result<(), ScheduleError> {
        let first = Unit { block: 0, batch: 0 };
        // The top level read from the first unit, and its proofs, since the
        // last join.
        let mut fresh: Option<(u32, Vec<JobId>)> = None;
        'again: loop {
            let pool = self.graph.pool();
            let top = pool
                .iter()
                .map(|&id| self.graph.node(id).expect("a node").level)
                .max()
                .unwrap_or(0);
            for level in 1..=top {
                if self.cursors.len() < level as usize {
                    self.cursors.resize(level as usize, first);
                }
                let at = self.cursors[level as usize - 1];
                let here: Vec<JobId> = pool
                    .iter()
                    .copied()
                    .filter(|&id| self.graph.node(id).expect("a node").level == level)
                    .collect();
                if level == top && at == first {
                    if fresh
                        .as_ref()
                        .is_some_and(|(below, was)| *below < level && *was == here)
                    {
                        return Err(ScheduleError::NoProgress { level });
                    }
                    fresh = Some((level, here.clone()));
                }
                let Some(run) = self
                    .graph
                    .runs(&here)
                    .into_iter()
                    .find(|r| self.graph.span(r[0]).0 == at)
                else {
                    continue;
                };
                let (m, stop) = self.reach(&run, fan_in);
                let end = self.graph.is_last(self.graph.span(run[m - 1]).1);
                let group = match stop {
                    Stop::Cap | Stop::Broken => true,
                    Stop::End => end,
                    Stop::Pending => false,
                };
                if !group || (m == 1 && end && self.graph.top() == Some(run[0])) {
                    continue;
                }
                let fitted = match m {
                    0 | 1 => None,
                    _ => self.fitted(&run[..m], fit, Depth::Any)?,
                };
                let k = match fitted {
                    Some((k, class, formed)) => {
                        self.graph.join(class, &run[..k], formed);
                        fresh = None;
                        k
                    }
                    None => {
                        self.graph.pass_up(run[0]);
                        1
                    }
                };
                self.cursors[level as usize - 1] = self.graph.next(self.graph.span(run[k - 1]).1);
                continue 'again;
            }
            return Ok(());
        }
    }
}
