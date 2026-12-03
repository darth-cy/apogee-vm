//! The job graph (`docs/spec/orchestration.md` §3): the blocks submitted and
//! their batches as they open, every job made, each node proof's place in
//! the order and what it lists, and the edges E1–E5 between them. The
//! [`crate::Scheduler`] decides; the graph records, and answers what a run
//! of node proofs would make if joined (§3.1).

use recursion::class::Class;

use crate::job::{Closing, Content, Edge, Job, JobId, Leaf, Open, Unit};

/// A job's state: made and waiting for admission, running, or done.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Ready,
    Running,
    Done,
}

/// A block as the graph knows it.
#[derive(Clone, Debug)]
struct Block {
    job: JobId,
    /// Its batch count, from its first batch's event.
    batches: Option<usize>,
    /// Each batch's leaf class, once it has opened.
    opened: Vec<Option<Class>>,
    /// Its proof exists: E2's and E3's data.
    ended: bool,
    /// Whether each batch, or the block of one, has a leaf.
    leafed: Vec<bool>,
}

impl Block {
    /// The class it closes in: its first batch's leaf class
    /// (`docs/spec/orchestration.md` §3.1).
    fn closer(&self) -> Option<Class> {
        self.opened.first().copied().flatten()
    }
}

/// A node proof as the graph knows it, from the job that proves it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub class: Class,
    pub layer: u32,
    /// The first and the last unit it covers.
    pub span: (Unit, Unit),
    pub content: Content,
    /// Taken over by a join.
    pub taken: bool,
    /// Its level under a fixed tree, `with_shape`'s or `pinned`'s
    /// (`docs/spec/orchestration.md` §6): a leaf's 1, a join's one above its
    /// children's, and one more each time it is passed up unjoined.
    pub level: u32,
    /// Its weight (`docs/spec/orchestration.md` §3.1, "Depth"): the leaves
    /// under it, a leaf's 1 and a join's its children's sum.
    pub leaves: u64,
}

#[derive(Clone, Debug)]
struct Entry {
    job: Job,
    state: State,
    /// What admission promised it.
    memory: u64,
    node: Option<Node>,
}

/// What joining a run of node proofs makes (`docs/spec/orchestration.md`
/// §3.1): the join's content, the blocks it closes, and the class closing
/// them requires, if it closes any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Formed {
    pub content: Content,
    pub closes: Vec<Closing>,
    pub class: Option<Class>,
}

/// Why a run of node proofs makes no join.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Why {
    /// Its children carry every segment of a block that has not ended: a
    /// join of them waits for it.
    Pending,
    /// It would leave a block open before a claim or beside another open
    /// one, or close blocks of two classes: no longer run from its start
    /// mends that.
    Broken,
}

/// The job graph (`docs/spec/orchestration.md` §3).
#[derive(Clone, Debug, Default)]
pub struct JobGraph {
    blocks: Vec<Block>,
    jobs: Vec<Entry>,
    edges: Vec<(JobId, JobId, Edge)>,
    closed: bool,
}

impl JobGraph {
    /// The blocks submitted.
    pub fn blocks(&self) -> usize {
        self.blocks.len()
    }

    /// Whether every block has been submitted.
    pub fn closed(&self) -> bool {
        self.closed
    }

    /// The jobs made, in order.
    pub fn jobs(&self) -> impl Iterator<Item = (JobId, &Job)> {
        self.jobs
            .iter()
            .enumerate()
            .map(|(i, e)| (JobId(i), &e.job))
    }

    pub fn job(&self, id: JobId) -> &Job {
        &self.jobs[id.0].job
    }

    pub fn state(&self, id: JobId) -> State {
        self.jobs[id.0].state
    }

    /// The memory admission promised it.
    pub fn memory(&self, id: JobId) -> u64 {
        self.jobs[id.0].memory
    }

    /// The node proof a leaf or a join makes.
    pub fn node(&self, id: JobId) -> Option<&Node> {
        self.jobs[id.0].node.as_ref()
    }

    /// The `Block` job of the `b`-th block.
    pub fn block_job(&self, b: usize) -> JobId {
        self.blocks[b].job
    }

    /// The `b`-th block's batch count, once its first batch has opened.
    pub fn batches(&self, b: usize) -> Option<usize> {
        self.blocks[b].batches
    }

    /// Every edge made, `(from, to, edge)`, in the order made.
    pub fn edges(&self) -> &[(JobId, JobId, Edge)] {
        &self.edges
    }

    /// The top proof (`docs/spec/orchestration.md` §3.1): once every block
    /// is submitted, a done node proof no join took that claims every block.
    pub fn top(&self) -> Option<JobId> {
        if !self.closed {
            return None;
        }
        self.pool().into_iter().find(|&id| {
            self.jobs[id.0]
                .node
                .as_ref()
                .map(|n| n.content.claims.len())
                == Some(self.blocks.len())
        })
    }

    /// The unit after `u`: its block's next batch, or the next block's first.
    pub fn next(&self, u: Unit) -> Unit {
        match self.blocks.get(u.block).and_then(|b| b.batches) {
            Some(n) if u.batch + 1 < n => Unit {
                block: u.block,
                batch: u.batch + 1,
            },
            _ => Unit {
                block: u.block + 1,
                batch: 0,
            },
        }
    }

    /// Whether `u` is the last unit of all: every block submitted, and `u`
    /// the last batch of the last.
    pub fn is_last(&self, u: Unit) -> bool {
        self.closed
            && u.block + 1 == self.blocks.len()
            && self.blocks[u.block].batches == Some(u.batch + 1)
    }

    // -----------------------------------------------------------------------
    // What the scheduler records
    // -----------------------------------------------------------------------

    fn add(&mut self, job: Job, state: State, node: Option<Node>) -> JobId {
        self.jobs.push(Entry {
            job,
            state,
            memory: 0,
            node,
        });
        JobId(self.jobs.len() - 1)
    }

    /// A block submitted: its `Block` job, ready.
    pub(crate) fn submit(&mut self) -> JobId {
        let job = self.add(Job::Block(self.blocks.len()), State::Ready, None);
        self.blocks.push(Block {
            job,
            batches: None,
            opened: Vec::new(),
            ended: false,
            leafed: Vec::new(),
        });
        job
    }

    pub(crate) fn close(&mut self) {
        self.closed = true;
    }

    /// Batch `k` of the `b`-th block, of `batches`, opened, its leaf of
    /// `class`. A count other than the first event's is a caller error.
    pub(crate) fn opened(&mut self, b: usize, k: usize, batches: usize, class: Class) {
        let block = &mut self.blocks[b];
        match block.batches {
            None => {
                block.batches = Some(batches);
                block.opened = vec![None; batches];
                block.leafed = vec![false; batches];
            }
            Some(n) => assert_eq!(n, batches, "one batch count a block"),
        }
        block.opened[k] = Some(class);
    }

    pub(crate) fn set(&mut self, id: JobId, state: State, memory: u64) {
        let e = &mut self.jobs[id.0];
        e.state = state;
        e.memory = memory;
        if let (State::Done, Job::Block(b)) = (state, &e.job) {
            self.blocks[*b].ended = true;
        }
    }

    /// The leaves whose inputs exist and that no job has taken, in order,
    /// each with its class (`docs/spec/orchestration.md` §3): batch `k` of a
    /// block of several once batches `0 … k` have opened (E1), a block of
    /// one batch once it has ended (E2).
    pub(crate) fn leaves(&self) -> Vec<(Unit, Class)> {
        let mut out = Vec::new();
        for (b, block) in self.blocks.iter().enumerate() {
            let Some(n) = block.batches else { continue };
            if n == 1 {
                if block.ended && !block.leafed[0] {
                    if let Some(class) = block.opened[0] {
                        out.push((Unit { block: b, batch: 0 }, class));
                    }
                }
                continue;
            }
            for k in 0..n {
                if block.opened[k].is_none() {
                    break;
                }
                if !block.leafed[k] {
                    let class = block.opened[k].expect("opened");
                    out.push((Unit { block: b, batch: k }, class));
                }
            }
        }
        out
    }

    /// Whether the `b`-th block is of one batch, ended, its class `class`
    /// and its leaf not made: one a shared leaf may take.
    pub(crate) fn shareable(&self, b: usize, class: Class) -> bool {
        self.blocks.get(b).is_some_and(|block| {
            block.batches == Some(1)
                && block.ended
                && !block.leafed[0]
                && block.opened[0] == Some(class)
        })
    }

    /// A leaf of `class` over `leaf`, made running: its node, its edges.
    pub(crate) fn leaf(&mut self, class: Class, leaf: Leaf) -> JobId {
        let (span, content, from) = match &leaf {
            Leaf::Batch(u) => {
                self.blocks[u.block].leafed[u.batch] = true;
                let open = Open {
                    block: u.block,
                    from: u.batch,
                    to: u.batch + 1,
                };
                let content = Content {
                    claims: Vec::new(),
                    open: Some(open),
                };
                ((*u, *u), content, vec![(u.block, Edge::E1)])
            }
            Leaf::Blocks(bs) => {
                for &b in bs {
                    self.blocks[b].leafed[0] = true;
                }
                let unit = |b: usize| Unit { block: b, batch: 0 };
                let content = Content {
                    claims: bs.clone(),
                    open: None,
                };
                let span = (unit(bs[0]), unit(bs[bs.len() - 1]));
                (span, content, bs.iter().map(|&b| (b, Edge::E2)).collect())
            }
        };
        let node = Node {
            class,
            layer: 1,
            span,
            content,
            taken: false,
            level: 1,
            leaves: 1,
        };
        let id = self.add(Job::Leaf { class, leaf }, State::Ready, Some(node));
        for (b, edge) in from {
            self.edges.push((self.blocks[b].job, id, edge));
        }
        id
    }

    /// A join of `class` over `children`, as [`JobGraph::formed`] made it:
    /// its children taken, its node, its edges, ready.
    pub(crate) fn join(&mut self, class: Class, children: &[JobId], formed: Formed) -> JobId {
        let first = self.jobs[children[0].0].node.as_ref().expect("a node");
        let last = self.jobs[children[children.len() - 1].0]
            .node
            .as_ref()
            .expect("a node");
        let span = (first.span.0, last.span.1);
        let mut layer = 0;
        let mut level = 0;
        let mut leaves: u64 = 0;
        for c in children {
            let n = self.jobs[c.0].node.as_mut().expect("a node");
            assert!(!n.taken, "a proof is taken once");
            n.taken = true;
            layer = layer.max(n.layer);
            level = level.max(n.level);
            leaves = leaves.saturating_add(n.leaves);
        }
        let node = Node {
            class,
            layer: layer + 1,
            span,
            content: formed.content,
            taken: false,
            level: level + 1,
            leaves,
        };
        let job = Job::Join {
            class,
            layer: layer + 1,
            children: children.to_vec(),
            closes: formed.closes.clone(),
        };
        let id = self.add(job, State::Ready, Some(node));
        for &c in children {
            self.edges.push((c, id, Edge::E4));
        }
        for closing in &formed.closes {
            self.edges
                .push((self.blocks[closing.block].job, id, Edge::E3));
        }
        id
    }

    /// `Final` over the top proof, ready.
    pub(crate) fn last(&mut self, top: JobId) -> JobId {
        self.jobs[top.0].node.as_mut().expect("a node").taken = true;
        let id = self.add(Job::Final(top), State::Ready, None);
        self.edges.push((top, id, Edge::E5));
        id
    }

    /// Pass a proof up a level unjoined (a fixed tree's, `with_shape`'s or
    /// `pinned`'s).
    pub(crate) fn pass_up(&mut self, id: JobId) {
        self.jobs[id.0].node.as_mut().expect("a node").level += 1;
    }

    /// The done node proofs no join has taken, in order.
    pub(crate) fn pool(&self) -> Vec<JobId> {
        let mut out: Vec<JobId> = (0..self.jobs.len())
            .map(JobId)
            .filter(|id| {
                let e = &self.jobs[id.0];
                e.state == State::Done && e.node.as_ref().is_some_and(|n| !n.taken)
            })
            .collect();
        out.sort_by_key(|id| self.jobs[id.0].node.as_ref().expect("a node").span.0);
        out
    }

    /// `ids`, in order, cut into runs of consecutive proofs: each one's
    /// first unit the one after the last one's last.
    pub(crate) fn runs(&self, ids: &[JobId]) -> Vec<Vec<JobId>> {
        let mut out: Vec<Vec<JobId>> = Vec::new();
        for &id in ids {
            let span = self.span(id);
            match out.last_mut() {
                Some(run) if self.next(self.span(run[run.len() - 1]).1) == span.0 => run.push(id),
                _ => out.push(vec![id]),
            }
        }
        out
    }

    pub(crate) fn span(&self, id: JobId) -> (Unit, Unit) {
        self.jobs[id.0].node.as_ref().expect("a node").span
    }

    /// What a join over `children`, consecutive proofs in order, makes
    /// (`docs/spec/orchestration.md` §3.1): their claims and open segments
    /// in order, a block's segments from consecutive children merged; every
    /// block whose segments they all carry closed, once it has ended, in the
    /// class it closes in; and at most one block left open, after every
    /// claim.
    pub(crate) fn formed(&self, children: &[JobId]) -> Result<Formed, Why> {
        enum Piece {
            Claim(usize),
            Seg {
                block: usize,
                from: usize,
                to: usize,
                first: usize,
                last: usize,
            },
        }
        let mut pieces: Vec<Piece> = Vec::new();
        for (t, c) in children.iter().enumerate() {
            let content = &self.jobs[c.0].node.as_ref().expect("a node").content;
            pieces.extend(content.claims.iter().map(|&b| Piece::Claim(b)));
            if let Some(o) = content.open {
                match pieces.last_mut() {
                    Some(Piece::Seg {
                        block, to, last, ..
                    }) if *block == o.block && *to == o.from => {
                        *to = o.to;
                        *last = t;
                    }
                    _ => pieces.push(Piece::Seg {
                        block: o.block,
                        from: o.from,
                        to: o.to,
                        first: t,
                        last: t,
                    }),
                }
            }
        }
        let mut out = Formed {
            content: Content::default(),
            closes: Vec::new(),
            class: None,
        };
        for piece in pieces {
            // Nothing follows a block left open.
            if out.content.open.is_some() {
                return Err(Why::Broken);
            }
            match piece {
                Piece::Claim(b) => out.content.claims.push(b),
                Piece::Seg {
                    block,
                    from,
                    to,
                    first,
                    last,
                } => {
                    let b = &self.blocks[block];
                    if from == 0 && b.batches == Some(to) {
                        if !b.ended {
                            return Err(Why::Pending);
                        }
                        let class = b.closer().expect("a complete block has opened");
                        if out.class.is_some_and(|c| c != class) {
                            return Err(Why::Broken);
                        }
                        out.class = Some(class);
                        out.content.claims.push(block);
                        out.closes.push(Closing { block, first, last });
                    } else {
                        out.content.open = Some(Open { block, from, to });
                    }
                }
            }
        }
        Ok(out)
    }
}
