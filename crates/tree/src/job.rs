//! The jobs (`docs/spec/orchestration.md` §2), the edges between them (§3)
//! and the order every node proof keeps (§3.1).

use recursion::class::Class;

/// A unit of the order (`docs/spec/orchestration.md` §3.1): batch `batch`
/// of the `block`-th block submitted. A block of one batch is its unit
/// `(block, 0)`. Every node proof covers a run of consecutive units.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Unit {
    pub block: usize,
    pub batch: usize,
}

/// A job, by its place among the jobs a graph holds, in the order they were
/// made. A node proof is named by the job that proves it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct JobId(pub usize);

/// What a leaf verifies (`docs/spec/orchestration.md` §3.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Leaf {
    /// One opening batch of a block of several, `Item::Batch`: its segment,
    /// listed open.
    Batch(Unit),
    /// Consecutive blocks of one batch, each whole, `Item::Block`: each
    /// closed to its claim.
    Blocks(Vec<usize>),
}

/// A block a join closes (`docs/spec/orchestration.md` §3.1): `ctx1`
/// opened for it before child `first`, the first carrying its segments,
/// and closed after child `last`, the last.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Closing {
    pub block: usize,
    pub first: usize,
    pub last: usize,
}

/// A job (`docs/spec/orchestration.md` §2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Job {
    /// The `b`-th block submitted, proved at layer 0, each batch handed over
    /// as it opens.
    Block(usize),
    /// A leaf of `class`, at layer 1.
    Leaf { class: Class, leaf: Leaf },
    /// A join of `class` at `layer` over `children`, consecutive node
    /// proofs, closing `closes` in order.
    Join {
        class: Class,
        layer: u32,
        children: Vec<JobId>,
        closes: Vec<Closing>,
    },
    /// The final verification of the top proof.
    Final(JobId),
}

impl Job {
    /// Its rank in admission, downstream first (`docs/spec/orchestration.md`
    /// §4): `Final`, joins, leaves, blocks.
    pub fn rank(&self) -> u8 {
        match self {
            Job::Final(_) => 0,
            Job::Join { .. } => 1,
            Job::Leaf { .. } => 2,
            Job::Block(_) => 3,
        }
    }

    /// The class of a node job.
    pub fn class(&self) -> Option<Class> {
        match self {
            Job::Leaf { class, .. } | Job::Join { class, .. } => Some(*class),
            Job::Block(_) | Job::Final(_) => None,
        }
    }

    /// The layer it proves at: a block's 0, a leaf's 1, a join's its own;
    /// `Final` proves nothing.
    pub fn layer(&self) -> Option<u32> {
        match self {
            Job::Block(_) => Some(0),
            Job::Leaf { .. } => Some(1),
            Job::Join { layer, .. } => Some(*layer),
            Job::Final(_) => None,
        }
    }
}

/// An edge of the job graph (`docs/spec/orchestration.md` §3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Edge {
    /// A block of several batches to the leaf of one of them.
    E1,
    /// A block of one batch to its leaf.
    E2,
    /// A block to the join closing it: its statement and key.
    E3,
    /// A node proof to the join taking it.
    E4,
    /// The top proof to `Final`.
    E5,
}

/// What a node proof lists, in order (`docs/spec/orchestration.md` §3.1):
/// the blocks it claims, then the one block it carries open, if any.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Content {
    pub claims: Vec<usize>,
    pub open: Option<Open>,
}

/// A block a node carries open: the segments of its batches `from … to − 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Open {
    pub block: usize,
    pub from: usize,
    pub to: usize,
}
