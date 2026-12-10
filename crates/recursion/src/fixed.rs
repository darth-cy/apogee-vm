//! The fixed tree (`docs/spec/orchestration.md` §3.1): a function of the
//! blocks' batch counts and the join's fan-in `F` alone.
//!
//! The leaves are the workload's batches in submission order, one leaf a
//! batch. While a level has more than one proof, the next is made from it
//! `F` at a time, in order: a group of two or more is one join, a group of
//! one, only ever a level's last, is passed up unjoined. A workload of one
//! leaf is joined alone, since every block closes in a join. A block closes
//! in the lowest join whose run covers every leaf of it, never in a leaf.

use std::fmt;

/// A proof of the tree: a leaf, by its place among the workload's leaves,
/// or a join, by its place in [`FixedTree::joins`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Proof {
    Leaf(u64),
    Join(usize),
}

/// One join of the fixed tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Join {
    /// Its level: 1 above the leaves, and so on.
    pub level: u32,
    /// Its place among its level's joins.
    pub index: usize,
    /// Its children, consecutive proofs of the levels below, in order.
    pub children: Vec<Proof>,
    /// Its layer: one more than its highest child's, a leaf's 1.
    pub layer: u32,
    /// The leaves its run covers, `[first, end)`.
    pub covers: [u64; 2],
    /// The blocks it closes, in submission order: each block whose leaves it
    /// covers and none of its join children does.
    pub closes: Vec<u64>,
}

/// Why no tree forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixedError {
    /// No leaf: a workload of no block, or a block of no batch.
    NoLeaf,
    /// A fan-in below 2.
    FanIn(u32),
    /// The top's layer would pass `constants::MAX_LAYER`'s 255 node layers.
    Layers(u32),
}

impl fmt::Display for FixedError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            FixedError::NoLeaf => write!(f, "a tree of no leaf, or a block of no batch"),
            FixedError::FanIn(n) => write!(f, "a join's fan-in is at least 2, not {n}"),
            FixedError::Layers(l) => write!(f, "the top would be at layer {l}, past 255"),
        }
    }
}

impl std::error::Error for FixedError {}

/// The most layers a node proof may be at (`docs/spec/recursion.md` §1.4).
pub const MAX_NODE_LAYER: u32 = 255;

/// The fixed tree over a workload's leaves (`docs/spec/orchestration.md`
/// §3.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedTree {
    /// Block `b`'s leaves are `first[b] … first[b + 1] − 1`; the last entry
    /// is the leaf count.
    first: Vec<u64>,
    f: u32,
    joins: Vec<Join>,
}

impl FixedTree {
    /// The tree over blocks of `batches[b]` batches each, in submission
    /// order, at fan-in `f`.
    pub fn new(batches: &[u64], f: u32) -> Result<FixedTree, FixedError> {
        if f < 2 {
            return Err(FixedError::FanIn(f));
        }
        if batches.is_empty() || batches.contains(&0) {
            return Err(FixedError::NoLeaf);
        }
        let mut first = Vec::with_capacity(batches.len() + 1);
        let mut at = 0u64;
        for &n in batches {
            first.push(at);
            at += n;
        }
        first.push(at);
        let leaves = at;
        let fan = f as usize;

        // A proof of a level: what it is, its layer and its run.
        let mut level: Vec<(Proof, u32, [u64; 2])> = (0..leaves)
            .map(|i| (Proof::Leaf(i), 1, [i, i + 1]))
            .collect();
        let mut joins: Vec<Join> = Vec::new();
        let mut depth = 0u32;
        // A workload of one leaf: its leaf joined alone.
        let single = leaves == 1;
        while level.len() > 1 || (single && joins.is_empty()) {
            depth += 1;
            let mut next = Vec::with_capacity(level.len().div_ceil(fan));
            for (index, group) in level.chunks(fan).enumerate() {
                if group.len() == 1 && !single {
                    next.push(group[0]);
                    continue;
                }
                let layer = 1 + group.iter().map(|g| g.1).max().unwrap_or(0);
                if layer > MAX_NODE_LAYER {
                    return Err(FixedError::Layers(layer));
                }
                let covers = [group[0].2[0], group[group.len() - 1].2[1]];
                let id = joins.len();
                joins.push(Join {
                    level: depth,
                    index,
                    children: group.iter().map(|g| g.0).collect(),
                    layer,
                    covers,
                    closes: Vec::new(),
                });
                next.push((Proof::Join(id), layer, covers));
            }
            level = next;
        }
        let mut tree = FixedTree { first, f, joins };
        tree.place_closings();
        Ok(tree)
    }

    /// Each block closed in the lowest join whose run covers every leaf of
    /// it: a join covering it whose join children do not.
    fn place_closings(&mut self) {
        for id in 0..self.joins.len() {
            let [s, e] = self.joins[id].covers;
            let mut closes = Vec::new();
            // The blocks whose leaves all lie in `[s, e)`.
            let mut b = self.block_of(s);
            if self.first[b] < s {
                b += 1;
            }
            while b + 1 < self.first.len() && self.first[b + 1] <= e {
                let (lo, hi) = (self.first[b], self.first[b + 1] - 1);
                let below = self.joins[id].children.iter().any(|c| match *c {
                    Proof::Join(j) => {
                        let [cs, ce] = self.joins[j].covers;
                        cs <= lo && hi < ce
                    }
                    Proof::Leaf(_) => false,
                });
                if !below {
                    closes.push(b as u64);
                }
                b += 1;
            }
            self.joins[id].closes = closes;
        }
    }

    /// The block whose leaves hold leaf `leaf`.
    pub fn block_of(&self, leaf: u64) -> usize {
        // The last block whose first leaf is at most `leaf`.
        self.first[..self.first.len() - 1].partition_point(|&x| x <= leaf) - 1
    }

    /// Leaf `j` of block `b`: its place among the workload's leaves.
    pub fn leaf(&self, block: u64, batch: u64) -> Option<u64> {
        let b = usize::try_from(block).ok()?;
        let first = *self.first.get(b)?;
        let end = *self.first.get(b + 1)?;
        (first + batch < end).then_some(first + batch)
    }

    /// The workload's leaves.
    pub fn leaves(&self) -> u64 {
        *self.first.last().expect("a tree has a block")
    }

    /// The blocks.
    pub fn blocks(&self) -> u64 {
        (self.first.len() - 1) as u64
    }

    /// The fan-in it was built at.
    pub fn fan_in(&self) -> u32 {
        self.f
    }

    /// Its joins, by level and then in order: every join after its join
    /// children.
    pub fn joins(&self) -> &[Join] {
        &self.joins
    }

    /// The top: the last join, which covers every leaf.
    pub fn top(&self) -> usize {
        self.joins.len() - 1
    }

    /// The joins each level makes, from level 1.
    pub fn joins_by_level(&self) -> Vec<u64> {
        let mut out: Vec<u64> = Vec::new();
        for j in &self.joins {
            let l = j.level as usize;
            if out.len() < l {
                out.resize(l, 0);
            }
            out[l - 1] += 1;
        }
        out
    }
}

/// The joins a level of `n > 1` proofs makes at fan-in `f`, and the proofs it
/// passes up (`docs/spec/orchestration.md` §3.1): `n = qF + r`, `q + [r ≥ 2]`
/// joins and `q + [r > 0]` proofs up. The count `docs/spec/proof.md` §11.2's
/// error takes, and [`FixedTree::new`]'s.
pub fn level_counts(n: u64, f: u32) -> (u64, u64) {
    let f = u64::from(f);
    let (q, r) = (n / f, n % f);
    (q + u64::from(r >= 2), q + u64::from(r > 0))
}

/// The joins a tree of `leaves` leaves makes at fan-in `f`, counted level by
/// level ([`level_counts`]); a tree of one leaf makes one.
pub fn join_count(leaves: u64, f: u32) -> u64 {
    if leaves == 1 {
        return 1;
    }
    let (mut n, mut joins) = (leaves, 0u64);
    while n > 1 {
        let (j, up) = level_counts(n, f);
        joins += j;
        n = up;
    }
    joins
}
