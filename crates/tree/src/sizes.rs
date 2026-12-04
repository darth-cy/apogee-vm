//! A deployment's sizes and a server's parameters
//! (`docs/spec/orchestration.md` §4, §4.4, §7.1): the ceilings the startup
//! check holds a server to, and the check itself.
//!
//! Each size is a ceiling for one frozen deployment, recorded with it: a
//! shard's measured on shards built to reach it, a batch's derived from the
//! format over every batch the deployment admits, which measurement confirms
//! and never sets. Nothing here measures; [`Sizes::derive`] derives.

use std::fmt;

/// A deployment's sizes, in bytes (`docs/spec/orchestration.md` §7.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sizes {
    /// The most threads rayon's pool had as they were measured: a server's
    /// pool may have no more (§4.4).
    pub threads: usize,
    /// `W₁`: one supported shard in pass 1.
    pub w1: u64,
    /// `W`: one supported shard in pass 2, its held part included.
    pub w: u64,
    /// `H`: one supported shard's held part.
    pub h: u64,
    /// `E`: the rest of a block slot.
    pub e: u64,
    /// `O_K`: an opening of at most `K` supported shards beside their held
    /// parts, derived over every legal batch.
    pub o_k: u64,
    /// `P`: a handed-over batch's bytes, derived over every legal batch.
    pub p: u64,
    /// `R_L(s)` at `s = 1, 2, …`: a leaf job at `s` shards in flight.
    pub r_l: Vec<u64>,
    /// `R_J(s)` at `s = 1, 2, …`: a join job.
    pub r_j: Vec<u64>,
    /// `D`: what a server loads once.
    pub d: u64,
}

impl Sizes {
    /// `RAM_slot = E + max(s·W₁, s·W + 2K·H + O_K)` (§4.1): a block slot at
    /// `K = k` and `s` shards in flight, in either pass; `None` past `u64`.
    pub fn ram_slot(&self, k: u32, s: usize) -> Option<u64> {
        let s = s as u64;
        let pass1 = s.checked_mul(self.w1)?;
        let pass2 = s
            .checked_mul(self.w)?
            .checked_add(2u64.checked_mul(u64::from(k))?.checked_mul(self.h)?)?
            .checked_add(self.o_k)?;
        self.e.checked_add(pass1.max(pass2))
    }

    /// `R_L(s)`, where measured.
    pub fn leaf(&self, s: usize) -> Option<u64> {
        s.checked_sub(1).and_then(|i| self.r_l.get(i)).copied()
    }

    /// `R_J(s)`, where measured.
    pub fn join(&self, s: usize) -> Option<u64> {
        s.checked_sub(1).and_then(|i| self.r_j.get(i)).copied()
    }
}

/// A server's parameters (`docs/spec/orchestration.md` §4), preloaded and
/// held to its machine once, as it starts. Each count is at least 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerParams {
    /// `B`: block slots, blocks proved at once.
    pub b: usize,
    /// `s`: a block slot's shards in flight, in each pass.
    pub s: usize,
    /// `n_L` and `s_L`: leaf slots, and a leaf's shards in flight.
    pub n_l: usize,
    pub s_l: usize,
    /// `Q`: the handover queue's bound, in bytes.
    pub q: u64,
    /// `n_J` and `s_J`: join slots, and a join's shards in flight.
    pub n_j: usize,
    pub s_j: usize,
    /// `reserve`: the memory beside the slots and the queue, in bytes.
    pub reserve: u64,
}

/// Why a server does not start (`docs/spec/orchestration.md` §4.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StartError {
    /// A count of zero: `B`, `s`, `n_L`, `s_L`, `n_J` or `s_J`.
    Zero(&'static str),
    /// The machine's memory does not read.
    Memory,
    /// Stage 1 needs `need` bytes, `B·RAM_slot + Q + n_L·R_L(s_L) +
    /// reserve`, past the machine's `memory` (`None`: past `u64`).
    Stage1 { need: Option<u64>, memory: u64 },
    /// Stage 2 needs `need` bytes, `n_J·R_J(s_J) + reserve`, past `memory`.
    Stage2 { need: Option<u64>, memory: u64 },
    /// `Q` below `P`: a legal batch would not fit an empty queue.
    Queue { q: u64, p: u64 },
    /// `reserve` below `D`.
    Reserve { reserve: u64, d: u64 },
    /// No size measured at the shards in flight the parameters read: `R_L`
    /// at `s_L` or `R_J` at `s_J`.
    Unmeasured { size: &'static str, s: usize },
    /// The pool has more threads than the sizes were measured with.
    Threads { pool: usize, measured: usize },
    /// The deployment's node setups do not build.
    Nodes(String),
}

impl fmt::Display for StartError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            StartError::Zero(what) => write!(f, "{what} is at least 1"),
            StartError::Memory => write!(f, "the machine's memory does not read"),
            StartError::Stage1 { need, memory } => match need {
                Some(n) => write!(f, "stage 1 needs {n} bytes, past the machine's {memory}"),
                None => write!(f, "stage 1 needs more than 2^64 bytes"),
            },
            StartError::Stage2 { need, memory } => match need {
                Some(n) => write!(f, "stage 2 needs {n} bytes, past the machine's {memory}"),
                None => write!(f, "stage 2 needs more than 2^64 bytes"),
            },
            StartError::Queue { q, p } => {
                write!(
                    f,
                    "the queue's {q} bytes are below P, {p}: a batch would not fit"
                )
            }
            StartError::Reserve { reserve, d } => {
                write!(f, "the reserve's {reserve} bytes are below D, {d}")
            }
            StartError::Unmeasured { size, s } => {
                write!(f, "{size} is not measured at {s} shards in flight")
            }
            StartError::Threads { pool, measured } => write!(
                f,
                "the pool has {pool} threads, more than the sizes were measured with, {measured}"
            ),
            StartError::Nodes(why) => write!(f, "the deployment's nodes: {why}"),
        }
    }
}

impl std::error::Error for StartError {}

/// The startup check (`docs/spec/orchestration.md` §4.4): `params` held to a
/// machine of `memory` bytes whose pool has `threads` threads, under `sizes`
/// at `K = k`. Each stage must fit the whole machine on its own, as one stage
/// at a time lets it:
///
/// ```text
/// stage 1    B·RAM_slot + Q + n_L·R_L(s_L) + reserve  ≤  memory
/// stage 2                 n_J·R_J(s_J) + reserve  ≤  memory
/// ```
///
/// and `Q ≥ P` and `reserve ≥ D`. A count of zero, a size not measured where
/// the parameters read one, and a pool larger than the sizes' are refused
/// first.
pub fn check(
    sizes: &Sizes,
    k: u32,
    params: &ServerParams,
    memory: u64,
    threads: usize,
) -> Result<(), StartError> {
    for (count, name) in [
        (params.b, "B"),
        (params.s, "s"),
        (params.n_l, "n_L"),
        (params.s_l, "s_L"),
        (params.n_j, "n_J"),
        (params.s_j, "s_J"),
    ] {
        if count == 0 {
            return Err(StartError::Zero(name));
        }
    }
    if threads > sizes.threads {
        return Err(StartError::Threads {
            pool: threads,
            measured: sizes.threads,
        });
    }
    sizes.leaf(params.s_l).ok_or(StartError::Unmeasured {
        size: "R_L",
        s: params.s_l,
    })?;
    sizes.join(params.s_j).ok_or(StartError::Unmeasured {
        size: "R_J",
        s: params.s_j,
    })?;
    if params.q < sizes.p {
        return Err(StartError::Queue {
            q: params.q,
            p: sizes.p,
        });
    }
    if params.reserve < sizes.d {
        return Err(StartError::Reserve {
            reserve: params.reserve,
            d: sizes.d,
        });
    }
    let [stage1, stage2] = stage_needs(sizes, k, params);
    if stage1.is_none_or(|need| need > memory) {
        return Err(StartError::Stage1 {
            need: stage1,
            memory,
        });
    }
    if stage2.is_none_or(|need| need > memory) {
        return Err(StartError::Stage2 {
            need: stage2,
            memory,
        });
    }
    Ok(())
}

/// The startup check's two sides at `params` (`docs/spec/orchestration.md`
/// §4.4): stage 1's `B·RAM_slot + Q + n_L·R_L(s_L) + reserve` and stage 2's
/// `n_J·R_J(s_J) + reserve`, what each stage holds at the most; `None` for a
/// side past `u64`, or whose size `sizes` has not at the parameters' `s`.
pub fn stage_needs(sizes: &Sizes, k: u32, params: &ServerParams) -> [Option<u64>; 2] {
    let stage1 = sizes.leaf(params.s_l).and_then(|r_l| {
        sizes
            .ram_slot(k, params.s)?
            .checked_mul(params.b as u64)?
            .checked_add(params.q)?
            .checked_add(r_l.checked_mul(params.n_l as u64)?)?
            .checked_add(params.reserve)
    });
    let stage2 = sizes.join(params.s_j).and_then(|r_j| {
        r_j.checked_mul(params.n_j as u64)?
            .checked_add(params.reserve)
    });
    [stage1, stage2]
}

/// Why a deployment's sizes are not derived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeriveError {
    /// No circuit proves `family` at `height`: not a supported pair.
    NoCircuit { family: u32, height: u32 },
    /// A kind whose shape has no root level the opening plans.
    NoRoot(verifier_core::Kind),
    /// The leaf class's statement does not register or has no shape.
    Leaf(String),
}

impl fmt::Display for DeriveError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            DeriveError::NoCircuit { family, height } => {
                write!(f, "no circuit proves family {family} at height {height}")
            }
            DeriveError::NoRoot(kind) => write!(f, "{kind:?} has no root level"),
            DeriveError::Leaf(why) => write!(f, "the leaf class: {why}"),
        }
    }
}

impl std::error::Error for DeriveError {}

/// What a deployment's measurements give the derivation
/// (`docs/spec/orchestration.md` §7.1): each per-shard ceiling, `E`, `D`,
/// `R_J` at each `s`, and the parts of a leaf job no format model bounds —
/// the largest guest key and the plan's native run — all measured on the dev
/// box.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Measured {
    pub threads: usize,
    pub w1: u64,
    pub w: u64,
    pub h: u64,
    pub e: u64,
    pub d: u64,
    /// A leaf job's largest guest key and its plan's native run.
    pub leaf_extra: u64,
    /// `R_J(s)` at `s = 1, 2, …`.
    pub r_j: Vec<u64>,
}

impl Sizes {
    /// The deployment's sizes (`docs/spec/orchestration.md` §7.1): its
    /// measurements, and `P`, `O_K` and `R_L` derived from the format at its
    /// supported pairs and `K` ([`crate::derive`]): `P` and `O_K` upper bounds
    /// over every legal batch, and `R_L(s)` for `s` from 1 to the leaf's
    /// statement's shards, `P`, the leaf class's advice windows, the leaf's
    /// node prover by the streaming prover's model at `s`, and the measured
    /// rest.
    pub fn derive(
        pairs: &[(u32, u32)],
        k: u32,
        leaf: recursion::class::Class,
        measured: &Measured,
    ) -> Result<Sizes, DeriveError> {
        let batch = crate::derive::derive_batch(pairs, k)?;
        let shards = leaf
            .shape()
            .ok_or(DeriveError::Leaf(
                "the leaf class has no statement shape".into(),
            ))?
            .len();
        let r_l = (1..=shards)
            .map(|s| {
                Ok(batch
                    .p
                    .saturating_add(leaf.advice_bytes())
                    .saturating_add(crate::derive::leaf_prover(leaf, s)?)
                    .saturating_add(measured.leaf_extra))
            })
            .collect::<Result<Vec<u64>, DeriveError>>()?;
        Ok(Sizes {
            threads: measured.threads,
            w1: measured.w1,
            w: measured.w,
            h: measured.h,
            e: measured.e,
            o_k: batch.o_k,
            p: batch.p,
            r_l,
            r_j: measured.r_j.clone(),
            d: measured.d,
        })
    }
}
