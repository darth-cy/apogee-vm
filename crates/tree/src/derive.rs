//! A batch's sizes derived from the format (`docs/spec/orchestration.md`
//! §7.1, "A batch's sizes are derived"): upper bounds over **every legal
//! batch** — any mix of the supported pairs, in any order, of any length from
//! 1 to `K` — never a measurement of some.
//!
//! - **`P`**, a handed-over batch's [`prover::BatchReady::bytes`]: `K` times
//!   the largest supported shard's proof and position, each length its
//!   family's circuit fixes ([`gkr_lengths`]); the opening's proof at the
//!   layout bound, its root's messages at the bound's counts and every later
//!   fold and the terminal exact at each root class of the class set
//!   (`pcs_verify::params::tail_of`), the Rice-coded response at its longest
//!   code; both strings at `PUBLIC_PAYLOAD_BYTES`; and the fixed fields. Every
//!   buffer is counted at `max(2·len, 8)` elements, the most a buffer grown by
//!   doubling allocates for `len`.
//! - **`O_K`**: the opening model at the layout bound,
//!   `pcs::open_bytes_bound`, with what the prover's allowance adds of what the
//!   model leaves out (`prover::LEFT_OUT_PER_BLOCK`, `LEFT_OUT_PER_PIECE`) at
//!   the bound's counts, and the opening's proof.
//! - **`R_L(s)`**: `P`, the leaf class's advice windows, the leaf's node
//!   prover at `s` shards in flight by the streaming prover's model at the
//!   leaf class's statement, and what is measured beside them.

use std::mem::size_of;

use constraints::CircuitArtifact;
use field::{Fp, Fp2};
use pcs::{open_bytes_bound, RootBound};
use pcs_verify::params::{
    tail_of, Level, Method, Schedule, Shape, D_C, D_F2, GROUPING, SETUP_VARS,
};
use pcs_verify::proof::{Fold, Stage};
use pcs_verify::verify::{
    isqrt, levels as range_levels, rice_k, successor_shape, tree as range_tree,
};
use prover::{BatchReady, Position, LEFT_OUT_PER_BLOCK, LEFT_OUT_PER_PIECE};
use recursion::class::Class;
use recursion::classes::{open_matrix, Bounds, Parts};
use sumcheck::SumcheckProof;
use verifier_core::{Kind, ShardProof, VmConfig};

use crate::sizes::DeriveError;

/// A buffer of `len` elements of `T` at the most it allocates: grown by
/// doubling, below `2·len`, or the allocator's least.
pub fn buf<T>(len: usize) -> u64 {
    match len {
        0 => 0,
        n => ((2 * n).max(8) * size_of::<T>()) as u64,
    }
}

/// A buffer of `count` buffers of `each` elements of `T` each.
pub fn bufs<T>(count: usize, each: usize) -> u64 {
    buf::<Vec<T>>(count) + count as u64 * buf::<T>(each)
}

/// A commitment of `columns` columns of a shard of `shape`, formed under its
/// root level: a payload per outer slice.
fn commitment(shape: &Shape, columns: usize) -> u64 {
    match columns {
        0 => 0,
        c => {
            let (count, each) = shape.commitment_shape(c);
            bufs::<Fp>(count, each)
        }
    }
}

/// A shard proof's lengths, as its family's circuit fixes them and the GKR
/// verifier holds them (`gkr_verify::verify`, `docs/spec/proof.md` §9): its
/// outputs, and per transition its rounds and its final evaluations.
pub fn gkr_lengths(artifact: &CircuitArtifact) -> (usize, Vec<(usize, usize)>) {
    let layers = (0..artifact.depth())
        .map(|k| {
            let width = artifact.layer_width(k) as usize;
            let claims = match artifact.layers[k].halving {
                true => 2 * width,
                false => width,
            };
            (artifact.layer_vars(k + 1) as usize, claims)
        })
        .collect();
    (artifact.outputs.len(), layers)
}

/// The most a shard proof of `artifact`'s circuit holds in a handed-over
/// batch: what `BatchReady::bytes` counts of it, each buffer at its most.
pub fn shard_proof_bytes(artifact: &CircuitArtifact) -> u64 {
    let shape = Kind::of(artifact).shape();
    let (outputs, layers) = gkr_lengths(artifact);
    let mut bytes = buf::<Fp2>(outputs)
        + commitment(&shape, artifact.witness.len())
        + buf::<SumcheckProof>(layers.len());
    for (rounds, claims) in layers {
        bytes += buf::<[Fp2; 4]>(rounds) + buf::<Fp2>(claims);
    }
    bytes
}

/// The most a statement position of `artifact`'s family holds in a
/// handed-over batch: its memory commitment.
pub fn position_bytes(artifact: &CircuitArtifact) -> u64 {
    commitment(&Kind::of(artifact).shape(), artifact.memory.len())
}

/// A range tree's stages under digit base `2^log_b`, over `mu` variables.
fn range_proof(log_b: u32, s_max: bool, mu: usize) -> u64 {
    let fans = range_tree(log_b);
    let counts = range_levels(log_b);
    let mut bytes = buf::<Stage>(fans.len());
    for (i, &fan) in fans.iter().enumerate() {
        let last = i + 1 == fans.len();
        bytes += bufs::<Fp2>(mu, (fan + 1).max(2));
        bytes += buf::<Fp2>(match last {
            true => 1 + s_max as usize,
            false => counts[i + 1],
        });
    }
    bytes
}

/// The fold messages every fold sends whatever its opening and successor: its
/// range tree, its fused sumcheck of `mu` rounds of degree 3 and its setup
/// scan.
fn fold_tail(log_b: u32, s_max: bool, mu: usize) -> u64 {
    range_proof(log_b, s_max, mu) + bufs::<Fp2>(mu, 3) + bufs::<Fp2>(SETUP_VARS, 2)
}

/// The root fold of every legal batch at its most: its levels' fields that
/// its messages read, and its counts at the layout bound.
#[derive(Clone, Debug)]
struct Root {
    /// Each supported kind's root level.
    levels: Vec<Level>,
    /// The opening slices and their payload's length, at the bound's blocks.
    opens: usize,
    open_len: usize,
    /// The model's root at the bound.
    memory: RootBound,
    /// The pieces the prover's allowance counts at the root: its groups, its
    /// slices and its opening slices.
    pieces: u64,
}

impl Root {
    fn new(kinds: &[Kind], k: usize) -> Result<Root, DeriveError> {
        let mut levels = Vec::with_capacity(kinds.len());
        let mut parts = Vec::with_capacity(kinds.len());
        for kind in kinds {
            let level = kind.shape().root().ok_or(DeriveError::NoRoot(*kind))?;
            if level.method == Method::Trace {
                return Err(DeriveError::NoRoot(*kind));
            }
            levels.push(level);
            parts.push(Parts::of(kind).ok_or(DeriveError::NoRoot(*kind))?);
        }
        let most = |f: fn(&Parts) -> usize| parts.iter().map(f).max().unwrap_or(0);
        let blocks = k * most(|p| p.blocks);
        let (mut opens, mut open_len) = (0, 0);
        for l in &levels {
            let (o, n_d) = open_matrix(l, blocks);
            opens = opens.max(o);
            open_len = open_len.max(if l.compress { D_F2 } else { n_d * D_C });
        }
        let bounds = Bounds::new(kinds, k);
        let groups = kinds
            .iter()
            .map(|kd| kd.columns.iter().filter(|&&c| c > 0).count())
            .max()
            .unwrap_or(0);
        let response = kinds
            .iter()
            .zip(&levels)
            .map(|(kd, l)| {
                let g = kd.columns.iter().filter(|&&c| c > 0).count();
                (g * l.m * l.src_digits * l.d_a) as u64
            })
            .max()
            .unwrap_or(0);
        let per_block = levels
            .iter()
            .map(|l| (l.d_op() * (8 + l.open_digits)) as u64)
            .max()
            .unwrap_or(0);
        let mut log_b: Vec<u32> = levels.iter().map(|l| l.log_b).collect();
        log_b.sort_unstable();
        log_b.dedup();
        let memory = RootBound {
            blocks: blocks as u64,
            len: bounds.len as u64,
            z: (k * most(|p| p.z + p.plane)) as u64,
            response: k as u64 * response,
            per_block,
            euclid: levels.iter().any(|l| l.s_max.is_some()),
            log_b,
        };
        let pieces = (k * groups + k * most(|p| p.slices) + opens) as u64;
        Ok(Root {
            levels,
            opens,
            open_len,
            memory,
            pieces,
        })
    }
}

/// A root class's schedule after the root: its later folds and terminal,
/// which are the class's alone.
fn tail(mu: u32) -> Option<Schedule> {
    let (levels, terminal) = tail_of(1usize << mu)?;
    Some(Schedule {
        shapes: Vec::new(),
        grouping: GROUPING,
        groups: Vec::new(),
        levels,
        terminal,
    })
}

/// The most an opening's proof holds at root class `2^mu` for a root within
/// `root`, each buffer at its most: what `BatchReady::bytes` counts of it.
fn opening_proof(root: &Root, mu: u32) -> Option<u64> {
    let s = tail(mu)?;
    let class = 1usize << mu;
    let mu = mu as usize;
    let mut bytes = buf::<Fold>(s.folds());
    // The root: its opening slices at the bound, its successor at its class,
    // and the largest range tree any root level makes.
    let (count, each) = successor_shape(&s, 0, class);
    bytes += bufs::<Fp>(root.opens, root.open_len) + bufs::<Fp>(count, each);
    bytes += root
        .levels
        .iter()
        .map(|l| fold_tail(l.log_b, l.s_max.is_some(), mu))
        .max()
        .unwrap_or(0);
    // Every later fold, exact.
    let (mut mu_in, mut last_class) = (mu, class);
    for h in 1..s.folds() {
        let parts = s.parts(h);
        let l = parts[0].0;
        let lay = pcs_verify::relation::Layout::new(&parts);
        let mu_h = lay.vars();
        if l.method == Method::Trace {
            bytes += bufs::<Fp2>(mu_in - 1, 2);
        }
        let open_len = if l.compress { D_F2 } else { l.n_d * D_C };
        let (count, each) = successor_shape(&s, h, lay.class());
        bytes += bufs::<Fp>(lay.opens.len(), open_len) + bufs::<Fp>(count, each);
        bytes += fold_tail(l.log_b, l.s_max.is_some(), mu_h);
        (mu_in, last_class) = (mu_h, lay.class());
    }
    // The terminal: its tensor reduction, partials, response at its longest
    // Rice code, quotients, scan and merge.
    let tm = &s.terminal;
    let d = tm.d_a;
    let n = tm.m * tm.d_a;
    let k = rice_k(tm) as usize;
    let max_unary = ((2 * isqrt(n as u128 * tm.s_max)) >> k) as usize + n;
    bytes += bufs::<Fp2>(mu_in - 1, 2)
        + bufs::<Fp>(last_class.div_ceil(d * tm.m), d)
        + buf::<u8>((n * (1 + k) + max_unary).div_ceil(8))
        + bufs::<Fp>(tm.n_a + 1, d - 1)
        + 2 * bufs::<Fp2>(SETUP_VARS, 2);
    Some(bytes)
}

/// What the prover's opening allowance adds of what the model leaves out, at
/// root class `2^mu` for a root within `root`.
fn left_out(root: &Root, mu: u32) -> Option<u64> {
    let s = tail(mu)?;
    let mut bytes = LEFT_OUT_PER_BLOCK * root.memory.blocks + LEFT_OUT_PER_PIECE * root.pieces;
    for h in 1..s.folds() {
        let lay = pcs_verify::relation::Layout::new(&s.parts(h));
        let pieces = (lay.groups.len() + lay.slices.len() + lay.opens.len()) as u64;
        bytes += LEFT_OUT_PER_BLOCK * lay.blocks as u64 + LEFT_OUT_PER_PIECE * pieces;
    }
    Some(bytes)
}

/// A batch's opening at its most over every legal batch of at most `k`
/// shards of `kinds`, over the root classes of the class set's conservative
/// superset (`recursion::classes::Bounds`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpeningBounds {
    /// Its proof, as `BatchReady::bytes` counts it.
    pub proof: u64,
    /// The prover's opening allowance: the model and what it leaves out.
    pub allowance: u64,
    /// The root classes `μ` it ranged over.
    pub mu: (u32, u32),
}

/// [`OpeningBounds`] of batches of at most `k` shards of `kinds`.
pub fn opening_bounds(kinds: &[Kind], k: usize) -> Result<OpeningBounds, DeriveError> {
    let root = Root::new(kinds, k)?;
    let bounds = Bounds::new(kinds, k);
    let (mut proof, mut allowance) = (0u64, 0u64);
    for mu in bounds.mu.0..=bounds.mu.1 {
        // A class no schedule plans is no legal batch's.
        let (Some(p), Some(m), Some(l)) = (
            opening_proof(&root, mu),
            open_bytes_bound(&root.memory, mu),
            left_out(&root, mu),
        ) else {
            continue;
        };
        proof = proof.max(p);
        allowance = allowance.max(m + l);
    }
    Ok(OpeningBounds {
        proof,
        allowance,
        mu: bounds.mu,
    })
}

/// The derived batch sizes of a deployment of `pairs` at `K = k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Derived {
    /// `P`.
    pub p: u64,
    /// `O_K`: the allowance and the opening's proof.
    pub o_k: u64,
    /// The opening's own bounds.
    pub opening: OpeningBounds,
    /// The largest supported shard's proof and position.
    pub shard: u64,
}

/// The circuit of `(family, height)`, the registry's.
fn artifact(family: u32, height: u32) -> Result<CircuitArtifact, DeriveError> {
    if !height.is_power_of_two() {
        return Err(DeriveError::NoCircuit { family, height });
    }
    constraints::family_circuit(family, height.trailing_zeros())
        .map(|c| c.artifact)
        .ok_or(DeriveError::NoCircuit { family, height })
}

/// `P` and `O_K` of a deployment of `pairs` at `K = k`
/// (`docs/spec/orchestration.md` §7.1).
pub fn derive_batch(pairs: &[(u32, u32)], k: u32) -> Result<Derived, DeriveError> {
    let k = k as usize;
    let mut kinds = Vec::with_capacity(pairs.len());
    let mut shard = 0u64;
    for &(family, height) in pairs {
        let a = artifact(family, height)?;
        kinds.push(Kind::of(&a));
        shard = shard.max(shard_proof_bytes(&a) + position_bytes(&a));
    }
    let opening = opening_bounds(&kinds, k)?;
    let strings = 2 * buf::<u8>(constants::guest_memory::PUBLIC_PAYLOAD_BYTES as usize);
    let p = size_of::<BatchReady>() as u64
        + buf::<ShardProof>(k)
        + buf::<Position>(k)
        + k as u64 * shard
        + opening.proof
        + strings;
    Ok(Derived {
        p,
        o_k: opening.allowance + opening.proof,
        opening,
        shard,
    })
}

/// The leaf's node prover at `s` shards in flight, by the streaming prover's
/// model at the leaf class's statement (`docs/spec/orchestration.md` §1.1,
/// §7.1): its shards in flight beside the held ones, its one batch's opening
/// allowance, and every shard of its statement held, the statement being one
/// batch.
pub fn leaf_prover(class: Class, s: usize) -> Result<u64, DeriveError> {
    let config = VmConfig {
        families: class.config(),
        bytecode_size_words: class.params().bytecode_size_words,
    };
    let families = prover::register(&config).map_err(|e| DeriveError::Leaf(e.to_string()))?;
    let counts: Vec<u32> = class.profile().families.iter().map(|f| f.2).collect();
    let shape = class.shape().ok_or(DeriveError::Leaf(
        "the leaf class has no statement shape".into(),
    ))?;
    Ok(
        prover::window_beside_held_of(&families, &config, &counts, s)
            .saturating_add(prover::opening_allowance(&shape))
            .saturating_add(prover::held_bytes_of(&families, &config, &counts)),
    )
}
