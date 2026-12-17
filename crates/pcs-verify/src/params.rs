//! Schedules: every parameter of one opening batch, from its shards' shapes.
//! `docs/spec/pcs.md` §5–§6.
//!
//! A shard's root level, which each of its commitments is formed under, is a
//! function of its shape alone ([`Shape::root`]), so a commitment is formed
//! before the batch that opens it is known. A schedule is a deterministic,
//! integer-only function of a batch's shapes, in order, so the prover and
//! the verifier derive the same one; everything after the root is a function
//! of the root successor's class `2^μ` alone, and a root level is still
//! chosen on v2.0.0's layout ([`v2_successor_len`]). It stays inside the
//! paper's analyzed family F1–F3 (Def. 9.2): levels 0 and 1 fold by direct
//! coefficient packing under coefficient-ℓ∞ bounds, every later level and the
//! terminal by evaluation trace under Euclidean bounds, every ring row is
//! checked by quotient lifting, and compression runs from the root and stops
//! at most once.
//!
//! Every Module-SIS rank comes from [`crate::table`] at its certified
//! collision bound; the search over block lengths and digit bases only trades
//! proof bytes against prover work and cannot affect soundness. A candidate
//! with a rank no table row covers, or a view past [`SETUP_LEN`], is not
//! admitted, and a batch with a level no admitted candidate fills is refused;
//! so is one whose schedule is past the Fiat–Shamir budget, (219) and (172)
//! ([`crate::budget`]), though no batch the tables plan has been found past
//! it (`docs/spec/pcs.md` §5.1).

use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use crate::budget::{Ledger, Refusal};
use crate::relation::{open_width, setup_len, slice_width, Layout, CHUNK};
use crate::ring::{digit_top, full_digits};
use crate::sample::Family;
use crate::table::{L2_64, LINF};

/// `[E : F_q]`.
pub const EXT: usize = 2;

/// The ring dimension of every outer (B) and opening (D) map.
pub const D_C: usize = 64;

/// The compression maps (paper §4.5, Table 10): rank one at these dimensions,
/// the first reading the image's binary digits, the second the first's.
pub const D_F1: usize = 32;
pub const D_F2: usize = 16;

/// Bits of a canonical residue, and so binary digits per compressed coefficient.
pub const Q_BITS: usize = 64;

/// Blocks per opening slice, at most: the opening matrix is applied to runs
/// of the partials' digits `ê` of this many blocks, each with its own image,
/// rows and payload (`docs/spec/pcs.md` §4). At the root a full run is as wide
/// as a full outer slice at `n_A = 1`: 22,528 elements of `R_64`.
pub const OPEN_SLICE: usize = 256;

/// The setup prefix every view of every schedule lies in, and so the one a
/// key carries, whatever its families and however its shards are batched
/// (`docs/spec/pcs.md` §2, §5). The root's widest `A` view on the menu, at
/// `m = 512`, is exactly this long.
pub const SETUP_LEN: usize = 1 << SETUP_VARS;

/// The variables of `S̃`, the setup prefix's multilinear extension: every
/// setup claim's point, and every setup sumcheck's rounds
/// (`docs/spec/pcs.md` §4.1, §7.3).
pub const SETUP_VARS: usize = 22;

/// The packing family at the root and level 1, and the trace family of every
/// later fold and the terminal (`log2 |C|` = 129.6 and 128.1).
pub const FAMILY_128: Family = Family {
    dim: 128,
    ones: 31,
    twos: 0,
};
pub const FAMILY_64: Family = Family {
    dim: 64,
    ones: 31,
    twos: 10,
};

/// The profile a batch is planned under (`docs/spec/pcs.md` §5, §9): Akita-R,
/// whose verifier reads no setup, or Akita-G, the wrap layer's, whose
/// verifier reads the setup and whose circuit pays for each setup ring
/// element it scans.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Profile {
    #[default]
    R,
    G,
}

impl Profile {
    /// Blocks per outer slice after the root, and per opening slice: 32 and
    /// [`OPEN_SLICE`] under Akita-R, 4 and 4 under Akita-G (§9).
    pub fn slices(self) -> (usize, usize) {
        match self {
            Profile::R => (32, OPEN_SLICE),
            Profile::G => (4, 4),
        }
    }

    /// What the tail weighs a fold by: its bytes, or its circuit's
    /// constraints.
    fn fold(self, l: &Level) -> usize {
        match self {
            Profile::R => level_bytes(l),
            Profile::G => Work::fold(&[(l, vec![l.blocks])]).constraints,
        }
    }

    /// What the tail weighs a terminal over `len` entries by.
    fn terminal(self, t: &Terminal, len: usize) -> usize {
        match self {
            Profile::R => terminal_bytes(t, len),
            Profile::G => Work::terminal(t, len).constraints,
        }
    }
}

/// Nonces a response stage may try before the prover gives up.
pub const NONCES: u32 = 1 << 8;

/// The Fiat–Shamir budget every schedule meets (`docs/spec/pcs.md` §5.1;
/// paper Def. 9.2, (219)): `(Q_MAX + 1)·ε_int ≤ 2^−LAMBDA_FS`. A classical
/// prover making at most `Q_MAX` calls to the permutation in the
/// Fiat–Shamir namespace — the transcript's sponge and the challenge
/// streams, every nonce probe counted — then opens a false claim with
/// probability at most `2^−LAMBDA_FS` beside the Module-SIS advantages and
/// the setup's distance from uniform (Thm. 10.31). Fixed by the owner
/// (§5.1); no page fixed either value before.
pub const LAMBDA_FS: u32 = 40;
pub const Q_MAX: u128 = 1 << 64;

/// (172)'s polynomial, `T_poly(λ, N) = N^TREE_DEGREE`: every schedule's
/// extraction tree (220) is at most its explicit length to this power
/// (`docs/spec/pcs.md` §5.1). Fixed with the profile: any fixed degree meets
/// the paper's condition, and 128 is twice the largest `log Tree/log N_exp`
/// of any batch the tables plan, about 64.
pub const TREE_DEGREE: u32 = 128;

/// The root's source digits: four balanced base-`2^16` digits per value.
pub const ROOT_LOG: u32 = 16;
pub const ROOT_DIGITS: usize = 4;

/// The root's `b⋆ = 2^3`, at every shape: one range alphabet certifies every
/// group of a batch, and the successor's digits, at most `2^2`, are what level
/// 1 packs whatever the batch.
const ROOT_LOG_B: u32 = 3;

/// How a level reduces its claim to partial evaluations (paper §5.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    /// Direct coefficient packing with subring challenges.
    Pack,
    /// Tensor reduction, then trace-packed partials and full-ring challenges.
    Trace,
}

/// One fold: the commitment shape of its input and everything it sends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Level {
    pub method: Method,
    /// The inner (A) ring dimension.
    pub d_a: usize,
    pub family: Family,
    /// Ring elements per block.
    pub m: usize,
    /// Base-field entries of the input vector, and its blocks.
    pub input_len: usize,
    pub blocks: usize,
    /// Source digits: base `2^src_log`, `src_digits` per value; `src_log` 0 is
    /// the identity source of a recursive witness.
    pub src_log: u32,
    pub src_digits: usize,
    pub n_a: usize,
    pub n_b: usize,
    pub n_d: usize,
    /// `b⋆ = 2^log_b`: the successor's digit base and range alphabet.
    pub log_b: u32,
    /// Digits of a full-field coefficient, `⌈64 / log_b⌉`.
    pub open_digits: usize,
    /// Digits of a response coefficient.
    pub fold_digits: usize,
    /// Blocks per outer slice.
    pub slice_blocks: usize,
    /// Blocks per opening slice, the width at which `n_d` is ranked: the
    /// fold's blocks, at most [`OPEN_SLICE`] — `blocks.min(OPEN_SLICE)` after
    /// the root, and at a root group the batch's, every group's together
    /// ([`Group::level`]), not the group's own.
    pub open_blocks: usize,
    /// Whether this level's input payloads and opening payloads are compressed.
    pub compress: bool,
    /// The response's squared-norm bound on the Euclidean route.
    pub s_max: Option<u128>,
}

impl Level {
    /// Base-field coordinates of one partial evaluation.
    pub fn d_op(&self) -> usize {
        match self.method {
            Method::Pack => EXT * self.family.dim,
            Method::Trace => self.d_a,
        }
    }

    /// The stride `k·h_car` at which a packing challenge acts on the A ring.
    pub fn stride(&self) -> usize {
        match self.method {
            Method::Pack => self.d_a / self.family.dim,
            Method::Trace => 1,
        }
    }

    /// Base-field entries per block.
    pub fn block_len(&self) -> usize {
        self.d_a * self.m
    }

    /// The places a full-field value's `δ` digits take in a successor
    /// witness, `δ̂ = 2^⌈log₂ δ⌉`, the last `δ̂ − δ` padding
    /// (`docs/spec/pcs.md` §4, Alignment): 32 at `b⋆ = 2^3`, 16 at `2^4`,
    /// `2^5` and `2^6`. A commitment's views, and so a setup view's columns,
    /// keep `δ` (§3).
    pub fn places(&self) -> usize {
        self.open_digits.next_power_of_two()
    }
}

/// The terminal (paper §8.2): evaluation trace, revealed response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terminal {
    pub d_a: usize,
    pub family: Family,
    pub m: usize,
    pub n_a: usize,
    /// The revealed response's squared-norm bound.
    pub s_max: u128,
}

/// A shard's shape (`docs/spec/pcs.md` §5): its columns' variable count, at
/// least 12, and the column count of each of its nonempty column groups — each
/// separately committed — in layout order.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Shape {
    pub num_vars: u32,
    pub columns: Vec<usize>,
}

/// One opening group of a batch's root: every commitment of one shard, formed
/// under its root level, opened at its point and folded by one response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// The shard, an index into [`Schedule::shapes`].
    pub shard: usize,
    /// Its column groups, indices into the shard's `columns`: all of them.
    pub commitments: Range<usize>,
    /// The shard's root level with the group's own `input_len` and `blocks`
    /// and the batch's `open_blocks` and `n_d`. Every other field is the
    /// commitments' geometry, fixed when they were formed: `m`, `n_a`, `n_b`,
    /// `slice_blocks` and `fold_digits` are the shard's, never re-derived from
    /// the group's blocks.
    pub level: Level,
}

/// Every parameter of one opening batch (`docs/spec/pcs.md` §5): the root's
/// groups, each under its shard's root level, then every later fold and the
/// terminal, under its profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
    pub profile: Profile,
    /// The batch's shards' shapes, in order.
    pub shapes: Vec<Shape>,
    /// The root, level 0: a group a shard, in the batch's order.
    pub groups: Vec<Group>,
    /// Every fold after the root: `levels[0]` is level 1.
    pub levels: Vec<Level>,
    pub terminal: Terminal,
}

// ---------------------------------------------------------------------------
// Ranks
// ---------------------------------------------------------------------------

/// The least rank whose coefficient-ℓ∞ instance at `d` and bound `eta` stays
/// above the floor at `width` columns: from the first table row with bound at
/// least `eta`. `None` if no row covers the instance, which is a schedule this
/// table was not generated for, and refused.
pub fn try_linf_rank(d: usize, eta: u64, width: usize) -> Option<usize> {
    let (_, _, widths) = LINF.iter().find(|(rd, re, _)| *rd == d && *re >= eta)?;
    rank_of(widths, width)
}

/// The least rank of a Euclidean instance at `d = 64` with squared bound
/// `bound_sq`, or `None` if no row covers it.
pub fn try_l2_rank(bound_sq: u128, width: usize) -> Option<usize> {
    let key = 128 - bound_sq.saturating_sub(1).leading_zeros();
    let (_, widths) = L2_64.iter().find(|(k, _)| *k >= key)?;
    rank_of(widths, width)
}

/// A row lists the widest instance at each rank up to the cap, `2^26`
/// columns; a wider one has no rank.
fn rank_of(widths: &[u64], width: usize) -> Option<usize> {
    let at = widths.iter().position(|&w| w >= width as u64)?;
    Some(1 + at)
}

/// The least digit count whose balanced base-`2^log` interval holds
/// `±bound`, given `bound²`.
fn digits_covering(log: u32, bound_sq: u128) -> usize {
    (1..)
        .find(|&k| {
            let top = digit_top(log, k);
            top.checked_mul(top).is_none_or(|t| t >= bound_sq)
        })
        .expect("some digit count covers every bound")
}

/// The squared Hoeffding bound on one response coefficient, at failure
/// `2^-40` per coefficient over `coefs` of them: a coefficient is a sum of
/// `blocks·Σc²`-weighted terms of magnitude at most `src` under independent
/// uniform signs, so `t² = 2V·ln(2·coefs·2^40)`, with `ln 2` rounded up to
/// `7/10`.
fn hoeffding_sq(blocks: usize, family: Family, src: u128, coefs: usize) -> u128 {
    let var = blocks as u128 * family.l2_sq() as u128 * src * src;
    let log = 41 + usize::BITS - coefs.leading_zeros();
    (2 * var * log as u128 * 7).div_ceil(10)
}

// ---------------------------------------------------------------------------
// The rule
// ---------------------------------------------------------------------------

impl Shape {
    /// The root level every commitment of the shard is formed under
    /// (`docs/spec/pcs.md` §3, §5): packing at `d_A = 2048` over full-field
    /// sources, blocks within a column, each column group sliced on its own,
    /// its block length the admitted one with the shortest successor of the
    /// shard opened alone as v2.0.0 laid it out ([`v2_successor_len`]): R10
    /// moves no root level and no commitment.
    /// `None` for a shape out of range, or one no table row covers, which no
    /// registered shape is.
    pub fn root(&self) -> Option<Level> {
        if self.num_vars < 12 || self.columns.is_empty() || self.columns.contains(&0) {
            return None;
        }
        let rows = 1usize.checked_shl(self.num_vars)?;
        let len = self
            .columns
            .iter()
            .try_fold(0usize, |acc, &c| acc.checked_add(c.checked_mul(rows)?))?;
        let successor = |l: &Level| {
            let per_column = rows / l.block_len();
            let blocks: Vec<usize> = self.columns.iter().map(|c| c * per_column).collect();
            v2_successor_len(l, &blocks)
        };
        best(len, &[ROOT_LOG_B], successor, |m, log_b| {
            if m * 2048 > rows {
                return None;
            }
            // A balanced base-`2^16` source digit is at most `2^15`.
            let src = 1 << (ROOT_LOG - 1);
            level(
                len,
                Method::Pack,
                2048,
                FAMILY_128,
                m,
                ROOT_LOG,
                ROOT_DIGITS,
                src,
                log_b,
                true,
                Profile::R,
            )
        })
    }

    /// A commitment to `columns` of the shard's columns under its root level:
    /// its payload count, one per outer slice — none for no column — and each
    /// payload's length (`docs/spec/pcs.md` §3). Panics for a shape with no root
    /// level, which no registered shape is.
    pub fn commitment_shape(&self, columns: usize) -> (usize, usize) {
        let root = self.root().expect("the shape has a root level");
        commitment_shape(&root, self.num_vars, columns)
    }

    /// Whether `c` has [`Shape::commitment_shape`]`(columns)`: never, for a
    /// shape with no root level.
    pub fn fits(&self, c: &crate::Commitment, columns: usize) -> bool {
        self.root()
            .is_some_and(|root| self.fits_root(&root, c, columns))
    }

    /// [`Shape::fits`] under `root`, the shape's root level as
    /// [`Shape::root`] found it: for a caller that checks many commitments
    /// of one shape and finds its root level once.
    pub fn fits_root(&self, root: &Level, c: &crate::Commitment, columns: usize) -> bool {
        let (n, len) = commitment_shape(root, self.num_vars, columns);
        c.0.len() == n && c.0.iter().all(|p| p.len() == len)
    }
}

fn commitment_shape(root: &Level, num_vars: u32, columns: usize) -> (usize, usize) {
    let blocks = columns.saturating_mul((1usize << num_vars) / root.block_len());
    let len = if root.compress { D_F2 } else { root.n_b * D_C };
    (blocks.div_ceil(root.slice_blocks), len)
}

/// The successor length of a root level `l` over its commitments' blocks
/// `commitments`, one group, as v2.0.0 laid it out — `δ` digits a value, a
/// response's digits innermost, no alignment, each segment from the next
/// chunk — which the root rule alone reads (`docs/spec/pcs.md` §5). The root
/// rule is frozen on it, so R10 moves no root level, no commitment and no
/// line of `root-geometry.txt`; every fold lays its successor out by
/// [`Layout`].
pub fn v2_successor_len(l: &Level, commitments: &[usize]) -> usize {
    debug_assert_eq!(commitments.iter().sum::<usize>(), l.blocks);
    let delta = l.open_digits;
    let slices: usize = commitments.iter().map(|c| c.div_ceil(l.slice_blocks)).sum();
    let opens = l.blocks.div_ceil(l.open_blocks);
    let outer = slices * l.n_b;
    let fold = l.d_op() * delta;
    let mut segments = vec![
        l.m * l.src_digits * l.fold_digits * l.d_a,
        l.blocks * fold,
        l.blocks * l.n_a * l.d_a * delta,
        fold,
        l.n_a * l.d_a * delta,
        outer * D_C * delta,
        opens * l.n_d * D_C * delta,
    ];
    if l.compress {
        let chains = slices + opens;
        segments.extend([
            (outer + opens * l.n_d) * D_C * Q_BITS,
            chains * D_F1 * delta,
            chains * D_F1 * Q_BITS,
            chains * D_F2 * delta,
        ]);
    }
    segments
        .into_iter()
        .fold(0, |at, len| (at + len).next_multiple_of(CHUNK))
}

impl Schedule {
    /// The schedule of a batch of shards of `shapes`, in order
    /// (`docs/spec/pcs.md` §5): [`Schedule::plan`]'s, `None` where it refuses.
    pub fn new(shapes: &[Shape]) -> Option<Schedule> {
        Schedule::plan(shapes).ok()
    }

    /// The schedule of a batch of shards of `shapes`, in order
    /// (`docs/spec/pcs.md` §5): a group a shard, under its root level, one
    /// opening matrix over the batch's blocks, then the rule after the root
    /// from the root's successor length; returned only within the
    /// Fiat–Shamir budget, (219) and (172) (§5.1). Refused as unplanned for
    /// no shard, a shape out of range, or a batch no table plans — a rank the
    /// plan needs that no row covers — and with its ledger for a schedule
    /// past either bound.
    pub fn plan(shapes: &[Shape]) -> Result<Schedule, Refusal> {
        Schedule::plan_in(Profile::R, shapes)
    }

    /// [`Schedule::plan`] under `profile`: the root's groups and commitments
    /// as under Akita-R, the slices and the tail the profile's (§9).
    pub fn plan_in(profile: Profile, shapes: &[Shape]) -> Result<Schedule, Refusal> {
        let s = Schedule::tabled(profile, shapes).ok_or(Refusal::Unplanned)?;
        Ledger::of(&s).check()?;
        Ok(s)
    }

    /// The schedule the tables plan, before the budget is held to it.
    fn tabled(profile: Profile, shapes: &[Shape]) -> Option<Schedule> {
        // A root level is its shape's alone: found once a distinct shape.
        let mut roots: Vec<(&Shape, Level)> = Vec::new();
        let mut groups = Vec::new();
        for (shard, shape) in shapes.iter().enumerate() {
            let root = match roots.iter().find(|(s, _)| *s == shape) {
                Some((_, root)) => root.clone(),
                None => {
                    let root = shape.root()?;
                    roots.push((shape, root.clone()));
                    root
                }
            };
            let per_column = (1usize << shape.num_vars) / root.block_len();
            let columns: usize = shape.columns.iter().sum();
            let mut level = root;
            level.input_len = columns << shape.num_vars;
            level.blocks = columns * per_column;
            groups.push(Group {
                shard,
                commitments: 0..shape.columns.len(),
                level,
            });
        }
        // One opening matrix binds every group's partials, applied in slices
        // of at most `OPEN_SLICE` of the batch's blocks; `n_d` is ranked at one
        // slice's width. Every root level has the same `b⋆` and partials, so
        // the first group's fields are every group's.
        let first = &groups.first()?.level;
        let blocks: usize = groups.iter().map(|g| g.level.blocks).sum();
        let open_blocks = blocks.min(profile.slices().1);
        let eta = (1 << first.log_b) - 1;
        let n_d = try_linf_rank(
            D_C,
            eta,
            open_blocks * first.d_op() * first.open_digits / D_C,
        )?;
        for g in &mut groups {
            g.level.open_blocks = open_blocks;
            g.level.n_d = n_d;
        }
        // Everything after the root is planned from the root successor's
        // class alone, each later level's input its predecessor's whole
        // witness, padding included (R10).
        let len = Layout::new(&root_parts(shapes, &groups)).class();
        let (levels, terminal) = tail(len, profile)?;
        let s = Schedule {
            profile,
            shapes: shapes.to_vec(),
            groups,
            levels,
            terminal,
        };
        // Every candidate was admitted with its views in the setup. The one
        // view chosen here, the batch's `D` at one slice's width, is at most
        // 2,883,584 coefficients (rank 2 at `OPEN_SLICE` root blocks), so this
        // holds the invariant and refuses nothing.
        (crate::verify::setup_need(&s) <= SETUP_LEN).then_some(s)
    }

    /// The number of folds before the terminal: the root and every later
    /// level.
    pub fn folds(&self) -> usize {
        1 + self.levels.len()
    }

    /// Fold `h`'s input as its layout reads it, one part a group: its level
    /// and its commitments' blocks — at the root the batch's groups, after it
    /// the one witness.
    pub fn parts(&self, h: usize) -> Vec<(&Level, Vec<usize>)> {
        match h {
            0 => root_parts(&self.shapes, &self.groups),
            _ => {
                let l = &self.levels[h - 1];
                vec![(l, vec![l.blocks])]
            }
        }
    }

    /// The level that commits fold `h`'s successor; `None` at the final fold,
    /// whose successor the terminal opens.
    pub fn next(&self, h: usize) -> Option<&Level> {
        self.levels.get(h)
    }
}

/// Every group's level and its commitments' blocks, blocks within a column.
fn root_parts<'a>(shapes: &[Shape], groups: &'a [Group]) -> Vec<(&'a Level, Vec<usize>)> {
    groups
        .iter()
        .map(|g| {
            let shape = &shapes[g.shard];
            let per_column = (1usize << shape.num_vars) / g.level.block_len();
            let blocks = shape.columns[g.commitments.clone()]
                .iter()
                .map(|c| c * per_column)
                .collect();
            (&g.level, blocks)
        })
        .collect()
}

/// [`tail`], for a caller that bounds a batch by its root class alone: every
/// fold after the root and the terminal at the root successor's class `len = 2^μ`; `None` where no
/// schedule plans that class.
pub fn tail_of(len: usize) -> Option<(Vec<Level>, Terminal)> {
    if !len.is_power_of_two() {
        return None;
    }
    tail(len, Profile::R)
}

/// Every fold after the root, and the terminal, from the root successor's
/// class `len = 2^μ` alone (`docs/spec/pcs.md` §5, R10): level 1 packs, every
/// later level traces, over packed sources of twice the digit bound, each
/// level's input its predecessor's class, and another fold is taken while it
/// costs less than the terminal it saves — in bytes, or under Akita-G in its
/// circuit's constraints (§9). `None` if a level or a terminal it weighs has
/// no admitted candidate.
fn tail(mut len: usize, profile: Profile) -> Option<(Vec<Level>, Terminal)> {
    debug_assert!(len.is_power_of_two(), "a class");
    let mut levels: Vec<Level> = Vec::new();
    let mut src = 1u128 << (ROOT_LOG_B - 1);
    loop {
        let packed = 2 * src;
        let here = terminal(len, packed, profile)?;
        // The root compresses; compression stops at most once.
        let compress = levels.last().is_none_or(|l| l.compress) && len > 1 << 19;
        let next = if levels.is_empty() {
            best(len, &[3, 4], successor_end, |m, log_b| {
                level(
                    len,
                    Method::Pack,
                    256,
                    FAMILY_128,
                    m,
                    0,
                    1,
                    src,
                    log_b,
                    compress,
                    profile,
                )
            })
        } else {
            best(len, &[4, 5, 6], successor_end, |m, log_b| {
                level(
                    len,
                    Method::Trace,
                    64,
                    FAMILY_64,
                    m,
                    0,
                    1,
                    packed,
                    log_b,
                    compress,
                    profile,
                )
            })
        }?;
        let next_len = successor_len(&next);
        let next_src = 1u128 << next.log_b;
        let later = terminal(next_len, next_src, profile)?;
        if profile.fold(&next) + profile.terminal(&later, next_len) >= profile.terminal(&here, len)
        {
            return Some((levels, here));
        }
        src = 1u128 << (next.log_b - 1);
        len = next_len;
        levels.push(next);
    }
}

/// The admitted candidate with the shortest successor, over block lengths
/// `m = 2^0 … 2^14` and the digit bases `2^log_b` of `logs`, a tie going to
/// the smaller `m`, then the smaller base: at the root v2.0.0's layout's
/// length, after it the aligned layout's end, whose class is never larger
/// than another candidate's whose end is. A candidate is admitted if its
/// ranks are covered, it has at least two blocks, and its every view lies in
/// the first [`SETUP_LEN`] coefficients.
fn best(
    len: usize,
    logs: &[u32],
    succ: impl Fn(&Level) -> usize,
    candidate: impl Fn(usize, u32) -> Option<Level>,
) -> Option<Level> {
    (0..15)
        .filter(|j| len.div_ceil(1 << j) >= 2)
        .flat_map(|j| logs.iter().map(move |&log_b| (1usize << j, log_b)))
        .filter_map(|(m, log_b)| candidate(m, log_b))
        .filter(|l| l.blocks >= 2 && setup_len(l) <= SETUP_LEN)
        .min_by_key(|l| succ(l))
}

/// One level over `len` source entries of magnitude at most `src`, or `None`
/// if a rank it needs has no table row.
#[allow(clippy::too_many_arguments)]
fn level(
    len: usize,
    method: Method,
    d_a: usize,
    family: Family,
    m: usize,
    src_log: u32,
    src_digits: usize,
    src: u128,
    log_b: u32,
    compress: bool,
    profile: Profile,
) -> Option<Level> {
    let blocks = len.div_ceil(d_a * m);
    let coefs = m * src_digits * d_a;
    let fold_digits = digits_covering(log_b, hoeffding_sq(blocks, family, src, coefs));
    let open_digits = full_digits(log_b);
    let (n_a, s_max) = match method {
        Method::Pack => {
            // `η = 4·‖c‖₁·(b⋆^δ_f − 1)`; one past 64 bits is past every row.
            let top = 1u64.checked_shl(log_b * fold_digits as u32)? - 1;
            let eta = top.checked_mul(4 * family.l1())?;
            (try_linf_rank(d_a, eta, m * src_digits)?, None)
        }
        Method::Trace => {
            let s_max = euclid_cap(family, len, src);
            (try_l2_rank(collision_sq(family, s_max), m)?, Some(s_max))
        }
    };
    let (outer, open) = profile.slices();
    let slice_blocks = blocks.min(outer);
    let b_width = slice_blocks * n_a * open_digits * d_a / D_C;
    let d_op = match method {
        Method::Pack => EXT * family.dim,
        Method::Trace => d_a,
    };
    // Every opening slice is its own instance of the opening map, so `n_d`,
    // like `n_b`, is ranked at one slice's width (`docs/spec/pcs.md` §6).
    let open_blocks = blocks.min(open);
    let d_width = open_blocks * d_op * open_digits / D_C;
    let eta_bd = (1u64 << log_b) - 1;
    Some(Level {
        method,
        d_a,
        family,
        m,
        input_len: len,
        blocks,
        src_log,
        src_digits,
        n_a,
        n_b: try_linf_rank(D_C, eta_bd, b_width)?,
        n_d: try_linf_rank(D_C, eta_bd, d_width)?,
        log_b,
        open_digits,
        fold_digits,
        slice_blocks,
        open_blocks,
        compress,
        s_max,
    })
}

/// `S_max = ⌈1.1·Σc²·len·src²⌉`: the honest response's squared norm has mean
/// `Σc²·‖s‖² ≤ Σc²·len·src²` over the challenge signs and concentrates within a
/// fraction of a percent of it, so a tenth of slack never rejects an honest
/// response.
pub fn euclid_cap(family: Family, len: usize, src: u128) -> u128 {
    (11 * family.l2_sq() as u128 * len as u128 * src * src).div_ceil(10)
}

/// `η² = 64·Γ²·S_max` with `Γ = ‖c‖_1`, which bounds every challenge's
/// multiplication operator norm (paper Cor. 10.35 (ii), Lemma 3.1).
pub fn collision_sq(family: Family, s_max: u128) -> u128 {
    64 * (family.l1() as u128).pow(2) * s_max
}

/// The successor witness of a fold after the root, whose input is one group:
/// its class `2^μ` ([`Layout::class`]), the next level's or the terminal's
/// input, padding included (`docs/spec/pcs.md` §4, §5).
pub fn successor_len(l: &Level) -> usize {
    Layout::new(&[(l, vec![l.blocks])]).class()
}

/// The end of the successor layout of a fold after the root: the planner's
/// measure of a candidate, finer than its class.
fn successor_end(l: &Level) -> usize {
    Layout::new(&[(l, vec![l.blocks])]).len
}

/// The terminal response's lanes (`docs/spec/pcs.md` §7.2, R7): with
/// `Z = ⌊√S_max⌋`, `w` the bit length of `2Z`, each coefficient the field
/// `z + Z ∈ [0, 2Z]` and `⌊63/w⌋` of them a lane. Returns `(w, ⌊63/w⌋)`.
pub fn lanes(s_max: u128) -> (u32, usize) {
    let w = 128 - (2 * crate::verify::isqrt(s_max)).leading_zeros();
    (w, (63 / w.max(1)) as usize)
}

/// The terminal over `len` entries of packed magnitude at most `src`: the
/// admitted block length that minimizes its bytes, or under Akita-G its
/// constraints, a tie going to the smaller; `None` if none is admitted.
fn terminal(len: usize, src: u128, profile: Profile) -> Option<Terminal> {
    let s_max = euclid_cap(FAMILY_64, len, src);
    (0..13)
        .map(|j| 1usize << j)
        .filter(|m| len.div_ceil(64 * m) >= 2)
        .filter_map(|m| {
            Some(Terminal {
                d_a: 64,
                family: FAMILY_64,
                m,
                n_a: try_l2_rank(collision_sq(FAMILY_64, s_max), m)?,
                s_max,
            })
        })
        .filter(|t| t.n_a * t.m * t.d_a <= SETUP_LEN)
        .min_by_key(|t| profile.terminal(t, len))
}

/// The terminal's bytes over `len` entries (`docs/spec/pcs.md` §5, §7.2):
/// every block's inner image and partial (R6), a quotient of `d − 1`
/// coefficients for each of the `n_A` rows of (159) and for (160) (R5), and
/// the response in lanes (R7). What every terminal sends alike — the tensor
/// reduction, its setup sumcheck and the merge — weighs no candidate.
fn terminal_bytes(t: &Terminal, len: usize) -> usize {
    let blocks = len.div_ceil(t.d_a * t.m);
    let images = blocks * (t.n_a + 1) * t.d_a;
    let quotients = (t.n_a + 1) * (t.d_a - 1);
    let response = (t.m * t.d_a).div_ceil(lanes(t.s_max).1.max(1));
    8 * (images + quotients + response)
}

/// Estimated bytes of one fold over `len` entries: its sumcheck rounds and
/// payloads, one opening payload a slice, and its setup sumcheck — `σ_S`, 22
/// rounds of two values and `s` (`docs/spec/pcs.md` §4.1).
fn level_bytes(l: &Level) -> usize {
    let len = l.input_len;
    let succ = successor_len(l);
    let mu = usize::BITS - (succ - 1).leading_zeros();
    let range = match l.log_b {
        3 => 5,
        4 => 8,
        5 => 10,
        _ => 13,
    };
    let tensor = if l.method == Method::Trace {
        2 * (usize::BITS - (len - 1).leading_zeros()) as usize
    } else {
        0
    };
    let opens = l.blocks.div_ceil(l.open_blocks);
    let payload = if l.compress {
        (1 + opens) * D_F2
    } else {
        (l.n_b + opens * l.n_d) * D_C
    };
    let setup = 2 + 2 * SETUP_VARS;
    16 * (mu as usize * (range + 3) + tensor + setup) + 8 * payload
}

// ---------------------------------------------------------------------------
// Akita-G's measure (`docs/spec/pcs.md` §9.3)
// ---------------------------------------------------------------------------

/// R1CS constraints, plain, of the circuit's unit operations (DA2 §3): a
/// reduced `F_{p^2}` product; a proof lane absorbed canonical, with its sixth
/// of a 276-constraint P2BN254 permutation; a challenge's 254-bit split and
/// two halves; a folding coordinate's permutation, split and unranking check
/// (5,000, DA1's estimate: DA2 prices no unranking).
pub const PRODUCT: usize = 270;
pub const LANE: usize = 176;
pub const CHALLENGE: usize = 900;
pub const COORDINATE: usize = 276 + 508 + 5_000;

/// What Akita-G's circuit checks of one fold or of the terminal: the counts
/// the planner weighs, and their constraints at [`PRODUCT`]'s prices.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    /// Setup ring elements its rows scan, a reduced product each: per ring
    /// dimension its views' most entries, for every view is a prefix of the
    /// setup.
    pub scanned: usize,
    pub rounds: usize,
    pub coordinates: usize,
    /// The terminal's response coefficients, each range-checked.
    pub coefficients: usize,
    pub constraints: usize,
}

impl Work {
    /// `n` sumcheck rounds of degree `degree`: each its lanes, its challenge
    /// and its evaluation at it.
    fn rounds(&mut self, n: usize, degree: usize) {
        self.rounds += n;
        self.constraints += n * (2 * degree * LANE + CHALLENGE + (degree + 1) * PRODUCT);
    }

    /// Fold `parts`' work, as [`Schedule::parts`] gives a fold's input: its
    /// scans, its tensor reduction on the trace route, range stages and fused
    /// sumcheck, its coordinates and other challenges, its opening payloads
    /// and, after the root, its input's, the fold before's successor.
    pub fn fold(parts: &[(&Level, Vec<usize>)]) -> Work {
        let l = parts[0].0;
        let lay = Layout::new(parts);
        let (mu, rows) = (lay.vars(), usize::BITS - lay.rows().leading_zeros());
        let views = parts.iter().flat_map(|(g, _)| {
            let f1 = l.compress.then_some((g.n_b * 128, D_F1));
            [
                (g.n_a * g.m * g.src_digits, g.d_a),
                (g.n_b * slice_width(g), D_C),
            ]
            .into_iter()
            .chain(f1)
        });
        let f = l.compress.then_some([(l.n_d * 128, D_F1), (128, D_F2)]);
        let scanned = by_ring(
            views
                .chain([(l.n_d * open_width(l), D_C)])
                .chain(f.into_iter().flatten()),
        );
        let mut w = Work {
            scanned,
            coordinates: lay.blocks,
            constraints: PRODUCT * scanned + COORDINATE * lay.blocks,
            ..Work::default()
        };
        if l.method == Method::Trace {
            w.rounds(l.input_len.trailing_zeros() as usize - 1, 2);
        }
        for &fan in &crate::verify::tree(l.log_b) {
            w.rounds(mu, (fan + 1).max(2));
        }
        w.rounds(mu, 3);
        let each = |n_b| if l.compress { D_F2 } else { n_b * D_C };
        let input = if l.src_log == 0 {
            lay.slices.len() * each(l.n_b)
        } else {
            0
        };
        w.constraints += LANE * (input + lay.opens.len() * each(l.n_d) + 8)
            + CHALLENGE * (mu + rows as usize + 8);
        w
    }

    /// The terminal's work over `len` entries: its tensor reduction and
    /// coordinates; every inner image, the final fold's successor, and every
    /// partial absorbed and times its challenge, `d²` products each; the
    /// response's lanes; each response coefficient range-checked at its lane
    /// width.
    pub fn terminal(t: &Terminal, len: usize) -> Work {
        let blocks = len.div_ceil(t.d_a * t.m);
        let (width, k) = lanes(t.s_max);
        let (coefficients, ring) = (t.m * t.d_a, blocks * (t.n_a + 1));
        let lanes = ring * t.d_a + coefficients.div_ceil(k) + 5;
        let mut w = Work {
            coordinates: blocks,
            coefficients,
            constraints: COORDINATE * blocks
                + LANE * lanes
                + 2 * CHALLENGE
                + (width as usize + 1) * coefficients
                + ring * t.d_a * t.d_a,
            ..Work::default()
        };
        w.rounds(len.trailing_zeros() as usize - 1, 2);
        w
    }
}

/// `Σ_d max n` over views of `(n entries, ring dimension d)`.
fn by_ring(views: impl Iterator<Item = (usize, usize)>) -> usize {
    let mut most: Vec<(usize, usize)> = Vec::new();
    for (n, d) in views {
        match most.iter_mut().find(|m| m.0 == d) {
            Some(m) => m.1 = m.1.max(n),
            None => most.push((d, n)),
        }
    }
    most.iter().map(|m| m.1).sum()
}
