//! Schedules: every parameter of one opening batch, from its shards' shapes.
//! `docs/spec/pcs.md` §5–§6.
//!
//! A shard's root level, which each of its commitments is formed under, is a
//! function of its shape alone ([`Shape::root`]), so a commitment is formed
//! before the batch that opens it is known. A schedule is a deterministic,
//! integer-only function of a batch's shapes, in order, and its grouping, so
//! the prover and the verifier derive the same one; everything after the root
//! is a function of the root's successor length alone. It stays inside the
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
//! admitted, and a batch with a level no admitted candidate fills is refused.

use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use crate::relation::{setup_len, Layout};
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
pub const SETUP_LEN: usize = 1 << 22;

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

/// Nonces a response stage may try before the prover gives up.
pub const NONCES: u32 = 1 << 8;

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

/// Which of a batch's commitments one response folds (`docs/spec/pcs.md` §7.1):
/// a constant of the batch's shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grouping {
    /// One group a shard: its column groups' slice lists in order.
    Shard,
    /// One group a column group, the paper's wording: a response each.
    Commitment,
}

/// The protocol's grouping, under which v2.0.0 opened a shard.
pub const GROUPING: Grouping = Grouping::Shard;

/// One opening group of a batch's root: commitments of one shard, formed under
/// its root level, opened at its point and folded by one response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// The shard, an index into [`Schedule::shapes`].
    pub shard: usize,
    /// Its column groups, indices into the shard's `columns`.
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
/// terminal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
    /// The batch's shards' shapes, in order.
    pub shapes: Vec<Shape>,
    pub grouping: Grouping,
    /// The root, level 0: every group of the batch, shard by shard, a shard's
    /// in layout order.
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
    /// shard opened alone (`Grouping::Shard`). `None` for a shape out of range,
    /// or one no table row covers, which no registered shape is.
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
            let blocks = self.columns.iter().map(|c| c * per_column).collect();
            Layout::new(&[(l, blocks)]).len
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

impl Schedule {
    /// The schedule of a batch of shards of `shapes`, in order, under
    /// `grouping` (`docs/spec/pcs.md` §5): each group under its shard's root
    /// level, one opening matrix over the batch's blocks, then the rule after
    /// the root from the root's successor length. `None` for no shard, a
    /// shape out of range, or a batch no table plans: a rank the plan needs
    /// that no row covers.
    pub fn new(shapes: &[Shape], grouping: Grouping) -> Option<Schedule> {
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
            let k = shape.columns.len();
            let ranges: Vec<Range<usize>> = match grouping {
                Grouping::Shard => core::iter::once(0..k).collect(),
                Grouping::Commitment => (0..k).map(|i| i..i + 1).collect(),
            };
            for commitments in ranges {
                let columns: usize = shape.columns[commitments.clone()].iter().sum();
                let mut level = root.clone();
                level.input_len = columns << shape.num_vars;
                level.blocks = columns * per_column;
                groups.push(Group {
                    shard,
                    commitments,
                    level,
                });
            }
        }
        // One opening matrix binds every group's partials, applied in slices
        // of at most `OPEN_SLICE` of the batch's blocks; `n_d` is ranked at one
        // slice's width. Every root level has the same `b⋆` and partials, so
        // the first group's fields are every group's.
        let first = &groups.first()?.level;
        let blocks: usize = groups.iter().map(|g| g.level.blocks).sum();
        let open_blocks = blocks.min(OPEN_SLICE);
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
        let len = Layout::new(&root_parts(shapes, &groups)).len;
        let (levels, terminal) = tail(len)?;
        let s = Schedule {
            shapes: shapes.to_vec(),
            grouping,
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

/// Every fold after the root, and the terminal, from the root's successor
/// length alone (`docs/spec/pcs.md` §5): level 1 packs, every later level
/// traces, over packed sources of twice the digit bound, and another fold is
/// taken while it costs less than the terminal bytes it saves. `None` if a
/// level or a terminal it weighs has no admitted candidate.
fn tail(mut len: usize) -> Option<(Vec<Level>, Terminal)> {
    let mut levels: Vec<Level> = Vec::new();
    let mut src = 1u128 << (ROOT_LOG_B - 1);
    loop {
        let packed = 2 * src;
        let here = terminal(len, packed)?;
        // The root compresses; compression stops at most once.
        let compress = levels.last().is_none_or(|l| l.compress) && len > 1 << 19;
        let next = if levels.is_empty() {
            best(len, &[3, 4], successor_len, |m, log_b| {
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
                )
            })
        } else {
            best(len, &[4, 5, 6], successor_len, |m, log_b| {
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
                )
            })
        }?;
        let next_len = successor_len(&next);
        let next_src = 1u128 << next.log_b;
        let later = terminal(next_len, next_src)?;
        if level_bytes(&next) + terminal_bytes(&later, next_len, next_src)
            >= terminal_bytes(&here, len, packed)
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
/// the smaller `m`, then the smaller base. A candidate is admitted if its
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
    let slice_blocks = blocks.min(32);
    let b_width = slice_blocks * n_a * open_digits * d_a / D_C;
    let d_op = match method {
        Method::Pack => EXT * family.dim,
        Method::Trace => d_a,
    };
    // Every opening slice is its own instance of the opening map, so `n_d`,
    // like `n_b`, is ranked at one slice's width (`docs/spec/pcs.md` §6).
    let open_blocks = blocks.min(OPEN_SLICE);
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

/// The successor witness length of a fold after the root, whose input is one
/// group: the end of its [`Layout`].
pub fn successor_len(l: &Level) -> usize {
    Layout::new(&[(l, vec![l.blocks])]).len
}

/// The terminal over `len` entries of packed magnitude at most `src`: the
/// admitted block length that minimizes its bytes, a tie going to the
/// smaller; `None` if none is admitted.
fn terminal(len: usize, src: u128) -> Option<Terminal> {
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
        .min_by_key(|t| terminal_bytes(t, len, src))
}

/// Estimated terminal bytes: every inner image and partial but the last, two
/// digests, and the Rice-coded response at about `log2 σ + 2` bits a
/// coefficient.
fn terminal_bytes(t: &Terminal, len: usize, src: u128) -> usize {
    let blocks = len.div_ceil(t.d_a * t.m);
    let var = blocks as u128 * t.family.l2_sq() as u128 * src * src / 8;
    let bits = (128 - var.leading_zeros()) as usize / 2 + 2;
    (blocks - 1) * (t.n_a + 1) * t.d_a * 8 + 128 + t.m * t.d_a * bits / 8
}

/// Estimated bytes of one fold over `len` entries: its sumcheck rounds and
/// payloads, one opening payload a slice.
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
    16 * (mu as usize * (range + 3) + tensor) + 8 * payload
}
