//! A fold's successor witness and the rows that check it (paper §5.5, §7,
//! Fig. 5): one definition both sides read. `docs/spec/pcs.md` §4.
//!
//! The witness is a sequence of 64-entry chunks. Every ring row, reduced at
//! `α` by quotient lifting (paper (111)–(115)), weighs each chunk it reads by
//! a scalar times one of a few fixed 64-entry patterns; [`terms`] walks the
//! rows and hands each `(row, chunk, pattern, weight, kind)` to a sink. A
//! term is **local**, its weight reading no setup coefficient, or a **setup**
//! term, whose weight is one entry of a setup view at `α` — `A` on a response,
//! `B` on inner images, `D` on partials, `F₁` and `F₂` on the chains — times
//! the scale handed over (`docs/spec/pcs.md` §4.1). [`relation`] is the same
//! walk with every term's whole weight, each view entry read from the setup.
//! The prover's sink expands them into the dense weight table of the fused
//! sumcheck; `verify::Contraction` contracts the local terms against
//! `eq(r₂, ·)`, the reference of [`crate::contract`], which the verifier runs:
//! the same value, run by run. The setup terms are the weight `ω` of
//! [`crate::setup`], which the verifier never contracts against the setup.
//!
//! A fold's input is one or more **groups** (`docs/spec/pcs.md` §7.1): at the
//! root a batch's, each under its shard's root level, after it the one
//! witness. A group has its own response, fold row and inner rows, and its
//! commitments their own outer slices; the groups share the partials, the
//! opening slices, the compression chains and the scalar row.
//!
//! The successor is **aligned** (R10, `docs/spec/pcs.md` §4): a full-field
//! value's `δ` digits take `δ̂ = 2^⌈log₂ δ⌉` places, a response's digit planes
//! are outermost, and every run a local row reads — a block's partials or one
//! row's inner image, a response plane, a row's quotient, a chain's first
//! image — is a power of two long and starts at a multiple of its length. The
//! setup views keep their commitments' geometry: a view's column `p·δ + u` is
//! the witness's place `p·δ̂ + u`.

use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use field::{Fp, Fp2};
use poly::eq_table;

use crate::params::{Level, D_C, D_F1, D_F2, Q_BITS};
use crate::ring::{embed_eval, eval, powers, trace_weights, Sparse};

/// Entries per chunk.
pub const CHUNK: usize = 64;

/// A span of the witness, in entries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Seg {
    pub start: usize,
    pub len: usize,
}

/// One group's place in a fold's successor witness: its blocks, its outer
/// slices, and its runs of the regions that hold one run a group. Every run
/// starts on a chunk; its response at a multiple of its plane,
/// `m·δ_com·d_A`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupAt {
    /// Its first block in the fold's numbering, and its block count.
    pub first: usize,
    pub blocks: usize,
    /// Its commitments' outer slices, in order: indices into
    /// [`Layout::slices`].
    pub slices: Range<usize>,
    /// Its response's digits, within [`Layout::z`].
    pub z: Seg,
    /// Its blocks' inner-image digits, within [`Layout::t`].
    pub t: Seg,
    /// Its fold row's quotient digits, within [`Layout::q_fold`].
    pub q_fold: Seg,
    /// Its `n_A` inner rows' quotient digits, within [`Layout::q_inner`].
    pub q_inner: Seg,
}

/// Where everything of a fold's successor witness sits, every segment
/// starting on a chunk, and the fold's outer and opening slices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Every group's blocks, slices and runs, in order.
    pub groups: Vec<GroupAt>,
    /// `(first block, blocks)` of every slice: each commitment's blocks cut
    /// into runs of its group's `slice_blocks`, groups and their commitments
    /// in order.
    pub slices: Vec<(usize, usize)>,
    /// `(first block, blocks)` of every opening slice: all the blocks, in
    /// order and whatever their group, cut into runs of `open_blocks`.
    pub opens: Vec<(usize, usize)>,
    /// Response digits, digit plane by digit plane:
    /// `((u·m + x)·δ_com + l)·d_A + k` for plane `u < δ_f`, one response a
    /// group, in order, each at a multiple of its plane.
    pub z: Seg,
    /// Partial digits: `((λ·s + y)·δ̂ + u)·64 + k`, `s = d_op/64`.
    pub e: Seg,
    /// Inner-image digits: `(((λ·n_A + a)·s + y)·δ̂ + u)·64 + k`,
    /// `s = d_A/64`, `λ` a block of the group, groups in order.
    pub t: Seg,
    /// Quotient digits, like every full-field segment in native 64-coefficient
    /// blocks, `(block·δ̂ + u)·64 + k`: each group's fold row (a packing
    /// carrier's two planes in turn), each group's `n_A` inner rows, each
    /// slice's `n_B` outer rows, each opening slice's `n_D` opening rows.
    pub q_fold: Seg,
    pub q_inner: Seg,
    pub q_outer: Seg,
    pub q_open: Seg,
    /// Compression chains (paper §4.5, (47)), outer slices then opening
    /// slices: first binary digits, first-map quotients
    /// `(chain·δ̂ + u)·32 + k`, second binary digits, second-map quotients
    /// `(chain·δ̂ + u)·16 + k`.
    pub c1: Seg,
    pub q1: Seg,
    pub c2: Seg,
    pub q2: Seg,
    /// The layout's end: every entry from it to [`Layout::class`] is padding.
    pub len: usize,
    /// The fold's blocks, every group's.
    pub blocks: usize,
    /// Per chain, outer slices then opening slices: the image rows of the
    /// chains before it and its own rank, an outer slice's its group's `n_B`.
    chain_rows: Vec<(usize, usize)>,
    rows: usize,
}

/// A segment of `len` entries at the first multiple of `run` from `at`: its
/// longest run, a power of two at least a chunk.
fn seg(at: &mut usize, len: usize, run: usize) -> Seg {
    debug_assert!(run.is_power_of_two() && run.is_multiple_of(CHUNK));
    let s = Seg {
        start: at.next_multiple_of(run),
        len,
    };
    *at = s.start + len;
    s
}

/// A run of `len` entries `offset` into the region `s`.
fn run(s: Seg, offset: usize, len: usize) -> Seg {
    Seg {
        start: s.start + offset,
        len,
    }
}

/// Whether two of a fold's groups agree on everything the fold shares: its
/// method, ring and family, its digits, partials and opening matrix, and its
/// compression.
fn shared(a: &Level, b: &Level) -> bool {
    let fields = |l: &Level| {
        let ring = (l.method, l.d_a, l.family, l.d_op(), l.stride());
        (
            ring,
            l.log_b,
            l.open_digits,
            l.n_d,
            l.open_blocks,
            l.compress,
        )
    };
    fields(a) == fields(b)
}

impl Layout {
    /// The layout of a fold's successor over `parts`, one a group in order —
    /// at the root a batch's groups, after it the one witness — each its level
    /// and its commitments' blocks (`docs/spec/pcs.md` §4). The groups share
    /// the fold's digits, partials, opening slices and compression, which are
    /// read from the first; each has its own response, fold and inner rows,
    /// and its commitments their own outer slices, under its own level.
    pub fn new(parts: &[(&Level, Vec<usize>)]) -> Layout {
        let l = parts[0].0;
        let mut slices = Vec::new();
        let mut chain_rows = Vec::new();
        // Per group: its first block and blocks, its slices, and its runs'
        // offsets into `z`, `t` and `q_inner`, placed once the regions are.
        let places = l.places();
        let mut runs = Vec::with_capacity(parts.len());
        let (mut first, mut outer, mut rows) = (0, 0, 0);
        // Every group's response at a multiple of its plane after the one
        // before it, from the witness's start.
        let (mut z, mut t, mut q_inner) = (0usize, 0, 0);
        for (g, commitments) in parts {
            debug_assert_eq!(commitments.iter().sum::<usize>(), g.blocks);
            debug_assert!(shared(g, l), "a fold's groups share its fields");
            let from = slices.len();
            let mut block = first;
            for &c in commitments {
                let mut left = c;
                while left > 0 {
                    let n = left.min(g.slice_blocks);
                    slices.push((block, n));
                    chain_rows.push((outer, g.n_b));
                    block += n;
                    left -= n;
                    outer += g.n_b;
                }
            }
            let plane = g.m * g.src_digits * g.d_a;
            debug_assert!(plane.is_power_of_two() && plane.is_multiple_of(CHUNK));
            z = z.next_multiple_of(plane);
            let lens = (
                g.fold_digits * plane,
                g.blocks * g.n_a * g.d_a * places,
                g.n_a * g.d_a * places,
            );
            runs.push((first, g.blocks, from..slices.len(), (z, t, q_inner), lens));
            z += lens.0;
            t += lens.1;
            q_inner += lens.2;
            first += g.blocks;
            rows += 1 + g.n_a;
        }
        // The opening slices partition ê: every partial digit is bound by
        // exactly one payload, and no two slices' images are ever added. The
        // runs cross group boundaries: a run is the batch's blocks in order.
        let blocks = first;
        let opens: Vec<(usize, usize)> = (0..blocks)
            .step_by(l.open_blocks)
            .map(|first| (first, l.open_blocks.min(blocks - first)))
            .collect();
        for o in 0..opens.len() {
            chain_rows.push((outer + o * l.n_d, l.n_d));
        }
        let (s, o) = (slices.len(), opens.len());
        // Each segment at a multiple of its longest run: a block's partials,
        // a row's inner image, a row's quotient, a chain's first image.
        let fold = l.d_op() * places;
        let image = l.d_a * places;
        let mut at = 0;
        let z = seg(&mut at, z, CHUNK);
        let e = seg(&mut at, blocks * fold, fold);
        let t = seg(&mut at, t, image);
        let q_fold = seg(&mut at, parts.len() * fold, fold);
        let q_inner = seg(&mut at, q_inner, image);
        let q_outer = seg(&mut at, outer * D_C * places, D_C * places);
        let q_open = seg(&mut at, o * l.n_d * D_C * places, D_C * places);
        let none = Seg { start: at, len: 0 };
        let (c1, q1, c2, q2) = if l.compress {
            let c1 = seg(&mut at, (outer + o * l.n_d) * D_C * Q_BITS, CHUNK);
            let q1 = seg(&mut at, (s + o) * D_F1 * places, D_F1 * places);
            let c2 = seg(&mut at, (s + o) * D_F1 * Q_BITS, D_F1 * Q_BITS);
            let q2 = seg(&mut at, (s + o) * D_F2 * places, D_F2 * places);
            (c1, q1, c2, q2)
        } else {
            (none, none, none, none)
        };
        let groups = runs
            .into_iter()
            .enumerate()
            .map(|(g, (first, blocks, slices, offsets, lens))| GroupAt {
                first,
                blocks,
                slices,
                z: run(z, offsets.0, lens.0),
                t: run(t, offsets.1, lens.1),
                q_fold: run(q_fold, g * fold, fold),
                q_inner: run(q_inner, offsets.2, lens.2),
            })
            .collect();
        let chains = if l.compress { 2 * (s + o) } else { 0 };
        Layout {
            groups,
            slices,
            opens,
            z,
            e,
            t,
            q_fold,
            q_inner,
            q_outer,
            q_open,
            c1,
            q1,
            c2,
            q2,
            len: at,
            blocks,
            chain_rows,
            rows: rows + outer + o * l.n_d + chains + 1,
        }
    }

    /// The successor's **class**, `2^μ`, `μ = ⌈log₂ len⌉`: the witness's
    /// entries, every one from [`Layout::len`] on padding
    /// (`docs/spec/pcs.md` §4). The next level's or the terminal's input,
    /// padding included, and what everything after the root is planned from
    /// (§5).
    pub fn class(&self) -> usize {
        self.len.next_power_of_two()
    }

    /// The fused sumcheck's variables, `μ`.
    pub fn vars(&self) -> usize {
        self.class().trailing_zeros() as usize
    }

    /// The binary digits, which the fused sumcheck restricts to `{−1, 0}`.
    pub fn binary(&self) -> [Seg; 2] {
        [self.c1, self.c2]
    }

    /// The rows: per group its fold row and its `n_A` inner rows, groups in
    /// order; `n_B` outer rows per slice, its group's; `n_D` opening rows per
    /// opening slice; with compression a first-map row and then a second-map
    /// row per chain; and last the scalar row.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The compression chains with compression, or the payloads without: one
    /// per outer slice, then one per opening slice.
    pub fn chains(&self) -> usize {
        self.slices.len() + self.opens.len()
    }

    /// The first binary digit of chain `chain` (outer slices, then opening
    /// slices) in the `c1` segment, and its image's rank: the chains before
    /// it, of their own ranks, come first.
    pub fn chain(&self, chain: usize) -> (usize, usize) {
        let (before, rank) = self.chain_rows[chain];
        (before * D_C * Q_BITS, rank)
    }

    /// The first image row of outer slice `slice` among every slice's, in
    /// order: its quotients' place in `q_outer`.
    pub(crate) fn outer_row(&self, slice: usize) -> usize {
        self.chain_rows[slice].0
    }
}

/// A slice's B view width in `R_64` elements.
pub fn slice_width(l: &Level) -> usize {
    l.slice_blocks * l.n_a * l.open_digits * l.d_a / D_C
}

/// An opening slice's D view width in `R_64` elements: `open_blocks` blocks'
/// partial digits.
pub fn open_width(l: &Level) -> usize {
    l.open_blocks * l.d_op() * l.open_digits / D_C
}

/// The setup prefix every matrix view of `l` reads.
pub fn setup_len(l: &Level) -> usize {
    let views = [
        l.n_a * l.m * l.src_digits * l.d_a,
        l.n_b * slice_width(l) * D_C,
        l.n_d * open_width(l) * D_C,
        l.n_b.max(l.n_d) * D_C * Q_BITS,
        D_F1 * Q_BITS,
    ];
    views.into_iter().max().expect("five views")
}

/// The matrix view `M ∈ R_d^{n×m}` at `(i, j)`: setup entries from
/// `(i·m + j)·d` (paper (35)).
pub fn view(setup: &[Fp], m: usize, d: usize, i: usize, j: usize) -> &[Fp] {
    let at = (i * m + j) * d;
    &setup[at..at + d]
}

/// What a term's weight reads (`docs/spec/pcs.md` §4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A local row's: the weight is the scalar handed over, and reads no
    /// setup coefficient.
    Local,
    /// A setup view's: the weight is this entry of the view at `α` times the
    /// scalar handed over.
    Setup(Entry),
}

/// Entry `(i, j)` of a setup view `M ∈ R_d^{rows×width}` (paper (35)): its
/// `d` coefficients from `(i·width + j)·d`, read as [`view`] reads them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The view's `(rows, width, d)`.
    pub view: (usize, usize, usize),
    pub i: usize,
    pub j: usize,
}

impl Entry {
    /// Its index among the view's entries, row-major.
    pub fn index(&self) -> usize {
        self.i * self.view.1 + self.j
    }

    /// Its first coefficient in the setup.
    pub fn at(&self) -> usize {
        self.index() * self.view.2
    }
}

/// A 64-entry weight pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pat {
    /// `α^k`.
    Alpha,
    /// `α^(k − 32i)` on half `i`, zero elsewhere: one element of `R_32`.
    Half(usize),
    /// `α^(k − 16i)` on quarter `i`: one element of `R_16`.
    Quarter(usize),
    /// The trace scalar row: `T(X^k)`.
    Trace,
    /// The response-norm binding: `eq(r_virt[..6], k)`.
    Virt,
    /// Packing group `g`'s contraction on a chunk of its response:
    /// `eq(r_pack, k mod stride)·α^(k / stride)` at its own point.
    Pack(usize),
    /// The packing scalar row on a chunk of group `g`'s partials:
    /// `eq(r_tail[..6], k)` at its own point.
    Tail(usize),
}

impl Pat {
    /// The patterns every fold has, in index order; a packing fold adds
    /// `Pack(g)` and `Tail(g)` a group ([`Patterns::all`]).
    const FIXED: [Pat; 9] = [
        Pat::Alpha,
        Pat::Half(0),
        Pat::Half(1),
        Pat::Quarter(0),
        Pat::Quarter(1),
        Pat::Quarter(2),
        Pat::Quarter(3),
        Pat::Trace,
        Pat::Virt,
    ];

    /// A dense index, for tables of per-pattern values: the fixed patterns,
    /// then each group's two in turn.
    pub fn index(self) -> usize {
        match self {
            Pat::Alpha => 0,
            Pat::Half(i) => 1 + i,
            Pat::Quarter(i) => 3 + i,
            Pat::Trace => 7,
            Pat::Virt => 8,
            Pat::Pack(g) => 9 + 2 * g,
            Pat::Tail(g) => 10 + 2 * g,
        }
    }
}

/// How a fold's claims reach its partials.
pub enum Opening {
    /// Packing: per group, in order, its point's segments and its claims
    /// (paper (59), (71), (72)).
    Pack(Vec<PackGroup>),
    /// Evaluation trace after the tensor reduction: the packed point's
    /// segments, `θ` and the reduction's final value (paper (98), (101)).
    Trace {
        rho_pack: Vec<Fp2>,
        rho_pos: Vec<Fp2>,
        rho_blk: Vec<Fp2>,
        theta: Fp2,
        value: Fp2,
    },
}

/// One packing group's claims, all at its point: the point's packing, tail
/// and position segments under the group's level, and per claim its blocks,
/// block point, batching weight and value.
#[derive(Clone, Debug)]
pub struct PackGroup {
    pub r_pack: Vec<Fp2>,
    pub r_tail: Vec<Fp2>,
    pub r_pos: Vec<Fp2>,
    pub claims: Vec<Claim>,
}

/// One packing claim: blocks `[first, first + blocks)` of the fold hold a
/// vector whose value at `(r_pack, r_tail, r_pos, r_blk)` is `value`.
#[derive(Clone, Debug)]
pub struct Claim {
    pub first: usize,
    pub blocks: usize,
    pub r_blk: Vec<Fp2>,
    pub weight: Fp2,
    pub value: Fp2,
}

/// Everything public one fold's relation reads.
pub struct Public<'a> {
    /// The fold's groups, each its level and its commitments' blocks
    /// ([`crate::params::Schedule::parts`]): at the root the batch's, after
    /// it the one witness. Every field the groups share is read from the
    /// first.
    pub parts: &'a [(&'a Level, Vec<usize>)],
    pub layout: &'a Layout,
    /// The setup prefix, which only [`relation`]'s whole weights read: the
    /// verifier, which reads no setup (`docs/spec/pcs.md` §4.1), gives none.
    pub setup: &'a [Fp],
    /// One per block of the fold, in its order: at the root, the batch's.
    pub challenges: &'a [Sparse],
    pub alpha: Fp2,
    pub opening: &'a Opening,
    /// Per outer slice, then per opening slice: the second map's image
    /// (compressed) or the raw image.
    pub payloads: &'a [Vec<Fp>],
}

/// The 64-entry patterns of one fold.
pub struct Patterns {
    alpha: Vec<Fp2>,
    /// Per packing group.
    pack: Vec<Vec<Fp2>>,
    tail: Vec<Vec<Fp2>>,
    trace: Vec<Fp2>,
    virt: Vec<Fp2>,
}

impl Patterns {
    pub fn new(p: &Public, r_virt: Option<&[Fp2]>) -> Patterns {
        let alpha = powers(p.alpha, CHUNK);
        let zero = vec![Fp2::ZERO; CHUNK];
        let (mut pack, mut tail, mut trace) = (Vec::new(), Vec::new(), zero.clone());
        match p.opening {
            Opening::Pack(groups) => {
                let stride = p.parts[0].0.stride();
                for g in groups {
                    let eq_pack = eq_table(&g.r_pack);
                    pack.push(
                        (0..CHUNK)
                            .map(|k| eq_pack[k % stride] * alpha[k / stride])
                            .collect(),
                    );
                    tail.push(eq_table(&g.r_tail[..6]));
                }
            }
            Opening::Trace { rho_pack, .. } => trace = trace_weights(&eq_table(rho_pack)),
        }
        let virt = r_virt.map_or(zero, |r| eq_table(&r[..6]));
        Patterns {
            alpha,
            pack,
            tail,
            trace,
            virt,
        }
    }

    /// Every pattern of the fold, in [`Pat::index`] order.
    pub fn all(&self) -> impl Iterator<Item = Pat> {
        let groups = (0..self.pack.len()).flat_map(|g| [Pat::Pack(g), Pat::Tail(g)]);
        Pat::FIXED.into_iter().chain(groups)
    }

    /// The number of patterns: one past the largest [`Pat::index`].
    pub fn count(&self) -> usize {
        Pat::FIXED.len() + 2 * self.pack.len()
    }

    pub fn get(&self, p: Pat, k: usize) -> Fp2 {
        let within = |i: usize, w: usize| {
            if k / w == i {
                self.alpha[k % w]
            } else {
                Fp2::ZERO
            }
        };
        match p {
            Pat::Alpha => self.alpha[k],
            Pat::Half(i) => within(i, 32),
            Pat::Quarter(i) => within(i, 16),
            Pat::Trace => self.trace[k],
            Pat::Virt => self.virt[k],
            Pat::Pack(g) => self.pack[g][k],
            Pat::Tail(g) => self.tail[g][k],
        }
    }
}

/// `b^u` for `u < n`, `b = 2^log`.
pub(crate) fn base_powers(log: u32, n: usize) -> Vec<Fp> {
    let b = Fp::from_u64(1 << log);
    let mut out = Vec::with_capacity(n);
    let mut x = Fp::ONE;
    for _ in 0..n {
        out.push(x);
        x *= b;
    }
    out
}

/// `α^n` by squaring.
pub(crate) fn pow(alpha: Fp2, mut n: usize) -> Fp2 {
    let (mut x, mut acc) = (alpha, Fp2::ONE);
    while n > 0 {
        if n & 1 == 1 {
            acc *= x;
        }
        x *= x;
        n >>= 1;
    }
    acc
}

pub(crate) const BETA: [Fp2; 2] = [
    Fp2::ONE,
    Fp2 {
        c0: Fp::ZERO,
        c1: Fp::ONE,
    },
];

/// Views' entries at `α`, each keyed by its `(rows, width, d)`.
pub(crate) type Views = Vec<((usize, usize, usize), Vec<Fp2>)>;

/// The index in `cache` of the view `M ∈ R_d^{rows×width}`'s entries at `α`
/// (`alpha` its powers), row-major: evaluated once a distinct view, so groups
/// of one shape, which share their `A` and `B`, and chains of one rank, which
/// share their first compression map, read it once.
pub(crate) fn view_at(
    cache: &mut Views,
    setup: &[Fp],
    alpha: &[Fp2],
    (rows, width, d): (usize, usize, usize),
) -> usize {
    if let Some(i) = cache.iter().position(|(k, _)| *k == (rows, width, d)) {
        return i;
    }
    let entries = (0..rows * width)
        .map(|rj| eval(view(setup, width, d, rj / width, rj % width), alpha))
        .collect();
    cache.push(((rows, width, d), entries));
    cache.len() - 1
}

/// Walk every row of the relation, handing `(row, chunk, pattern, weight)` to
/// `sink`, every weight whole: a setup term's ([`terms`]) its scale times its
/// view entry, read from `p.setup` at `α`, each distinct view once. Returns
/// every row's public target `Y_r(α)`, zero where none. What the prover's
/// fused sumcheck weighs, and the walk every other evaluation of the rows is
/// held to.
pub fn relation(p: &Public, sink: &mut impl FnMut(usize, usize, Pat, Fp2)) -> Vec<Fp2> {
    // A view's ring is `R_dA` (`A`), `R_64` (`B`, `D`), `R_32` (`F₁`) or
    // `R_16` (`F₂`), and a fold's groups share `d_A`.
    let l = p.parts[0].0;
    let alpha = powers(p.alpha, l.d_a.max(D_C));
    let mut views: Views = Vec::new();
    terms(p, &mut |row, chunk, pat, w, kind| {
        let w = match kind {
            Kind::Local => w,
            Kind::Setup(e) => {
                let v = view_at(&mut views, p.setup, &alpha, e.view);
                w * views[v].1[e.index()]
            }
        };
        sink(row, chunk, pat, w)
    })
}

/// Walk every row of the relation, handing `(row, chunk, pattern, weight,
/// kind)` to `sink`, a setup term's weight its scale alone; reads no setup.
/// Returns every row's public target `Y_r(α)`, zero where none.
// The loops index by the layout's own variables, each an index of a weight and
// a term of an offset formula at once.
#[allow(clippy::needless_range_loop)]
pub fn terms(p: &Public, sink: &mut impl FnMut(usize, usize, Pat, Fp2, Kind)) -> Vec<Fp2> {
    use Kind::Local;
    // Every field the fold's groups share is the first's.
    let l = p.parts[0].0;
    let lay = p.layout;
    debug_assert_eq!(p.parts.len(), lay.groups.len());
    debug_assert_eq!(p.challenges.len(), lay.blocks);
    // A value's `δ` digits in its `δ̂` places; a view's column `p·δ + u` is
    // the place `p·δ̂ + u` (`docs/spec/pcs.md` §4, Alignment).
    let (delta, places) = (l.open_digits, l.places());
    let fold_digits = p.parts.iter().map(|(g, _)| g.fold_digits).max();
    let b = base_powers(l.log_b, delta.max(fold_digits.unwrap_or(0)));
    let alpha = powers(p.alpha, l.d_a.max(l.family.dim) + 1);
    let (s_op, s_a) = (l.d_op() / CHUNK, l.d_a / CHUNK);
    // α^(64·i), the weight of a ring element's `i`th native chunk.
    let a64 = powers(pow(p.alpha, CHUNK), s_a.max(2));
    let wrap = |d: usize| pow(p.alpha, d) + Fp2::ONE;
    let at = |s: Seg, off: usize| (s.start + off) / CHUNK;
    let placed = |j: usize| (j / delta) * places + j % delta;
    let mut targets = vec![Fp2::ZERO; lay.rows()];
    // ι(c_λ)(α) = c_λ(α^stride) (paper (114)).
    let chal: Vec<Fp2> = {
        let ladder = powers(pow(p.alpha, l.stride()), l.family.dim);
        p.challenges.iter().map(|c| c.eval(&ladder)).collect()
    };
    let mut row = 0;

    for (g, ((gl, _), ga)) in p.parts.iter().zip(&lay.groups).enumerate() {
        let blocks = ga.first..ga.first + ga.blocks;
        // Its response's ring elements `x·δ_com + l` and digit plane.
        let m_a = gl.m * gl.src_digits;
        let plane = m_a * gl.d_a;
        // The group's fold row (paper (102)/(103), quotient-lifted (113)/(115)):
        // its own blocks against its own response.
        match p.opening {
            Opening::Pack(groups) => {
                // In the carrier E[Y]/(Y^dc + 1): Σ c_λ(α)·e_λ(α) − L(G·z)(α).
                let pg = &groups[g];
                let dc = l.family.dim;
                let carrier = powers(p.alpha, dc);
                let halves = dc / CHUNK;
                for lam in blocks.clone() {
                    let c = p.challenges[lam].eval(&carrier);
                    for (t, &bt) in BETA.iter().enumerate() {
                        for (u, &bu) in b[..delta].iter().enumerate() {
                            for h in 0..halves {
                                let y = t * halves + h;
                                let off = ((lam * s_op + y) * places + u) * CHUNK;
                                sink(row, at(lay.e, off), Pat::Alpha, c * bt * bu * a64[h], Local);
                            }
                        }
                    }
                }
                let src = base_powers(gl.src_log, gl.src_digits);
                let eq_pos = eq_table(&pg.r_pos);
                let shift = powers(pow(p.alpha, CHUNK / l.stride()), s_a);
                for x in 0..gl.m {
                    for lc in 0..gl.src_digits {
                        for u in 0..gl.fold_digits {
                            let w = -(eq_pos[x] * (src[lc] * b[u]));
                            let base = u * plane + (gl.src_digits * x + lc) * gl.d_a;
                            for i in 0..s_a {
                                let chunk = at(ga.z, base + i * CHUNK);
                                sink(row, chunk, Pat::Pack(g), w * shift[i], Local);
                            }
                        }
                    }
                }
                // The carrier quotient's planes, in native 64-coefficient blocks.
                for (t, &bt) in BETA.iter().enumerate() {
                    for h in 0..halves {
                        for u in 0..delta {
                            let off = ((t * halves + h) * places + u) * CHUNK;
                            sink(
                                row,
                                at(ga.q_fold, off),
                                Pat::Alpha,
                                -(wrap(dc) * bt * b[u] * a64[h]),
                                Local,
                            );
                        }
                    }
                }
            }
            Opening::Trace { rho_pos, .. } => {
                // In R_dA: Σ c_λ(α)·e_λ(α) − Σ_x a_x(α)·z_x(α), at `d_A = 64`:
                // a partial and a response element are a chunk each.
                debug_assert_eq!((s_op, s_a, gl.src_digits), (1, 1, 1));
                let eq_pos = eq_table(rho_pos);
                let (q1, q3) = (alpha[l.d_a / 4], alpha[3 * l.d_a / 4]);
                for lam in blocks.clone() {
                    for (u, &bu) in b[..delta].iter().enumerate() {
                        let off = (lam * places + u) * CHUNK;
                        sink(row, at(lay.e, off), Pat::Alpha, chal[lam] * bu, Local);
                    }
                }
                for x in 0..gl.m {
                    let ax = embed_eval(eq_pos[x], q1, q3);
                    for u in 0..gl.fold_digits {
                        let off = u * plane + x * CHUNK;
                        sink(row, at(ga.z, off), Pat::Alpha, -(ax * b[u]), Local);
                    }
                }
                for u in 0..delta {
                    let off = u * CHUNK;
                    sink(
                        row,
                        at(ga.q_fold, off),
                        Pat::Alpha,
                        -(wrap(l.d_a) * b[u]),
                        Local,
                    );
                }
            }
        }
        row += 1;

        // Its n_A inner rows: Σ ι(c_λ)·t_λ = A·z (paper (104), (114)), `A` its
        // commitments' and `λ` its blocks, numbered within it in `t`; `A` on
        // the response is the setup's part.
        let a_view = (gl.n_a, m_a, gl.d_a);
        for a in 0..gl.n_a {
            for (lam, &c) in chal[blocks.clone()].iter().enumerate() {
                for y in 0..s_a {
                    for u in 0..delta {
                        let off = (((lam * gl.n_a + a) * s_a + y) * places + u) * CHUNK;
                        sink(row, at(ga.t, off), Pat::Alpha, c * b[u] * a64[y], Local);
                    }
                }
            }
            for xp in 0..m_a {
                let entry = Kind::Setup(Entry {
                    view: a_view,
                    i: a,
                    j: xp,
                });
                for u in 0..gl.fold_digits {
                    let base = u * plane + xp * gl.d_a;
                    for i in 0..s_a {
                        let chunk = at(ga.z, base + i * CHUNK);
                        sink(row, chunk, Pat::Alpha, -(a64[i] * b[u]), entry);
                    }
                }
            }
            for i in 0..s_a {
                for u in 0..delta {
                    let off = ((a * s_a + i) * places + u) * CHUNK;
                    sink(
                        row,
                        at(ga.q_inner, off),
                        Pat::Alpha,
                        -(wrap(gl.d_a) * b[u] * a64[i]),
                        Local,
                    );
                }
            }
            row += 1;
        }
    }

    // Outer rows: every slice's B·t̂ equals its image (paper (105)), `B` its
    // group's, the view its commitment was formed under: its column
    // `p·δ + u`, piece `p` of the slice's blocks, is the place `p·δ̂ + u`.
    // `B` on the images is the setup's part.
    for ((gl, _), ga) in p.parts.iter().zip(&lay.groups) {
        let width = slice_width(gl);
        let pieces = gl.n_a * s_a;
        let b_view = (gl.n_b, width, D_C);
        for sl in ga.slices.clone() {
            let (first, blocks) = lay.slices[sl];
            let within = first - ga.first;
            for r in 0..gl.n_b {
                for j in 0..blocks * pieces * delta {
                    let off = (within * pieces * places + placed(j)) * CHUNK;
                    let entry = Kind::Setup(Entry {
                        view: b_view,
                        i: r,
                        j,
                    });
                    sink(row, at(ga.t, off), Pat::Alpha, Fp2::ONE, entry);
                }
                image(p, sl, r, row, &mut targets, sink);
                for u in 0..delta {
                    let off = ((lay.outer_row(sl) + r) * places + u) * D_C;
                    let w = -(wrap(D_C) * b[u]);
                    sink(row, at(lay.q_outer, off), Pat::Alpha, w, Local);
                }
                row += 1;
            }
        }
    }

    // Opening rows: every opening slice's D·ê_σ equals its own image (paper
    // (106)), each slice's rows its own. One view serves every slice, its
    // columns read from the first, column `p·δ + u` the place `p·δ̂ + u`:
    // the last slice is zero-padded. `D` on the partials is the setup's part.
    let d_width = open_width(l);
    let per_block = s_op * delta;
    let d_view = (l.n_d, d_width, D_C);
    for (o, &(first, blocks)) in lay.opens.iter().enumerate() {
        debug_assert!(blocks * per_block <= d_width);
        for r in 0..l.n_d {
            for j in 0..blocks * per_block {
                let off = (first * s_op * places + placed(j)) * CHUNK;
                let entry = Kind::Setup(Entry {
                    view: d_view,
                    i: r,
                    j,
                });
                sink(row, at(lay.e, off), Pat::Alpha, Fp2::ONE, entry);
            }
            image(p, lay.slices.len() + o, r, row, &mut targets, sink);
            for u in 0..delta {
                let off = ((o * l.n_d + r) * places + u) * D_C;
                let w = -(wrap(D_C) * b[u]);
                sink(row, at(lay.q_open, off), Pat::Alpha, w, Local);
            }
            row += 1;
        }
    }

    // Compression (paper (47)), per chain: F1·û₁ = G(û₂), then F2·û₂ = payload.
    // Chains of one rank share their first map, and every chain the second:
    // the maps on the chains' digits are the setup's part.
    if l.compress {
        let chains = lay.chains();
        for ch in 0..chains {
            let (first, rank) = lay.chain(ch);
            let m1 = rank * D_C * Q_BITS / D_F1;
            for j in 0..m1 {
                let entry = Kind::Setup(Entry {
                    view: (1, m1, D_F1),
                    i: 0,
                    j,
                });
                let chunk = at(lay.c1, first + j * D_F1);
                sink(row, chunk, Pat::Half(j % 2), Fp2::ONE, entry);
            }
            for i in 0..Q_BITS {
                let off = (ch * Q_BITS + i) * D_F1;
                sink(
                    row,
                    at(lay.c2, off),
                    Pat::Half(i % 2),
                    -Fp2::from(Fp::from_u64(1 << i)),
                    Local,
                );
            }
            for u in 0..delta {
                let k = ch * places + u;
                sink(
                    row,
                    at(lay.q1, k * D_F1),
                    Pat::Half(k % 2),
                    -(wrap(D_F1) * b[u]),
                    Local,
                );
            }
            row += 1;
        }
        let m2 = D_F1 * Q_BITS / D_F2;
        for ch in 0..chains {
            for j in 0..m2 {
                let entry = Kind::Setup(Entry {
                    view: (1, m2, D_F2),
                    i: 0,
                    j,
                });
                let off = ch * D_F1 * Q_BITS + j * D_F2;
                sink(row, at(lay.c2, off), Pat::Quarter(j % 4), Fp2::ONE, entry);
            }
            targets[row] = eval(&p.payloads[ch], &alpha);
            for u in 0..delta {
                let k = ch * places + u;
                sink(
                    row,
                    at(lay.q2, k * D_F2),
                    Pat::Quarter(k % 4),
                    -(wrap(D_F2) * b[u]),
                    Local,
                );
            }
            row += 1;
        }
    }

    // The scalar row (paper (100), (101)): every claim's partials contracted
    // at its group's point, under its weight.
    match p.opening {
        Opening::Pack(groups) => {
            for (g, pg) in groups.iter().enumerate() {
                let top = pg.r_tail[6];
                let hi = [Fp2::ONE - top, top];
                for cl in &pg.claims {
                    let eq_blk = eq_table(&cl.r_blk);
                    for lb in 0..cl.blocks {
                        let lam = cl.first + lb;
                        for (t, &bt) in BETA.iter().enumerate() {
                            for (u, &bu) in b[..delta].iter().enumerate() {
                                for (h, &eh) in hi.iter().enumerate() {
                                    let off = ((lam * s_op + 2 * t + h) * places + u) * CHUNK;
                                    let w = cl.weight * eq_blk[lb] * bt * bu * eh;
                                    sink(row, at(lay.e, off), Pat::Tail(g), w, Local);
                                }
                            }
                        }
                    }
                    targets[row] += cl.weight * cl.value;
                }
            }
        }
        Opening::Trace {
            rho_blk,
            theta,
            value,
            ..
        } => {
            let eq_blk = eq_table(rho_blk);
            for lam in 0..lay.blocks {
                for (u, &bu) in b[..delta].iter().enumerate() {
                    let off = (lam * places + u) * CHUNK;
                    let w = *theta * eq_blk[lam] * bu;
                    sink(row, at(lay.e, off), Pat::Trace, w, Local);
                }
            }
            targets[row] = *value;
        }
    }
    debug_assert_eq!(row + 1, lay.rows());
    targets
}

/// The image of chain `ch` (an outer slice, or opening slice `ch − slices`),
/// its row `r`: with compression the recomposition `G(û₁)` of its first binary
/// digits, a witness term (paper L.1: digit `i` of coefficient `v` at
/// `v + rank·64·i`), local; without, its raw payload, a target.
#[allow(clippy::needless_range_loop)]
fn image(
    p: &Public,
    ch: usize,
    r: usize,
    row: usize,
    targets: &mut [Fp2],
    sink: &mut impl FnMut(usize, usize, Pat, Fp2, Kind),
) {
    let lay = p.layout;
    if p.parts[0].0.compress {
        let (first, rank) = lay.chain(ch);
        for i in 0..Q_BITS {
            let chunk = (lay.c1.start + first + (r + rank * i) * D_C) / CHUNK;
            let w = -Fp2::from(Fp::from_u64(1 << i));
            sink(row, chunk, Pat::Alpha, w, Kind::Local);
        }
    } else {
        let alpha = powers(p.alpha, D_C);
        targets[row] = eval(&p.payloads[ch][r * D_C..(r + 1) * D_C], &alpha);
    }
}

/// The Euclidean route's binding of the response-norm evaluation to the
/// response digits (paper (91)): `η_norm·b^a·eq(r_virt, u)` on digit `a` of
/// response coefficient `u = x·d_A + k`, in plane `a` at `(a·m + x)·d_A + k`.
/// Not a batched row: the fused sumcheck adds it as is. A Euclidean level is
/// a trace level, whose input is one group.
#[allow(clippy::needless_range_loop)]
pub fn norm_binding(
    l: &Level,
    lay: &Layout,
    eta: Fp2,
    r_virt: &[Fp2],
    sink: &mut impl FnMut(usize, Pat, Fp2),
) {
    debug_assert_eq!((l.d_a, lay.groups.len()), (CHUNK, 1));
    let b = base_powers(l.log_b, l.fold_digits);
    let bits = l.m.trailing_zeros() as usize;
    let low = eq_table(&r_virt[6..6 + bits]);
    let rest: Fp2 = r_virt[6 + bits..]
        .iter()
        .fold(Fp2::ONE, |acc, &r| acc * (Fp2::ONE - r));
    let z = lay.groups[0].z.start;
    for x in 0..l.m {
        for (a, &ba) in b.iter().enumerate() {
            let chunk = (z + (a * l.m + x) * CHUNK) / CHUNK;
            sink(chunk, Pat::Virt, eta * low[x] * rest * ba);
        }
    }
}
