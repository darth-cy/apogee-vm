//! A fold's relation contracted against `eq(r₂, ·)` run by run
//! (`docs/spec/pcs.md` §4): the value [`relation`] handed to the walk's
//! [`Contraction`] gives, without visiting the successor's chunks.
//!
//! Every loop of [`relation`] that reads consecutive chunks lays one fixed
//! vector of weights — a block's partial or inner-image digits against their
//! base and `α` powers, a response digit's ring element, a view's row — on a
//! **run** of chunks, under one scalar. A chunk's `eq(r₂[6..], c)` is the table
//! of its index's low six bits times the table of the rest, so a run's sum is
//! its weights' **bucket sums**, each bucket of 64 chunks' weights against the
//! low table, against the high table at the buckets the run covers. A run's
//! bucket sums depend on where it starts only through the start's low six
//! bits, and the aligned layout (R10) starts a vector's runs at one offset or
//! a few — a block's inner image is `32·δ̂` chunks at the root, a response
//! digit's ring element 32, every run at a multiple of its length — so they
//! are formed once an offset, and a run costs one product a bucket. A vector
//! over a value's digits is laid in its `δ̂` places, zero on the padding; a
//! setup view's row, in its commitment's `δ` geometry, is spread to them. The
//! value is the walk's exactly: the same terms, summed in another order in a
//! field.
//!
//! [`relation`]: crate::relation::relation
//! [`Contraction`]: crate::verify::Contraction

use alloc::vec;
use alloc::vec::Vec;

use field::{Fp, Fp2};
use poly::{eq_eval, eq_table};

use crate::params::{D_C, D_F1, D_F2, Q_BITS};
use crate::relation::{
    base_powers, open_width, pow, slice_width, view_at, Layout, Opening, Pat, Patterns, Public,
    Seg, Views, BETA, CHUNK,
};
use crate::ring::{embed_eval, eval, powers};

/// The chunks of a bucket, `2^LOW`: the low table's.
const LOW: usize = 6;

/// `eq(r, c)` at a chunk index `c`, `r = r₂[6..]`: the table of `c`'s low `v`
/// bits times that of the rest, itself two half tables.
struct Eq {
    v: usize,
    low: Vec<Fp2>,
    hl: Vec<Fp2>,
    hh: Vec<Fp2>,
    hb: usize,
}

impl Eq {
    fn new(r: &[Fp2]) -> Eq {
        let v = LOW.min(r.len());
        let rest = &r[v..];
        let hb = rest.len() / 2;
        Eq {
            v,
            low: eq_table(&r[..v]),
            hl: eq_table(&rest[..hb]),
            hh: eq_table(&rest[hb..]),
            hb,
        }
    }

    /// `eq` of bucket `h`: its chunks' high bits.
    fn high(&self, h: usize) -> Fp2 {
        self.hl[h & ((1 << self.hb) - 1)] * self.hh[h >> self.hb]
    }

    /// `eq(r, c)` of one chunk.
    fn at(&self, c: usize) -> Fp2 {
        self.low[c & ((1 << self.v) - 1)] * self.high(c >> self.v)
    }

    /// `Σ_k s[k]·eq` of bucket `h + k`, the high half table's factor taken once
    /// a change of it.
    fn across(&self, h: usize, s: &[Fp2]) -> Fp2 {
        let mask = (1 << self.hb) - 1;
        let mut total = Fp2::ZERO;
        let mut k = 0;
        while k < s.len() {
            let top = (h + k) >> self.hb;
            let end = s.len().min(((top + 1) << self.hb) - h);
            let mut part = Fp2::ZERO;
            for (i, &x) in s[k..end].iter().enumerate() {
                part += x * self.hl[(h + k + i) & mask];
            }
            total += part * self.hh[top];
            k = end;
        }
        total
    }
}

/// The runs of one fixed vector of weights `w`: `Σ_{j < len} w[j]·eq(start + j)`
/// for a run of `len ≤ w.len()` chunks from `start`. Its bucket sums at an
/// offset, `start mod 2^v`, are formed the first time a run starts there.
struct Runs {
    w: Vec<Fp2>,
    at: Vec<Vec<Fp2>>,
}

impl Runs {
    fn new(w: Vec<Fp2>) -> Runs {
        Runs {
            w,
            at: vec![Vec::new(); 1 << LOW],
        }
    }

    fn sum(&mut self, eq: &Eq, start: usize, len: usize) -> Fp2 {
        debug_assert!(len <= self.w.len());
        if len == 0 {
            return Fp2::ZERO;
        }
        let mask = (1 << eq.v) - 1;
        let off = start & mask;
        if self.at[off].is_empty() {
            let mut s = vec![Fp2::ZERO; (off + self.w.len()).div_ceil(1 << eq.v)];
            for (j, &x) in self.w.iter().enumerate() {
                s[(off + j) >> eq.v] += x * eq.low[(off + j) & mask];
            }
            self.at[off] = s;
        }
        let (s, h) = (&self.at[off], start >> eq.v);
        if len == self.w.len() {
            return eq.across(h, s);
        }
        // A prefix: its whole buckets, then the one it ends inside, summed here.
        let end = off + len;
        let whole = end >> eq.v;
        let mut total = eq.across(h, &s[..whole]);
        if end & mask != 0 {
            let from = (whole << eq.v).saturating_sub(off);
            let part = (from..len).fold(Fp2::ZERO, |a, j| a + self.w[j] * eq.low[(off + j) & mask]);
            total += part * eq.high(h + whole);
        }
        total
    }
}

/// The setup prefix a fold's `A`, `B` and `D` views read, at `α`, one value an
/// element of `R_64`: `e[k] = Σ_{i < 64} setup[64k + i]·α^i`. Every entry of
/// those views starts on a multiple of 64 coefficients, so an entry of `R_d`,
/// `d = 64·s`, is `Σ_{i < s} α^(64i)·e[entry·s + i]` and a row of `B` or `D` is a
/// run of `e` itself: one pass over the prefix gives what `view_at` gives view
/// by view.
struct Prefix(Vec<Fp2>);

impl Prefix {
    /// The first `units` elements of `R_64`, `alpha` at least 64 powers.
    fn new(setup: &[Fp], alpha: &[Fp2], units: usize) -> Prefix {
        let e = setup[..units * CHUNK]
            .chunks_exact(CHUNK)
            .map(|c| dot(c, &alpha[..CHUNK]))
            .collect();
        Prefix(e)
    }

    /// The view `M ∈ R_d^{rows×width}`'s entries at `α`, row-major, `a64` the
    /// powers `α^(64i)`.
    fn view(&self, a64: &[Fp2], (rows, width, d): (usize, usize, usize)) -> Vec<Fp2> {
        let s = d / CHUNK;
        self.0[..rows * width * s]
            .chunks_exact(s)
            .map(|e| {
                e.iter()
                    .zip(a64)
                    .fold(Fp2::ZERO, |acc, (&x, &w)| acc + w * x)
            })
            .collect()
    }
}

/// `Σ_i x_i·w_i` for base `x` and extension `w`: each coordinate's 128-bit
/// products summed with their carries out of 128 bits counted, a carry being
/// `2^128 ≡ 59² = 3481`, and reduced once.
fn dot(x: &[Fp], w: &[Fp2]) -> Fp2 {
    let mut acc = [(0u128, 0u64); 2];
    for (&a, w) in x.iter().zip(w) {
        let a = a.to_u64() as u128;
        for (lane, c) in acc.iter_mut().zip([w.c0, w.c1]) {
            let (s, carry) = lane.0.overflowing_add(a * c.to_u64() as u128);
            *lane = (s, lane.1 + carry as u64);
        }
    }
    let r = |(s, k): (u128, u64)| Fp::from_u128(s) + Fp::from_u64(3481 * k);
    Fp2 {
        c0: r(acc[0]),
        c1: r(acc[1]),
    }
}

/// The runs of one row of a `B` or `D` view, `width` wide: a run of the
/// prefix, formed once a view and row, its columns `p·δ + u` spread to the
/// witness's places `p·δ̂ + u` (`delta`, `places`), zero on the padding.
fn row_runs(
    cache: &mut Vec<((usize, usize), Runs)>,
    e: &Prefix,
    width: usize,
    r: usize,
    (delta, places): (usize, usize),
) -> usize {
    if let Some(i) = cache.iter().position(|(k, _)| *k == (width, r)) {
        return i;
    }
    debug_assert!(width.is_multiple_of(delta));
    let mut w = vec![Fp2::ZERO; width / delta * places];
    for (p, piece) in e.0[r * width..(r + 1) * width]
        .chunks_exact(delta)
        .enumerate()
    {
        w[p * places..p * places + delta].copy_from_slice(piece);
    }
    cache.push(((width, r), Runs::new(w)));
    cache.len() - 1
}

/// `f(y, u)` over a run of `pieces` values' digits in their `δ̂` places,
/// `y·δ̂ + u`, zero at a padding place `u ≥ δ`.
fn spread(
    pieces: usize,
    (delta, places): (usize, usize),
    f: impl Fn(usize, usize) -> Fp2,
) -> Vec<Fp2> {
    (0..pieces * places)
        .map(|j| {
            let (y, u) = (j / places, j % places);
            if u < delta {
                f(y, u)
            } else {
                Fp2::ZERO
            }
        })
        .collect()
}

/// What [`relation`]`(p)` into the walk's [`Contraction`] at `r₂`, under the
/// row weights `eq_rows`, gives — with, on the Euclidean route, [`norm_binding`]
/// at `norm = (η_norm, r_virt)` into the same, as is: the contraction, and
/// every row's target. Formed run by run (the module's docs); the same value.
///
/// [`relation`]: crate::relation::relation
/// [`Contraction`]: crate::verify::Contraction
/// [`norm_binding`]: crate::relation::norm_binding
// The loops index by the layout's own variables, as `relation`'s do.
#[allow(clippy::needless_range_loop)]
pub fn contract(
    p: &Public,
    eq_rows: &[Fp2],
    r2: &[Fp2],
    norm: Option<(Fp2, &[Fp2])>,
) -> (Fp2, Vec<Fp2>) {
    // Every field the fold's groups share is the first's.
    let l = p.parts[0].0;
    let lay = p.layout;
    debug_assert_eq!(p.parts.len(), lay.groups.len());
    debug_assert_eq!(p.challenges.len(), lay.blocks);
    debug_assert_eq!(D_C, CHUNK);
    let (delta, places) = (l.open_digits, l.places());
    let geometry = (delta, places);
    let fold_digits = p.parts.iter().map(|(g, _)| g.fold_digits).max();
    let b = base_powers(l.log_b, delta.max(fold_digits.unwrap_or(0)));
    let bx: Vec<Fp2> = b.iter().map(|&x| Fp2::from(x)).collect();
    let alpha = powers(p.alpha, l.d_a.max(l.family.dim) + 1);
    let (s_op, s_a) = (l.d_op() / CHUNK, l.d_a / CHUNK);
    // α^(64·i), the weight of a ring element's `i`th native chunk.
    let a64 = powers(pow(p.alpha, CHUNK), s_a.max(2));
    let wrap = |d: usize| pow(p.alpha, d) + Fp2::ONE;
    let at = |s: Seg| s.start / CHUNK;
    let mut targets = vec![Fp2::ZERO; lay.rows()];
    // ι(c_λ)(α) = c_λ(α^stride) (paper (114)).
    let chal: Vec<Fp2> = {
        let ladder = powers(pow(p.alpha, l.stride()), l.family.dim);
        p.challenges.iter().map(|c| c.eval(&ladder)).collect()
    };
    // `A`, `B` and `D` from one pass over the prefix they read; the
    // compression maps, in `R_32` and `R_16`, view by view.
    let units = p
        .parts
        .iter()
        .flat_map(|(g, _)| {
            let a = g.n_a * g.m * g.src_digits * g.d_a / CHUNK;
            [a, g.n_b * slice_width(g)]
        })
        .fold(l.n_d * open_width(l), usize::max);
    let prefix = Prefix::new(p.setup, &alpha, units);
    let mut a_views: Vec<((usize, usize, usize), Vec<Fp2>)> = Vec::new();
    let mut views: Views = Vec::new();
    // Each pattern against eq(r₂[..6], ·), as the walk's sink holds it.
    let g: Vec<Fp2> = {
        let pats = Patterns::new(p, norm.map(|(_, r)| r));
        let low = eq_table(&r2[..6]);
        let mut g = vec![Fp2::ZERO; pats.count()];
        for pat in pats.all() {
            g[pat.index()] = (0..CHUNK).fold(Fp2::ZERO, |a, k| a + pats.get(pat, k) * low[k]);
        }
        g
    };
    let gp = |pat: Pat| g[pat.index()];
    let eq = Eq::new(&r2[6..]);
    let mut total = Fp2::ZERO;
    let mut row = 0;

    // The vectors of weights every group's runs share: a full-field value's
    // digits, `b^u`, from its first place; a block's partials' digits under
    // the carrier, `y·δ̂ + u ↦ β_t·b^u·α^(64h)` for `y = t·halves + h`, which
    // the fold row's quotient also has; and a block's inner image's digits,
    // `y·δ̂ + u ↦ b^u·α^(64y)`, which each inner row's quotient also has.
    let mut digits = Runs::new(bx[..delta].to_vec());
    let halves = l.family.dim / CHUNK;
    let mut carrier = Runs::new(match p.opening {
        Opening::Pack(_) => spread(s_op, geometry, |y, u| {
            BETA[y / halves] * b[u] * a64[y % halves]
        }),
        Opening::Trace { .. } => Vec::new(),
    });
    let mut inner = Runs::new(spread(s_a, geometry, |y, u| a64[y] * b[u]));

    for (gi, ((gl, _), ga)) in p.parts.iter().zip(&lay.groups).enumerate() {
        let blocks = ga.first..ga.first + ga.blocks;
        let fd = gl.fold_digits;
        // Its response: ring element `xp = x·δ_com + l` of plane `u` is
        // `s_A` chunks from `(u·m_a + xp)·s_A`.
        let m_a = gl.m * gl.src_digits;
        // The group's fold row (paper (102)/(103), quotient-lifted (113)/(115)).
        match p.opening {
            Opening::Pack(groups) => {
                let pg = &groups[gi];
                let dc = l.family.dim;
                let pows = powers(p.alpha, dc);
                let len = s_op * places;
                let mut e = Fp2::ZERO;
                for lam in blocks.clone() {
                    let c = p.challenges[lam].eval(&pows);
                    e += c * carrier.sum(&eq, at(lay.e) + lam * len, len);
                }
                let src = base_powers(gl.src_log, gl.src_digits);
                let eq_pos = eq_table(&pg.r_pos);
                let mut ring = Runs::new(powers(pow(p.alpha, CHUNK / l.stride()), s_a));
                let mut z = Fp2::ZERO;
                for x in 0..gl.m {
                    let mut zx = Fp2::ZERO;
                    for lc in 0..gl.src_digits {
                        let xp = gl.src_digits * x + lc;
                        let mut zl = Fp2::ZERO;
                        for u in 0..fd {
                            let start = at(ga.z) + (u * m_a + xp) * s_a;
                            zl += ring.sum(&eq, start, s_a) * b[u];
                        }
                        zx += zl * src[lc];
                    }
                    z += eq_pos[x] * zx;
                }
                let q = wrap(dc) * carrier.sum(&eq, at(ga.q_fold), len);
                total += eq_rows[row] * (gp(Pat::Alpha) * (e - q) - gp(Pat::Pack(gi)) * z);
            }
            Opening::Trace { rho_pos, .. } => {
                let eq_pos = eq_table(rho_pos);
                let (q1, q3) = (alpha[l.d_a / 4], alpha[3 * l.d_a / 4]);
                let mut e = Fp2::ZERO;
                for lam in blocks.clone() {
                    e += chal[lam] * digits.sum(&eq, at(lay.e) + lam * places, delta);
                }
                // At `d_A = 64` a response element is a chunk, and plane `u`
                // the run of `m` chunks from `u·m` under `a_x(α)`.
                let ax: Vec<Fp2> = (0..gl.m).map(|x| embed_eval(eq_pos[x], q1, q3)).collect();
                let mut positions = Runs::new(ax);
                let mut z = Fp2::ZERO;
                for u in 0..fd {
                    z += positions.sum(&eq, at(ga.z) + u * gl.m, gl.m) * b[u];
                }
                let q = wrap(l.d_a) * digits.sum(&eq, at(ga.q_fold), delta);
                total += eq_rows[row] * gp(Pat::Alpha) * (e - z - q);
            }
        }
        row += 1;

        // Its n_A inner rows (paper (104), (114)): every row reads each
        // response digit's ring element, whose run sums are found once.
        let key = (gl.n_a, m_a, gl.d_a);
        let at_a = match a_views.iter().position(|(k, _)| *k == key) {
            Some(i) => i,
            None => {
                a_views.push((key, prefix.view(&a64, key)));
                a_views.len() - 1
            }
        };
        let mut ring = Runs::new(a64[..s_a].to_vec());
        let response: Vec<Fp2> = (0..m_a)
            .map(|xp| {
                (0..fd).fold(Fp2::ZERO, |acc, u| {
                    acc + ring.sum(&eq, at(ga.z) + (u * m_a + xp) * s_a, s_a) * b[u]
                })
            })
            .collect();
        let len = s_a * places;
        for a in 0..gl.n_a {
            let mut t = Fp2::ZERO;
            for (lam, &c) in chal[blocks.clone()].iter().enumerate() {
                t += c * inner.sum(&eq, at(ga.t) + (lam * gl.n_a + a) * len, len);
            }
            let a_eval = &a_views[at_a].1[a * m_a..(a + 1) * m_a];
            let z = a_eval
                .iter()
                .zip(&response)
                .fold(Fp2::ZERO, |acc, (&ae, &s)| acc + ae * s);
            let q = wrap(gl.d_a) * inner.sum(&eq, at(ga.q_inner) + a * len, len);
            total += eq_rows[row] * gp(Pat::Alpha) * (t - z - q);
            row += 1;
        }
    }

    // An image's witness terms with compression (paper L.1: digit `i` of its
    // row `r`'s coefficients is chunk `r + rank·i` of its chain), one vector
    // of weights a rank and row; without, its raw payload, a target.
    let mut images: Vec<((usize, usize), Runs)> = Vec::new();
    let mut image = |ch: usize, r: usize, row: usize, targets: &mut [Fp2]| -> Fp2 {
        if !l.compress {
            targets[row] = eval(&p.payloads[ch][r * D_C..(r + 1) * D_C], &alpha);
            return Fp2::ZERO;
        }
        let (first, rank) = lay.chain(ch);
        let i = match images.iter().position(|(k, _)| *k == (rank, r)) {
            Some(i) => i,
            None => {
                let mut w = vec![Fp2::ZERO; rank * Q_BITS];
                for i in 0..Q_BITS {
                    w[r + rank * i] = -Fp2::from(Fp::from_u64(1 << i));
                }
                images.push(((rank, r), Runs::new(w)));
                images.len() - 1
            }
        };
        images[i]
            .1
            .sum(&eq, at(lay.c1) + first / CHUNK, rank * Q_BITS)
    };

    // Outer rows (paper (105)): each slice's inner images against its group's
    // `B`, a prefix of the view's row spread to the places.
    let mut b_runs: Vec<((usize, usize), Runs)> = Vec::new();
    for ((gl, _), ga) in p.parts.iter().zip(&lay.groups) {
        let width = slice_width(gl);
        let per_block = gl.n_a * s_a * places;
        for sl in ga.slices.clone() {
            let (first, blocks) = lay.slices[sl];
            let within = first - ga.first;
            for r in 0..gl.n_b {
                let start = at(ga.t) + within * per_block;
                let k = row_runs(&mut b_runs, &prefix, width, r, geometry);
                let t = b_runs[k].1.sum(&eq, start, blocks * per_block);
                let img = image(sl, r, row, &mut targets);
                let q_at = at(lay.q_outer) + (lay.outer_row(sl) + r) * places;
                let q = wrap(D_C) * digits.sum(&eq, q_at, delta);
                total += eq_rows[row] * gp(Pat::Alpha) * (t + img - q);
                row += 1;
            }
        }
    }

    // Opening rows (paper (106)): each opening slice's partials against `D`,
    // a prefix of the view's row spread to the places.
    let d_width = open_width(l);
    let per_block = s_op * places;
    let mut d_runs: Vec<((usize, usize), Runs)> = Vec::new();
    for (o, &(first, blocks)) in lay.opens.iter().enumerate() {
        debug_assert!(blocks * s_op * delta <= d_width);
        for r in 0..l.n_d {
            let start = at(lay.e) + first * per_block;
            let k = row_runs(&mut d_runs, &prefix, d_width, r, geometry);
            let e = d_runs[k].1.sum(&eq, start, blocks * per_block);
            let img = image(lay.slices.len() + o, r, row, &mut targets);
            let q_at = at(lay.q_open) + (o * l.n_d + r) * places;
            let q = wrap(D_C) * digits.sum(&eq, q_at, delta);
            total += eq_rows[row] * gp(Pat::Alpha) * (e + img - q);
            row += 1;
        }
    }

    // Compression (paper (47)), per chain: F1·û₁ = G(û₂), then F2·û₂ =
    // payload. A chunk of `c1` holds two of the first map's terms, halves of
    // one `R_64` element; a chunk of `c2` two digit planes' recompositions
    // and four of the second map's terms.
    if l.compress {
        let chains = lay.chains();
        let half = [gp(Pat::Half(0)), gp(Pat::Half(1))];
        let two = |i: usize| Fp2::from(Fp::from_u64(1 << i));
        let c2_len = Q_BITS * D_F1 / CHUNK;
        let mut recompose = Runs::new(
            (0..c2_len)
                .map(|k| -(two(2 * k) * half[0] + two(2 * k + 1) * half[1]))
                .collect(),
        );
        let mut first_map: Vec<(usize, Runs)> = Vec::new();
        for ch in 0..chains {
            let (first, rank) = lay.chain(ch);
            let m1 = rank * D_C * Q_BITS / D_F1;
            let at_f1 = view_at(&mut views, p.setup, &alpha, (1, m1, D_F1));
            let i = match first_map.iter().position(|(m, _)| *m == m1) {
                Some(i) => i,
                None => {
                    let fe = &views[at_f1].1;
                    let w = (0..m1 / 2)
                        .map(|c| fe[2 * c] * half[0] + fe[2 * c + 1] * half[1])
                        .collect();
                    first_map.push((m1, Runs::new(w)));
                    first_map.len() - 1
                }
            };
            let mut s = first_map[i].1.sum(&eq, at(lay.c1) + first / CHUNK, m1 / 2);
            s += recompose.sum(&eq, at(lay.c2) + ch * c2_len, c2_len);
            for u in 0..delta {
                let k = ch * places + u;
                let c = (lay.q1.start + k * D_F1) / CHUNK;
                s -= half[k % 2] * wrap(D_F1) * b[u] * eq.at(c);
            }
            total += eq_rows[row] * s;
            row += 1;
        }
        let m2 = D_F1 * Q_BITS / D_F2;
        let at_f2 = view_at(&mut views, p.setup, &alpha, (1, m2, D_F2));
        let quarter: [Fp2; 4] = core::array::from_fn(|i| gp(Pat::Quarter(i)));
        let mut second_map = Runs::new({
            let fe = &views[at_f2].1;
            (0..m2 / 4)
                .map(|c| (0..4).fold(Fp2::ZERO, |a, i| a + fe[4 * c + i] * quarter[i]))
                .collect()
        });
        for ch in 0..chains {
            let mut s = second_map.sum(&eq, at(lay.c2) + ch * c2_len, m2 / 4);
            targets[row] = eval(&p.payloads[ch], &alpha);
            for u in 0..delta {
                let k = ch * places + u;
                let c = (lay.q2.start + k * D_F2) / CHUNK;
                s -= quarter[k % 4] * wrap(D_F2) * b[u] * eq.at(c);
            }
            total += eq_rows[row] * s;
            row += 1;
        }
    }

    // The scalar row (paper (100), (101)): every claim's partials contracted
    // at its group's point, under its weight, a block's partials one run.
    match p.opening {
        Opening::Pack(groups) => {
            for (gi, pg) in groups.iter().enumerate() {
                let top = pg.r_tail[6];
                let hi = [Fp2::ONE - top, top];
                debug_assert_eq!(s_op, 4);
                let mut partials = Runs::new(spread(s_op, geometry, |y, u| {
                    BETA[y / 2] * b[u] * hi[y % 2]
                }));
                let mut sum = Fp2::ZERO;
                for cl in &pg.claims {
                    let eq_blk = eq_table(&cl.r_blk);
                    let mut s = Fp2::ZERO;
                    for lb in 0..cl.blocks {
                        let start = at(lay.e) + (cl.first + lb) * s_op * places;
                        s += eq_blk[lb] * partials.sum(&eq, start, s_op * places);
                    }
                    sum += cl.weight * s;
                    targets[row] += cl.weight * cl.value;
                }
                total += eq_rows[row] * gp(Pat::Tail(gi)) * sum;
            }
        }
        Opening::Trace {
            rho_blk,
            theta,
            value,
            ..
        } => {
            let eq_blk = eq_table(rho_blk);
            let mut sum = Fp2::ZERO;
            for lam in 0..lay.blocks {
                sum += eq_blk[lam] * digits.sum(&eq, at(lay.e) + lam * places, delta);
            }
            total += eq_rows[row] * gp(Pat::Trace) * *theta * sum;
            targets[row] = *value;
        }
    }
    debug_assert_eq!(row + 1, lay.rows());

    // The Euclidean route's norm binding (paper (91)), added as is: a trace
    // level's, whose input is one group.
    if let Some((eta, r_virt)) = norm {
        debug_assert_eq!((l.d_a, lay.groups.len()), (CHUNK, 1));
        let fd = l.fold_digits;
        let bits = l.m.trailing_zeros() as usize;
        let low = eq_table(&r_virt[6..6 + bits]);
        let rest: Fp2 = r_virt[6 + bits..]
            .iter()
            .fold(Fp2::ONE, |acc, &r| acc * (Fp2::ONE - r));
        // Plane `a`: the run of `m` chunks from `a·m` under `eq(r_virt, x)`.
        let mut positions = Runs::new(low);
        let z = at(lay.groups[0].z);
        let mut sum = Fp2::ZERO;
        for a in 0..fd {
            sum += positions.sum(&eq, z + a * l.m, l.m) * b[a];
        }
        total += gp(Pat::Virt) * eta * rest * sum;
    }
    (total, targets)
}

/// The fused sumcheck's `κ̃(r₂) = γ·eq(r_virt, r₂) + ζ_bin·eq_Ibin(r_virt,
/// r₂)`, as [`kappa_at`] gives it: the binary segments' chunks summed in
/// closed form. Over chunks `c` of a range, `eq(r_virt[6..], c)·eq(r₂[6..], c)`
/// is `Π_j f_j(c_j)`, `f_j(0) = (1 − x_j)(1 − y_j)`, `f_j(1) = x_j·y_j`, whose
/// sum below `n` takes one term a set bit of `n`.
///
/// [`kappa_at`]: crate::verify::kappa_at
pub fn kappa(lay: &Layout, r_virt: &[Fp2], r2: &[Fp2], gamma: Fp2, zeta: Fp2) -> Fp2 {
    let low = eq_eval(&r_virt[..6], &r2[..6]);
    let f: Vec<[Fp2; 2]> = r_virt[6..]
        .iter()
        .zip(&r2[6..])
        .map(|(&x, &y)| [(Fp2::ONE - x) * (Fp2::ONE - y), x * y])
        .collect();
    // free[j] = Π_{i < j} (f_i(0) + f_i(1)): the chunks below bit j, all of them.
    let mut free = Vec::with_capacity(f.len() + 1);
    free.push(Fp2::ONE);
    for fj in &f {
        let last = *free.last().expect("one entry");
        free.push(last * (fj[0] + fj[1]));
    }
    // Σ_{c < n} Π_j f_j(c_j): per set bit j of n, the chunks that agree with n
    // above j and have bit j clear.
    let below = |n: usize| -> Fp2 {
        if n >> f.len() != 0 {
            return free[f.len()];
        }
        let (mut sum, mut above) = (Fp2::ZERO, Fp2::ONE);
        for j in (0..f.len()).rev() {
            if (n >> j) & 1 == 1 {
                sum += above * f[j][0] * free[j];
                above *= f[j][1];
            } else {
                above *= f[j][0];
            }
        }
        sum
    };
    let mut bin = Fp2::ZERO;
    for s in lay.binary() {
        bin += below((s.start + s.len) / CHUNK) - below(s.start / CHUNK);
    }
    gamma * eq_eval(r_virt, r2) + zeta * bin * low
}
