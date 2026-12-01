//! A fold's relation's local part contracted against `eq(r₂, ·)` run by run
//! (`docs/spec/pcs.md` §4): `m_local(r₂)`, the value [`terms`]' local terms
//! handed to the walk's [`Contraction`] give, without visiting the
//! successor's chunks and without reading the setup, whose part `σ_S` the
//! prover sends and proves ([`crate::setup`], §4.1).
//!
//! Every loop of [`terms`] that reads consecutive chunks lays one fixed
//! vector of weights — a block's partial or inner-image digits against their
//! base and `α` powers, a response digit's ring element, a row's quotient —
//! on a **run** of chunks, under one scalar. A chunk's `eq(r₂[6..], c)` is the
//! table of its index's low six bits times the table of the rest, so a run's
//! sum is its weights' **bucket sums**, each bucket of 64 chunks' weights
//! against the low table, against the high table at the buckets the run
//! covers. A run's bucket sums depend on where it starts only through the
//! start's low six bits, and the aligned layout (R10) starts a vector's runs
//! at one offset or a few — a block's inner image is `32·δ̂` chunks at the
//! root, a response digit's ring element 32, every run at a multiple of its
//! length — so they are formed once an offset, and a run costs one product a
//! bucket. A vector over a value's digits is laid in its `δ̂` places, zero on
//! the padding. The value is the walk's exactly: the same terms, summed in
//! another order in a field. It is the reference of [`crate::local`], which
//! forms it from the run families' factors (R9, §4.2) and which the verifier
//! runs.
//!
//! [`terms`]: crate::relation::terms
//! [`Contraction`]: crate::verify::Contraction

use alloc::vec;
use alloc::vec::Vec;

use field::{Fp, Fp2};
use poly::{eq_eval, eq_table};

use crate::params::{D_C, D_F1, D_F2, Q_BITS};
use crate::relation::{base_powers, pow, Layout, Opening, Pat, Patterns, Public, Seg, BETA, CHUNK};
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

/// What [`terms`]`(p)`'s local terms into the walk's [`Contraction`] at `r₂`,
/// under the row weights `eq_rows`, give — with, on the Euclidean route,
/// [`norm_binding`] at `norm = (η_norm, r_virt)` into the same, as is: the
/// contraction `m_local(r₂)`, and every row's target. Formed run by run (the
/// module's docs); the same value. Reads no setup: the setup terms are
/// `σ_S`'s ([`crate::setup`]).
///
/// [`terms`]: crate::relation::terms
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

        // Its n_A inner rows (paper (104), (114)): the challenge side and the
        // quotient; `A` on the response is the setup's part.
        let len = s_a * places;
        for a in 0..gl.n_a {
            let mut t = Fp2::ZERO;
            for (lam, &c) in chal[blocks.clone()].iter().enumerate() {
                t += c * inner.sum(&eq, at(ga.t) + (lam * gl.n_a + a) * len, len);
            }
            let q = wrap(gl.d_a) * inner.sum(&eq, at(ga.q_inner) + a * len, len);
            total += eq_rows[row] * gp(Pat::Alpha) * (t - q);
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

    // Outer rows (paper (105)): each slice's image and quotient; `B` on its
    // inner images is the setup's part.
    for ((gl, _), ga) in p.parts.iter().zip(&lay.groups) {
        for sl in ga.slices.clone() {
            for r in 0..gl.n_b {
                let img = image(sl, r, row, &mut targets);
                let q_at = at(lay.q_outer) + (lay.outer_row(sl) + r) * places;
                let q = wrap(D_C) * digits.sum(&eq, q_at, delta);
                total += eq_rows[row] * gp(Pat::Alpha) * (img - q);
                row += 1;
            }
        }
    }

    // Opening rows (paper (106)): each opening slice's image and quotient;
    // `D` on its partials is the setup's part.
    for o in 0..lay.opens.len() {
        for r in 0..l.n_d {
            let img = image(lay.slices.len() + o, r, row, &mut targets);
            let q_at = at(lay.q_open) + (o * l.n_d + r) * places;
            let q = wrap(D_C) * digits.sum(&eq, q_at, delta);
            total += eq_rows[row] * gp(Pat::Alpha) * (img - q);
            row += 1;
        }
    }

    // Compression (paper (47)), per chain: F1·û₁ = G(û₂), then F2·û₂ =
    // payload. A chunk of `c2` holds two digit planes' recompositions; the
    // maps on the chains' digits are the setup's part.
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
        for ch in 0..chains {
            let mut s = recompose.sum(&eq, at(lay.c2) + ch * c2_len, c2_len);
            for u in 0..delta {
                let k = ch * places + u;
                let c = (lay.q1.start + k * D_F1) / CHUNK;
                s -= half[k % 2] * wrap(D_F1) * b[u] * eq.at(c);
            }
            total += eq_rows[row] * s;
            row += 1;
        }
        let quarter: [Fp2; 4] = core::array::from_fn(|i| gp(Pat::Quarter(i)));
        for ch in 0..chains {
            let mut s = Fp2::ZERO;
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
