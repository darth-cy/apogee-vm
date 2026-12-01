//! A fold's local rows contracted against `eq(r₂, ·)` from their factors
//! (R9, `docs/spec/pcs.md` §4.2): `m_local(r₂)`, everything the rows weigh
//! that reads no setup coefficient, run family by run family, and every row's
//! target — without visiting a chunk of the successor.
//!
//! A local row weighs its **runs** (§4, Alignment) by one scalar times one
//! fixed vector, its [`Run`] family's. A run of `2^j` entries at a multiple of
//! `2^j` has `eq(r₂, start + w) = eq(r₂_{<j}, w)·eq(r₂_{≥j}, start/2^j)`, so a
//! family's sum is its vector's sum against `eq(r₂_{<j}, ·)` times its
//! scalars' sum against `eq(r₂_{≥j}, ·)` at its runs' indices. Every axis of a
//! vector is a power of two — a chunk's 64 coefficients under their pattern, a
//! value's `δ̂` digit places, a ring element's native chunks, a block's `m`
//! elements and `δ_com` source digits, a carrier's halves — so its sum is a
//! product of one factor a bit, `(1 − r)·v₀ + r·v₁`, or, for digit places
//! zero on their padding, a sum over `[0, δ)` in `popcount(δ)` aligned windows
//! (App. A, Remark A.5). The scalars are the axes outside every run — a
//! block's challenge, a row's `τ₁`-weight, a plane's `b⋆^u`, a claim's weight
//! and block — and their sum visits each run once, a group's offset in the
//! witness entering as a value ([`High`]). The outer and opening rows' images,
//! recomposed from their chains' first binary digits, are aligned only at a
//! chunk, a chain's rows being inside its bit axis: their runs are chunks,
//! `64·rank` a chain.
//!
//! The setup terms — `A` on a response, `B` on the images, `D` on the
//! partials, `F₁` and `F₂` on the chains — are `σ_S`'s (§4.1), not here. The
//! references are [`contract`], the same local terms run by run, and the
//! walk's local terms ([`terms`]' `Kind::Local`, and the norm binding): the
//! same terms, summed in another order in a field.
//!
//! [`contract`]: crate::contract::contract
//! [`terms`]: crate::relation::terms

use alloc::vec;
use alloc::vec::Vec;

use field::{Fp, Fp2, A64_C5};
use poly::{eq_eval, eq_table};

use crate::params::{D_C, D_F1, D_F2, Q_BITS};
use crate::relation::{base_powers, pow, Opening, Public, Seg, BETA, CHUNK};
use crate::ring::{eval, powers, trace_weights};

/// A chunk's bits: its 64 entries, under its pattern, are a run's lowest axis.
const CH: usize = 6;

/// The run families, [`Run::ALL`]'s length.
pub const RUNS: usize = 11;

/// A run family of a fold's local rows (`docs/spec/pcs.md` §4): its runs
/// share one fixed vector, each under its own scalar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run {
    /// A group's fold row on its blocks' partials in `e`: a block a run,
    /// under its challenge at `α`.
    Partials,
    /// A group's fold row on its response in `z`: a digit plane a run, under
    /// `b⋆^u`, its vector the group's own point.
    Response,
    /// A group's fold-row quotient in `q_fold`.
    FoldQuotient,
    /// A group's inner rows on its blocks' inner images in `t`: a block and a
    /// row a run, under the block's challenge and the row's weight.
    Images,
    /// A group's inner-row quotients in `q_inner`.
    InnerQuotients,
    /// The outer and opening rows' quotients in `q_outer` and `q_open`.
    ImageQuotients,
    /// The outer and opening rows' images, recomposed from their chains'
    /// first binary digits in `c1`: a chunk a run.
    Recomposed,
    /// The first-map rows' gadget side: a chain's second binary digits in
    /// `c2`.
    Gadgets,
    /// The compression rows' quotients in `q1` and `q2`.
    ChainQuotients,
    /// The scalar row on the partials: a block a run, under its claim.
    Scalar,
    /// The Euclidean route's norm binding on the response: a digit plane a
    /// run.
    Norm,
}

impl Run {
    /// Every family, in index order.
    pub const ALL: [Run; RUNS] = [
        Run::Partials,
        Run::Response,
        Run::FoldQuotient,
        Run::Images,
        Run::InnerQuotients,
        Run::ImageQuotients,
        Run::Recomposed,
        Run::Gadgets,
        Run::ChainQuotients,
        Run::Scalar,
        Run::Norm,
    ];
}

/// `m_local(r₂)` run family by run family, and every row's target `Y_r(α)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    /// Each family's part, at its index in [`Run::ALL`].
    pub runs: [Fp2; RUNS],
    /// Every row's public target, zero where none.
    pub targets: Vec<Fp2>,
}

impl Local {
    /// `m_local(r₂)`: every family's part.
    pub fn value(&self) -> Fp2 {
        self.runs.iter().fold(Fp2::ZERO, |acc, &x| acc + x)
    }

    /// The family `run`'s part.
    pub fn get(&self, run: Run) -> Fp2 {
        self.runs[run as usize]
    }
}

/// `(p + 1)/2`, the inverse of 2.
const HALF: Fp = Fp::from_u64(A64_C5 / 2 + 1);

/// `log₂ n` of a power of two.
fn log2(n: usize) -> usize {
    debug_assert!(n.is_power_of_two(), "{n} is not a power of two");
    n.trailing_zeros() as usize
}

/// The index of the run of `len` entries that starts segment or run `s`,
/// which starts at a multiple of its length.
fn index(s: Seg, len: usize) -> usize {
    debug_assert!(s.start.is_multiple_of(len), "a run at a multiple of {len}");
    s.start / len
}

/// One bit's factor, `(1 − r)·v₀ + r·v₁`.
fn bit(r: Fp2, v0: Fp2, v1: Fp2) -> Fp2 {
    v0 + r * (v1 - v0)
}

/// `Σ_{w < 2^n} x^w·eq(r, w)`, `n = r.len()`: `Π_t (1 − r_t + r_t·x^(2^t))`,
/// a geometric axis's per-bit product.
pub fn geometric(r: &[Fp2], x: Fp2) -> Fp2 {
    let (mut acc, mut x) = (Fp2::ONE, x);
    for &rt in r {
        acc *= Fp2::ONE - rt + rt * x;
        x *= x;
    }
    acc
}

/// `Σ_{u < δ} b^u·eq(r, u)`: a value's `δ` digits in their `δ̂ = 2^n` places,
/// `n = r.len()`, zero on the padding `u ≥ δ` — one aligned window
/// `[a, a + 2^i)` a set bit `i` of `δ`, from the top, each
/// `b^a·eq(r_{≥i}, a/2^i)` times the product over its own `i` bits (App. A,
/// Remark A.5). `b` holds `b^u` for `u < δ`, and `b^1`.
pub fn digits(r: &[Fp2], b: &[Fp], delta: usize) -> Fp2 {
    let n = r.len();
    debug_assert!(delta <= 1 << n && b.len() >= delta.max(2));
    // whole[i] = Σ_{w < 2^i} b^w·eq(r_{<i}, w): every place of a window of 2^i.
    let mut whole = Vec::with_capacity(n + 1);
    let (mut acc, mut x) = (Fp2::ONE, Fp2::from(b[1]));
    whole.push(acc);
    for &rt in r {
        acc *= Fp2::ONE - rt + rt * x;
        x *= x;
        whole.push(acc);
    }
    let (mut total, mut a) = (Fp2::ZERO, 0usize);
    for i in (0..=n).rev() {
        if (delta >> i) & 1 == 1 {
            let at = (i..n).fold(Fp2::ONE, |e, t| {
                e * if (a >> t) & 1 == 1 {
                    r[t]
                } else {
                    Fp2::ONE - r[t]
                }
            });
            total += whole[i] * at * b[a];
            a += 1 << i;
        }
    }
    total
}

/// `Σ_x a_x·eq(r, x)` for `a_x = embed_eval(eq(ρ, x), q1, q3)`, the trace
/// fold row's response weights: `a_x = c₀ + c₁·(q1 − q3)` of
/// `eq(ρ, x) = c₀ + c₁·ι`, `ι² = 2`. The coordinates of `e = eq(ρ, x)` are
/// `(e + ē)/2` and `(e − ē)/(2ι)`, its conjugate `ē = eq(ρ̄, x)`, so the sum
/// is `(P + P̄)/2 + (q1 − q3)·(P − P̄)·ι/4`, `P = eq(ρ, r)` and
/// `P̄ = eq(ρ̄, r)`: two products of per-bit factors.
fn embedded(rho: &[Fp2], r: &[Fp2], q1: Fp2, q3: Fp2) -> Fp2 {
    debug_assert_eq!(rho.len(), r.len());
    let (mut p, mut pb) = (Fp2::ONE, Fp2::ONE);
    for (&x, &y) in rho.iter().zip(r) {
        let xb = Fp2 {
            c0: x.c0,
            c1: -x.c1,
        };
        p *= x * y + (Fp2::ONE - x) * (Fp2::ONE - y);
        pb *= xb * y + (Fp2::ONE - xb) * (Fp2::ONE - y);
    }
    let d = p - pb;
    // (P − P̄)·ι: (c₀ + c₁·ι)·ι = 2c₁ + c₀·ι.
    let di = Fp2 {
        c0: d.c1 + d.c1,
        c1: d.c0,
    };
    (p + pb) * HALF + (q1 - q3) * di * (HALF * HALF)
}

/// `eq(r, ·)` at a family's run indices, `r = r₂_{≥j}` for runs of `2^j`
/// entries: the table of an index's low bits, at most six, times the product
/// of one factor a bit over the rest, formed once a change of them. A group's
/// offset in the witness is a value here, never a table's.
pub struct High<'a> {
    r: &'a [Fp2],
    low: Vec<Fp2>,
    bits: usize,
}

impl<'a> High<'a> {
    pub fn new(r: &'a [Fp2]) -> High<'a> {
        let bits = r.len().min(CH);
        High {
            r,
            low: eq_table(&r[..bits]),
            bits,
        }
    }

    /// `eq(r_{≥bits}, h)`.
    fn top(&self, h: usize) -> Fp2 {
        let rest = &self.r[self.bits..];
        debug_assert!(
            h.checked_shr(rest.len() as u32).unwrap_or(0) == 0,
            "a run inside the class"
        );
        rest.iter().enumerate().fold(Fp2::ONE, |e, (t, &rt)| {
            e * if (h >> t) & 1 == 1 { rt } else { Fp2::ONE - rt }
        })
    }

    /// `Σ_{i < n} f(i)·eq(r, base + i)`: the scalars of `n` runs from run
    /// `base`, in order.
    pub fn sum(&self, base: usize, n: usize, mut f: impl FnMut(usize) -> Fp2) -> Fp2 {
        let mask = (1 << self.bits) - 1;
        let (mut total, mut i) = (Fp2::ZERO, 0);
        while i < n {
            let h = (base + i) >> self.bits;
            let end = n.min(((h + 1) << self.bits) - base);
            let mut part = Fp2::ZERO;
            for k in i..end {
                part += f(k) * self.low[(base + k) & mask];
            }
            total += part * self.top(h);
            i = end;
        }
        total
    }

    /// `eq(r, i)`.
    pub fn at(&self, i: usize) -> Fp2 {
        self.sum(i, 1, |_| Fp2::ONE)
    }
}

/// What [`terms`]`(p)`'s local terms into the walk's [`Contraction`] at `r₂`,
/// under the row weights `eq_rows`, give — with, on the Euclidean route,
/// [`norm_binding`] at `norm = (η_norm, r_virt)` as is — family by family,
/// each from its factors; and every row's target: [`contract`]'s value,
/// formed family by family where it is formed run by run
/// (`docs/spec/pcs.md` §4.2). Reads no setup coefficient.
///
/// [`terms`]: crate::relation::terms
/// [`Contraction`]: crate::verify::Contraction
/// [`norm_binding`]: crate::relation::norm_binding
/// [`contract`]: crate::contract::contract
pub fn local(p: &Public, eq_rows: &[Fp2], r2: &[Fp2], norm: Option<(Fp2, &[Fp2])>) -> Local {
    // Every field the fold's groups share is the first's.
    let l = p.parts[0].0;
    let lay = p.layout;
    debug_assert_eq!(p.parts.len(), lay.groups.len());
    debug_assert_eq!(p.challenges.len(), lay.blocks);
    debug_assert_eq!(r2.len(), lay.vars());
    let (delta, places) = (l.open_digits, l.places());
    // A value's digit places: bits `CH..CH + lp` of a run of native chunks.
    let lp = log2(places);
    let fold_digits = p.parts.iter().map(|(g, _)| g.fold_digits).max();
    let b = base_powers(l.log_b, delta.max(fold_digits.unwrap_or(0)).max(2));
    let alpha = powers(p.alpha, l.d_a.max(l.family.dim) + 1);
    let (s_op, s_a) = (l.d_op() / CHUNK, l.d_a / CHUNK);
    let a64 = pow(p.alpha, CHUNK);
    let wrap = |d: usize| pow(p.alpha, d) + Fp2::ONE;
    let mut runs = [Fp2::ZERO; RUNS];
    let mut targets = vec![Fp2::ZERO; lay.rows()];

    // The rows: per group its fold row and its n_A inner rows; then image row
    // `k` of the chains, outer slices' then opening slices', is row
    // `images + k`; then a first-map and a second-map row a chain with
    // compression; last the scalar row.
    let mut fold_row = Vec::with_capacity(p.parts.len());
    let mut images = 0;
    for (g, _) in p.parts {
        fold_row.push(images);
        images += 1 + g.n_a;
    }
    let chains = lay.chains();
    let outer: usize = (0..lay.slices.len()).map(|sl| lay.chain(sl).1).sum();
    let opening = lay.opens.len() * l.n_d;
    let first_map = images + outer + opening;
    let second_map = first_map + chains;
    let last = lay.rows() - 1;
    debug_assert_eq!(
        last,
        if l.compress {
            second_map + chains
        } else {
            first_map
        }
    );

    // The factors every native-chunk run shares: the chunk under `α^k`, and a
    // value's digits in their places.
    let g_alpha = geometric(&r2[..CH], p.alpha);
    let dig = digits(&r2[CH..CH + lp], &b, delta);
    // ι(c_λ)(α) = c_λ(α^stride) (paper (114)).
    let chal: Vec<Fp2> = {
        let ladder = powers(pow(p.alpha, l.stride()), l.family.dim);
        p.challenges.iter().map(|c| c.eval(&ladder)).collect()
    };

    // The fold rows' challenge sides and quotients: a block's partials, and a
    // group's quotient, `fold` entries each.
    let fold = l.d_op() * places;
    let j_e = log2(fold);
    let he = High::new(&r2[j_e..]);
    let e_at = index(lay.e, fold);
    let (block, wrap_fold, c) = match p.opening {
        Opening::Pack(_) => {
            // In the carrier: y·δ̂ + u ↦ β_t·α^(64h)·b^u, y = t·halves + h,
            // under α^k; the challenge c_λ(α).
            let halves = l.family.dim / CHUNK;
            let at = CH + lp + log2(halves);
            debug_assert_eq!((2 * halves, at + 1), (s_op, j_e));
            let v =
                g_alpha * dig * geometric(&r2[CH + lp..at], a64) * bit(r2[at], BETA[0], BETA[1]);
            let pows = powers(p.alpha, l.family.dim);
            let c: Vec<Fp2> = p.challenges.iter().map(|c| c.eval(&pows)).collect();
            (v, wrap(l.family.dim), c)
        }
        // At `d_A = 64` a partial is one native chunk: u ↦ b^u under α^k.
        Opening::Trace { .. } => {
            debug_assert_eq!(j_e, CH + lp);
            (g_alpha * dig, wrap(l.d_a), chal.clone())
        }
    };
    let (mut e, mut q) = (Fp2::ZERO, Fp2::ZERO);
    for (g, ga) in lay.groups.iter().enumerate() {
        let w = eq_rows[fold_row[g]];
        e += w * he.sum(e_at + ga.first, ga.blocks, |i| c[ga.first + i]);
        q += w * he.at(index(ga.q_fold, fold));
    }
    runs[Run::Partials as usize] = block * e;
    runs[Run::FoldQuotient as usize] = -(block * wrap_fold * q);

    // The fold rows' response sides: each group's digit planes, under its own
    // point.
    for (g, ((gl, _), ga)) in p.parts.iter().zip(&lay.groups).enumerate() {
        let plane = gl.m * gl.src_digits * gl.d_a;
        let j = log2(plane);
        let v = match p.opening {
            Opening::Pack(groups) => {
                // ((x·δ_com + l)·s + i)·64 + k ↦
                // eq(r_pos, x)·b_src^l·α^((64/stride)·i)·eq(r_pack, k mod stride)·α^(k/stride).
                let pg = &groups[g];
                let ls = log2(l.stride());
                debug_assert!(ls <= CH);
                let pack = eq_eval(&pg.r_pack, &r2[..ls]) * geometric(&r2[ls..CH], p.alpha);
                let ring_at = CH + log2(s_a);
                let src_at = ring_at + log2(gl.src_digits);
                let ring = geometric(&r2[CH..ring_at], pow(p.alpha, CHUNK / l.stride()));
                let src = geometric(
                    &r2[ring_at..src_at],
                    Fp2::from(Fp::from_u64(1 << gl.src_log)),
                );
                pack * ring * src * eq_eval(&pg.r_pos, &r2[src_at..j])
            }
            // x·64 + k ↦ a_x(α)·α^k.
            Opening::Trace { rho_pos, .. } => {
                let (q1, q3) = (alpha[l.d_a / 4], alpha[3 * l.d_a / 4]);
                g_alpha * embedded(rho_pos, &r2[CH..j], q1, q3)
            }
        };
        let planes =
            High::new(&r2[j..]).sum(index(ga.z, plane), gl.fold_digits, |u| Fp2::from(b[u]));
        runs[Run::Response as usize] -= eq_rows[fold_row[g]] * v * planes;
    }

    // The inner rows' challenge sides and quotients: a block's inner image
    // under one row, and a row's quotient, `d_A·δ̂` entries each:
    // (y·δ̂ + u)·64 + k ↦ α^(64y)·b^u·α^k.
    let image = l.d_a * places;
    let j_t = log2(image);
    let inner = g_alpha * dig * geometric(&r2[CH + lp..j_t], a64);
    let ht = High::new(&r2[j_t..]);
    let (mut t, mut q) = (Fp2::ZERO, Fp2::ZERO);
    for (g, ((gl, _), ga)) in p.parts.iter().zip(&lay.groups).enumerate() {
        let (row, n_a) = (fold_row[g] + 1, gl.n_a);
        t += ht.sum(index(ga.t, image), ga.blocks * n_a, |i| {
            eq_rows[row + i % n_a] * chal[ga.first + i / n_a]
        });
        q += ht.sum(index(ga.q_inner, image), n_a, |a| eq_rows[row + a]);
    }
    runs[Run::Images as usize] = inner * t;
    runs[Run::InnerQuotients as usize] = -(inner * wrap(l.d_a) * q);

    // The outer and opening rows' quotients, a row's `64·δ̂` entries:
    // u·64 + k ↦ b^u·α^k.
    let row_len = D_C * places;
    let hq = High::new(&r2[log2(row_len)..]);
    let q = hq.sum(index(lay.q_outer, row_len), outer, |k| eq_rows[images + k])
        + hq.sum(index(lay.q_open, row_len), opening, |k| {
            eq_rows[images + outer + k]
        });
    runs[Run::ImageQuotients as usize] = -(g_alpha * dig * wrap(D_C) * q);

    if l.compress {
        // The images: digit `i` of image row `r`'s coefficients is chunk
        // `r + rank·i` of its chain's, under −2^i (paper L.1), the chains'
        // rows in order, each chunk a run.
        let hc = High::new(&r2[CH..]);
        let two: Vec<Fp2> = (0..Q_BITS)
            .map(|i| Fp2::from(Fp::from_u64(1 << i)))
            .collect();
        let mut s = Fp2::ZERO;
        for ch in 0..chains {
            let (first, rank) = lay.chain(ch);
            let before = first / (D_C * Q_BITS);
            s += hc.sum((lay.c1.start + first) / CHUNK, rank * Q_BITS, |x| {
                eq_rows[images + before + x % rank] * two[x / rank]
            });
        }
        runs[Run::Recomposed as usize] = -(g_alpha * s);

        // The first-map rows' gadget sides, a chain's `D_F1·64` second binary
        // digits: i·32 + k ↦ −2^i·α^k, an `R_32` element a digit plane.
        let gadget = D_F1 * Q_BITS;
        let (lf, j_c) = (log2(D_F1), log2(gadget));
        let v = geometric(&r2[..lf], p.alpha) * geometric(&r2[lf..j_c], Fp2::from(Fp::from_u64(2)));
        let s =
            High::new(&r2[j_c..]).sum(index(lay.c2, gadget), chains, |ch| eq_rows[first_map + ch]);
        runs[Run::Gadgets as usize] = -(v * s);

        // A chain's first-map and second-map quotients, `d·δ̂` entries:
        // u·d + k ↦ b^u·α^k, `d` 32 or 16.
        let quotients = |d: usize, s: Seg, rows: usize| -> Fp2 {
            let ld = log2(d);
            let v = geometric(&r2[..ld], p.alpha) * digits(&r2[ld..ld + lp], &b, delta);
            let at = High::new(&r2[ld + lp..])
                .sum(index(s, d * places), chains, |ch| eq_rows[rows + ch]);
            v * wrap(d) * at
        };
        runs[Run::ChainQuotients as usize] =
            -(quotients(D_F1, lay.q1, first_map) + quotients(D_F2, lay.q2, second_map));
    }

    // Every chain's payload: with compression its second map's image, the
    // target of its second-map row; without, the raw image, a row of 64 the
    // target of each image row.
    for ch in 0..chains {
        if l.compress {
            targets[second_map + ch] = eval(&p.payloads[ch], &alpha);
        } else {
            let (first, rank) = lay.chain(ch);
            let before = first / (D_C * Q_BITS);
            for r in 0..rank {
                let raw = &p.payloads[ch][r * D_C..(r + 1) * D_C];
                targets[images + before + r] = eval(raw, &alpha);
            }
        }
    }

    // The scalar row (paper (100), (101)): every claim's partials at its
    // group's point, under its weight, a block a run.
    match p.opening {
        Opening::Pack(groups) => {
            // ((2t + h)·δ̂ + u)·64 + k ↦ β_t·eq(r_tail[6], h)·b^u·eq(r_tail[..6], k).
            debug_assert_eq!(s_op, 4);
            let at = CH + lp;
            let mut s = Fp2::ZERO;
            for pg in groups {
                let top = pg.r_tail[CH];
                let v = eq_eval(&pg.r_tail[..CH], &r2[..CH])
                    * dig
                    * bit(r2[at], Fp2::ONE - top, top)
                    * bit(r2[at + 1], BETA[0], BETA[1]);
                let mut sum = Fp2::ZERO;
                for cl in &pg.claims {
                    let eq_blk = eq_table(&cl.r_blk);
                    sum += cl.weight * he.sum(e_at + cl.first, cl.blocks, |lb| eq_blk[lb]);
                    targets[last] += cl.weight * cl.value;
                }
                s += v * sum;
            }
            runs[Run::Scalar as usize] = eq_rows[last] * s;
        }
        Opening::Trace {
            rho_pack,
            rho_blk,
            theta,
            value,
            ..
        } => {
            // u·64 + k ↦ b^u·T(X^k), the trace functional a fixed chunk.
            let low = eq_table(&r2[..CH]);
            let trace = trace_weights(&eq_table(rho_pack))
                .iter()
                .zip(&low)
                .fold(Fp2::ZERO, |acc, (&w, &x)| acc + w * x);
            let eq_blk = eq_table(rho_blk);
            let s = he.sum(e_at, lay.blocks, |lam| eq_blk[lam]);
            runs[Run::Scalar as usize] = eq_rows[last] * *theta * trace * dig * s;
            targets[last] = *value;
        }
    }

    // The Euclidean route's norm binding (paper (91)), as is: plane `a` of a
    // trace level's one response, x·64 + k ↦ eq(r_virt, x·64 + k) on its low
    // bits, the rest of r_virt at zero.
    if let Some((eta, r_virt)) = norm {
        debug_assert_eq!((l.d_a, lay.groups.len()), (CHUNK, 1));
        let plane = l.m * CHUNK;
        let j = log2(plane);
        let rest = r_virt[j..]
            .iter()
            .fold(Fp2::ONE, |acc, &r| acc * (Fp2::ONE - r));
        let planes = High::new(&r2[j..]).sum(index(lay.groups[0].z, plane), l.fold_digits, |a| {
            Fp2::from(b[a])
        });
        runs[Run::Norm as usize] = eta * rest * eq_eval(&r_virt[..j], &r2[..j]) * planes;
    }
    Local { runs, targets }
}
