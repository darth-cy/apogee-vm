//! `σ_S` read from the setup (`pcs_verify::setup::sigma_direct`, Akita-G;
//! `docs/spec/pcs.md` §9): `Σ_p S[p]·ω(p)` use by use, `ω` the weight
//! `setup::weights` factors at `ρ`, here with the setup's coefficients in
//! place of `eq(ρ, ·)` — the constants of `LIN`s, under `Ops` alone.

use field::Fp;
use pcs_verify::params::{D_C, D_F1, D_F2, Q_BITS};
use pcs_verify::relation::{open_width, slice_width};

use super::super::arith::{eq_table, geometric, konst, log2, product, High, CH};
use super::{index, Weigh};
use crate::builder::Builder;
use crate::ops::{Ops, X};

/// `Σ_j w_j·S_{first+j}(α)`, `S_e(α) = Σ_{ℓ<d} S[e·d + ℓ]·α^ℓ`: each
/// `S_e(α)` a `LIN` of `α`'s powers, or each coefficient's `LIN` of the
/// weights, whichever leaves fewer products.
fn sdot(o: &mut Ops, setup: &[Fp], pows: &[X], d: usize, first: usize, w: &[X]) -> X {
    let mut acc = o.zero();
    if w.len() <= d {
        for (j, &wj) in w.iter().enumerate() {
            let at = (first + j) * d;
            let s = o.dot(&setup[at..at + d], &pows[..d]);
            acc = o.muladd(wj, s, acc);
        }
        return acc;
    }
    for (l, &a) in pows[..d].iter().enumerate() {
        let k: Vec<Fp> = (0..w.len()).map(|j| setup[(first + j) * d + l]).collect();
        let t = o.dot(&k, w);
        acc = o.muladd(a, t, acc);
    }
    acc
}

/// A `B` or `D` view's profile, `rows × width` elements of `R_64`: per row
/// `r` and key `k`, its `u.len()` elements from `r·width + k·u.len()`
/// against `u`, a key's runs' witness weights.
fn profile(
    o: &mut Ops,
    setup: &[Fp],
    pows: &[X],
    (rows, width): (usize, usize),
    u: &[X],
) -> Vec<Vec<X>> {
    (0..rows)
        .map(|r| {
            (0..width / u.len())
                .map(|k| sdot(o, setup, pows, 1 << CH, r * width + k * u.len(), u))
                .collect()
        })
        .collect()
}

/// A view's profile by its `(rows, width)`.
type Views = Vec<((usize, usize), Vec<Vec<X>>)>;

/// `Σ_r w_r·x_r[k]`.
fn rows_at(b: &mut Ops, ws: &[X], x: &[Vec<X>], k: usize) -> X {
    let mut acc = b.zero();
    for (&w, xr) in ws.iter().zip(x) {
        acc = b.muladd(w, xr[k], acc);
    }
    acc
}

impl Weigh<'_, X> {
    /// `σ_S`, `setup::weights`' uses in its order: each group's `A`, each
    /// outer slice's `B`, each opening slice's `D`, then with compression
    /// each chain's `F₁` and `F₂`. A view's element `e`, `d` coefficients,
    /// weighs `S_e(α)` by its row's `τ₁`-weight and its column's witness
    /// weight at `r₂`; a run of `δ` digits is aligned in the witness, the
    /// setup read in place.
    pub fn sigma_direct(&mut self, o: &mut Ops, setup: &[Fp]) -> X {
        let plan = self.plan;
        let (parts, lay, rows) = (plan.parts(), &plan.layout, plan.rows.clone());
        let (lp, places, delta, l, alpha) =
            (self.lp, self.places, self.delta, self.l.clone(), self.alpha);
        let r2 = self.r2.clone();
        let mut pows = vec![o.one()];
        for j in 1..l.d_a.max(1 << CH) {
            let x = o.mul(pows[j - 1], alpha);
            // Each power reduced once, here, below `2^64`: one left wide
            // widens every `S_e(α)` it enters, each then reduced more often,
            // and over more bits, at the products that weigh it.
            let x = o.reduce(x);
            pows.push(x);
        }
        let mut sigma = o.zero();

        // A: `−G_α(r₂)·planes·Σ_a w_a·Σ_x eq(r₂, x)·S_{a·m_A + x}(α)`.
        let la = log2(l.d_a);
        let ring = geometric(o, &r2[..la], alpha);
        for (g, (gl, _)) in parts.iter().enumerate() {
            let ga = &lay.groups[g];
            let plane = gl.m * gl.src_digits * gl.d_a;
            let lq = log2(plane);
            let e = eq_table(o, &r2[la..lq]);
            let mut acc = o.zero();
            for a in 0..gl.n_a {
                let w = self.row(o, rows.fold[g] + 1 + a);
                let s = sdot(o, setup, &pows, l.d_a, a * (plane / l.d_a), &e);
                acc = o.muladd(w, s, acc);
            }
            let bp = self.bp.clone();
            let planes =
                High::new(o, &r2[lq..]).sum(o, index(ga.z, plane), gl.fold_digits, |b, u| {
                    konst(b, bp[u])
                });
            let v = product(o, &[ring, planes, acc]);
            sigma = o.sub(sigma, v);
        }

        // B and D: a key's `s` runs of `δ` digits weigh element
        // `(k·s + y)·δ + u` of a row by `eq(r₂, y)·eq(r₂, u)` above a chunk's
        // `G_α(r₂)`, a slice's keys by their offset.
        let chunk = geometric(o, &r2[..CH], alpha);
        let wu = eq_table(o, &r2[CH..CH + lp]);
        let runs = |o: &mut Ops, top: usize| -> Vec<X> {
            let ys = eq_table(o, &r2[CH + lp..top]);
            let mut u = Vec::with_capacity(ys.len() * delta);
            for y in ys {
                // Each weight reduced once, here, below `2^64`: a profile's
                // `sdot`s take every one, row by row and key by key, and a
                // wide weight widens each product or `LIN` it enters, each
                // then reduced on its own.
                u.extend(wu[..delta].iter().map(|&w| {
                    let x = o.mul(y, w);
                    o.reduce(x)
                }));
            }
            u
        };
        let image = l.d_a * places;
        let j_t = log2(image);
        let ut = runs(o, j_t);
        let mut ht = High::new(o, &r2[j_t..]);
        let mut views: Views = Vec::new();
        for (g, (gl, _)) in parts.iter().enumerate() {
            let ga = &lay.groups[g];
            let key = (gl.n_b, slice_width(gl));
            let v = match views.iter().position(|(k, _)| *k == key) {
                Some(v) => v,
                None => {
                    let x = profile(o, setup, &pows, key, &ut);
                    views.push((key, x));
                    views.len() - 1
                }
            };
            let at = index(ga.t, image);
            for sl in ga.slices.clone() {
                let (first, blocks) = lay.slices[sl];
                let rws = self.row_run(o, rows.images + lay.chain(sl).0 / (D_C * Q_BITS), gl.n_b);
                let x = &views[v].1;
                let from = at + (first - ga.first) * gl.n_a;
                let s = ht.sum(o, from, blocks * gl.n_a, |b, k| rows_at(b, &rws, x, k));
                sigma = o.muladd(chunk, s, sigma);
            }
        }
        let fold = l.d_op() * places;
        let j_e = log2(fold);
        let ue = runs(o, j_e);
        let y = profile(o, setup, &pows, (l.n_d, open_width(&l)), &ue);
        let mut he = High::new(o, &r2[j_e..]);
        let e_at = index(lay.e, fold);
        for (oi, &(first, blocks)) in lay.opens.iter().enumerate() {
            let rws = self.row_run(o, rows.images + rows.outer + oi * l.n_d, l.n_d);
            let s = he.sum(o, e_at + first, blocks, |b, k| rows_at(b, &rws, &y, k));
            sigma = o.muladd(chunk, s, sigma);
        }
        if !l.compress {
            return sigma;
        }

        // F₁: a row's 128 elements of 32 coefficients from an offset of `c1`
        // aligned at a chunk, the carry's two buckets the same every chain.
        let (l1, lr) = (log2(D_F1), log2(D_C * Q_BITS));
        let g1 = geometric(o, &r2[..l1], alpha);
        let c = lay.c1.start >> l1;
        let (c_hi, c_lo) = (c >> (lr - l1), c & ((1 << (lr - l1)) - 1));
        let e1 = eq_table(o, &r2[l1..lr]);
        let (n, zero) = (e1.len(), o.zero());
        let w0: Vec<X> = (0..n)
            .map(|v| e1.get(c_lo + v).copied().unwrap_or(zero))
            .collect();
        let w1: Vec<X> = (0..n)
            .map(|v| (c_lo + v).checked_sub(n).map_or(zero, |x| e1[x]))
            .collect();
        let rank = (0..rows.chains)
            .map(|ch| lay.chain(ch).1)
            .max()
            .unwrap_or(0);
        let buckets: Vec<[X; 2]> = (0..rank)
            .map(|k| [&w0, &w1].map(|w| sdot(o, setup, &pows, D_F1, k * n, w)))
            .collect();
        let mut hr = High::new(o, &r2[lr..]);
        for ch in 0..rows.chains {
            let (first, rank) = lay.chain(ch);
            let at = c_hi + first / (D_C * Q_BITS);
            let mut s = o.zero();
            for (k, [a0, a1]) in buckets.iter().take(rank).enumerate() {
                let h0 = hr.at(o, at + k);
                s = o.muladd(*a0, h0, s);
                if c_lo > 0 {
                    let h1 = hr.at(o, at + k + 1);
                    s = o.muladd(*a1, h1, s);
                }
            }
            let wr = self.row(o, rows.first_map + ch);
            let v = product(o, &[wr, g1, s]);
            sigma = o.add(sigma, v);
        }

        // F₂: a chain's 128 elements of 16 coefficients, every axis aligned,
        // the view's first row.
        let (l2, lc) = (log2(D_F2), log2(D_F1 * Q_BITS));
        let g2 = geometric(o, &r2[..l2], alpha);
        let e2 = eq_table(o, &r2[l2..lc]);
        let f2 = sdot(o, setup, &pows, D_F2, 0, &e2);
        let base = o.mul(g2, f2);
        let mut hc = High::new(o, &r2[lc..]);
        let c2 = index(lay.c2, D_F1 * Q_BITS);
        for ch in 0..rows.chains {
            let wr = self.row(o, rows.second_map + ch);
            let h = hc.at(o, c2 + ch);
            let v = product(o, &[wr, base, h]);
            sigma = o.add(sigma, v);
        }
        sigma
    }
}
