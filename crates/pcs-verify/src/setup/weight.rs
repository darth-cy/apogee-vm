//! `ω̃(ρ)` from its factors (R9, `docs/spec/pcs.md` §4.2): the setup's weight
//! in a fold's rows (§4.1) at the setup sumcheck's point `ρ`, use by use —
//! each group's `A`, each outer slice's `B`, each opening slice's `D` and,
//! with compression, each chain's `F₁` and `F₂` ([`Use`]) — without visiting
//! a coefficient of the setup, an entry of a view or a chunk of the successor.
//!
//! A use weighs coefficient `(i·width + j)·d + ℓ` of its view
//! `M ∈ R_d^{rows×width}` by `α^ℓ` times row `i`'s `τ₁`-weight times column
//! `j`'s witness weight at `r₂`. Both addresses are affine in the logical
//! coordinates, so `ω̃(ρ)` is the paper's paired contraction (App. A.4, B.4),
//! `Σ_x u(x)·eq(ρ, A_S(x))·eq(r₂, A_W(x))`:
//!
//! - a view's `d` coefficients and a pattern's chunk are aligned on both
//!   sides, each a geometric axis's per-bit product;
//! - `A` keeps its group's response geometry and `F₂` its chain's: every axis
//!   is aligned, one factor a bit, and a group's or a chain's offset in the
//!   witness enters as a value;
//! - `B` and `D` keep their commitments' (§3): column `p·δ + u` is the place
//!   `p·δ̂ + u` (R10). A run of `δ` digits is aligned in the witness and not in
//!   the setup, where it crosses at most one multiple of `δ̂`, so its sum is
//!   two carry buckets of its offset's low bits (Prop. A.4). A column's setup
//!   address depends on its place in its slice alone, so a view's runs are
//!   summed once, an image or a block of its slice at a time, and each slice
//!   adds only its witness side, its offset a value;
//! - `F₁` reads a chain's first binary digits from an offset of `c1` aligned
//!   only at a chunk: the carry across an image row's 128 elements is a
//!   two-state recurrence (App. A.5), the same for every chain, and the rows
//!   are a factor each.
//!
//! The reference is [`weight_dense`]'s table extended at `ρ`: the same terms,
//! summed in another order in a field.
//!
//! [`weight_dense`]: super::weight_dense

use alloc::vec::Vec;

use field::Fp2;
use poly::{eq_eval, eq_table};

use crate::local::{geometric, High};
use crate::params::{D_C, D_F1, D_F2, Q_BITS};
use crate::relation::{base_powers, open_width, slice_width, Public, Seg};

/// A chunk's bits, and a `B` or `D` view's ring's.
const CH: usize = 6;

/// A use of a setup view by a fold's rows (`docs/spec/pcs.md` §4.1): one view
/// on one window of the successor, under its own rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// Group `g`'s `A`: its inner rows on its response.
    A(usize),
    /// Outer slice `sl`'s `B`: its outer rows on its blocks' inner images.
    B(usize),
    /// Opening slice `o`'s `D`: its opening rows on its blocks' partials.
    D(usize),
    /// Chain `ch`'s first map: its first-map row on its first binary digits.
    F1(usize),
    /// Chain `ch`'s second map: its second-map row on its second binary
    /// digits.
    F2(usize),
}

/// `log₂ n` of a power of two.
fn log2(n: usize) -> usize {
    debug_assert!(n.is_power_of_two(), "{n} is not a power of two");
    n.trailing_zeros() as usize
}

/// The index of the run of `len` entries that starts `s`, which starts at a
/// multiple of its length.
fn index(s: Seg, len: usize) -> usize {
    debug_assert!(s.start.is_multiple_of(len), "a run at a multiple of {len}");
    s.start / len
}

/// One bit's factor of `eq`: `r` at a one, `1 − r` at a zero.
fn bit(r: Fp2, one: usize) -> Fp2 {
    if one == 1 {
        r
    } else {
        Fp2::ONE - r
    }
}

/// `eq(r, i)`, zero for `i` past `2^r.len()`: an address outside the cube
/// weighs nothing (App. A.2).
fn eq_at(r: &[Fp2], i: usize) -> Fp2 {
    if i.checked_shr(r.len() as u32).unwrap_or(0) != 0 {
        return Fp2::ZERO;
    }
    r.iter()
        .enumerate()
        .fold(Fp2::ONE, |e, (t, &rt)| e * bit(rt, (i >> t) & 1))
}

/// `Σ_{v < 2^n} eq(x, v)·eq(y, (o + v) mod 2^n)`, split by the carry
/// `⌊(o + v)/2^n⌋`, `n = x.len() = y.len()` and `o < 2^n`: the addition's
/// carry the only state, from the low bit up (App. A.5, power-of-two carry
/// peeling). `8n` products.
fn shifted(x: &[Fp2], y: &[Fp2], o: usize) -> [Fp2; 2] {
    debug_assert!(x.len() == y.len() && o >> x.len() == 0);
    let mut state = [Fp2::ONE, Fp2::ZERO];
    for (t, (&xt, &yt)) in x.iter().zip(y).enumerate() {
        let ot = (o >> t) & 1;
        let mut next = [Fp2::ZERO; 2];
        for (carry, &w) in state.iter().enumerate() {
            for v in 0..2 {
                let s = ot + v + carry;
                next[s >> 1] += w * bit(xt, v) * bit(yt, s & 1);
            }
        }
        state = next;
    }
    state
}

/// `eq(r, h)` at indices that seldom fall: a table of the low bits, at most
/// six, times the product over the rest, formed again only when they change.
/// Zero past `2^r.len()`.
struct Ascending<'a> {
    r: &'a [Fp2],
    low: &'a [Fp2],
    bits: usize,
    top: Option<(usize, Fp2)>,
}

impl Ascending<'_> {
    fn at(&mut self, h: usize) -> Fp2 {
        let hi = h >> self.bits;
        let top = match self.top {
            Some((at, v)) if at == hi => v,
            _ => {
                let v = eq_at(&self.r[self.bits..], hi);
                self.top = Some((hi, v));
                v
            }
        };
        self.low[h & ((1 << self.bits) - 1)] * top
    }
}

/// A view's runs summed per row, an image or a block of its slice at a time
/// ([`Runs::profile`]).
type Profile = Vec<Vec<Fp2>>;

/// A `B` or `D` view read as runs of `δ` digits (`docs/spec/pcs.md` §4.2): its
/// row `i`'s column `p·δ + u` is the setup's `R_64` element
/// `i·width + p·δ + u` and the witness's place `p·δ̂ + u`, `δ̂ = 2^lp`. A run's
/// sum `G(a) = Σ_{u<δ} eq(ρ_{≥6}, a + u)·eq(r₂[6..6 + lp], u)` at
/// `a = δ̂·h + s` has `a + u = δ̂·(h + c) + (s + u − c·δ̂)`, its carry `c` 0 or
/// 1 as `δ ≤ δ̂`, so `G(a) = L₀[s]·eq(ρ_{≥6+lp}, h) + L₁[s]·eq(ρ_{≥6+lp}, h + 1)`
/// with buckets `L_c[s]` of `δ̂·δ` products, formed once a fold.
struct Runs<'a> {
    delta: usize,
    lp: usize,
    /// Per `s < δ̂`, `[L₀[s], L₁[s]]`: `L_c[s]` is
    /// `Σ_{u<δ, ⌊(s+u)/δ̂⌋ = c} eq(ρ[6..6 + lp], (s + u) mod δ̂)·eq(r₂[6..6 + lp], u)`.
    buckets: Vec<[Fp2; 2]>,
    /// `ρ_{≥6+lp}`, and the table of its low bits.
    high: &'a [Fp2],
    low: Vec<Fp2>,
    bits: usize,
}

impl<'a> Runs<'a> {
    fn new(rho: &'a [Fp2], r2: &[Fp2], delta: usize, places: usize) -> Runs<'a> {
        let lp = log2(places);
        debug_assert!(delta <= places);
        let (s, w) = (eq_table(&rho[CH..CH + lp]), eq_table(&r2[CH..CH + lp]));
        let buckets = (0..places)
            .map(|at| {
                let mut l = [Fp2::ZERO; 2];
                for (u, &wu) in w[..delta].iter().enumerate() {
                    let x = at + u;
                    l[x >> lp] += s[x & (places - 1)] * wu;
                }
                l
            })
            .collect();
        let high = &rho[CH + lp..];
        let bits = high.len().min(CH);
        Runs {
            delta,
            lp,
            buckets,
            high,
            low: eq_table(&high[..bits]),
            bits,
        }
    }

    /// Per row `i < rows` of a view `width` wide, per group `k` of `ys.len()`
    /// consecutive runs — an image's native chunks, or a block's — the runs'
    /// sums under the chunks' witness weights:
    /// `Σ_y ys[y]·G(i·width + (k·ys.len() + y)·δ)`. A row's runs ascend the
    /// setup, so each of `eq(ρ_{≥6+lp}, h)` and `eq(ρ_{≥6+lp}, h + 1)` forms
    /// its high bits' product once a change of them.
    fn profile(&self, rows: usize, width: usize, ys: &[Fp2]) -> Profile {
        let (s, delta, places) = (ys.len(), self.delta, 1 << self.lp);
        debug_assert!(width.is_multiple_of(s * delta));
        (0..rows)
            .map(|i| {
                let mut e = [0, 1].map(|_| Ascending {
                    r: self.high,
                    low: &self.low,
                    bits: self.bits,
                    top: None,
                });
                let mut out = Vec::with_capacity(width / (s * delta));
                let mut acc = Fp2::ZERO;
                for p in 0..width / delta {
                    let a = i * width + p * delta;
                    let (h, at) = (a >> self.lp, a & (places - 1));
                    let [l0, l1] = self.buckets[at];
                    let mut g = l0 * e[0].at(h);
                    // A run past `δ̂ − δ` into its multiple carries.
                    if at + delta > places {
                        g += l1 * e[1].at(h + 1);
                    }
                    acc += ys[p % s] * g;
                    if p % s == s - 1 {
                        out.push(acc);
                        acc = Fp2::ZERO;
                    }
                }
                out
            })
            .collect()
    }
}

/// `ω̃(ρ)` use by use (`docs/spec/pcs.md` §4.2): every group's `A`, every outer
/// slice's `B`, every opening slice's `D`, then with compression every chain's
/// `F₁` and every chain's `F₂` — the rows' order — each use's part handed to
/// `sink`: [`weight_dense`]'s table restricted to that use's terms, extended
/// at `ρ`. `eq_rows` are the rows' `τ₁`-weights and `r₂` the fused
/// sumcheck's point, as there. Reads no setup coefficient and forms no table
/// of the setup's length; `ρ` has [`crate::params::SETUP_VARS`] coordinates,
/// every view inside them (§5).
///
/// [`weight_dense`]: super::weight_dense
pub fn weights(
    p: &Public,
    eq_rows: &[Fp2],
    r2: &[Fp2],
    rho: &[Fp2],
    sink: &mut impl FnMut(Use, Fp2),
) {
    // Every field the fold's groups share is the first's.
    let l = p.parts[0].0;
    let lay = p.layout;
    debug_assert_eq!(p.parts.len(), lay.groups.len());
    debug_assert_eq!(r2.len(), lay.vars());
    let (delta, places) = (l.open_digits, l.places());
    let lp = log2(places);

    // The rows: per group its fold row and its n_A inner rows, groups in
    // order; every outer slice's n_B rows; every opening slice's n_D; with
    // compression a first-map and then a second-map row a chain; last the
    // scalar row.
    let mut inner = Vec::with_capacity(p.parts.len());
    let mut images = 0;
    for (g, _) in p.parts {
        inner.push(images + 1);
        images += 1 + g.n_a;
    }
    let outer: usize = (0..lay.slices.len()).map(|sl| lay.chain(sl).1).sum();
    let chains = lay.chains();
    let opening = images + outer;
    let first_map = opening + lay.opens.len() * l.n_d;
    let second_map = first_map + chains;

    // A on each group's response: coefficient (a·m_A + x)·d_A + ℓ of its view
    // under α^ℓ against entry (u·m_A + x)·d_A + k of its plane u under
    // −b⋆^u·α^k. The d_A coefficients and the m_A elements are aligned on
    // both sides; above them the setup has the rows and the witness the
    // planes, a group's response at a multiple of its plane.
    let la = log2(l.d_a);
    let ring = geometric(&rho[..la], p.alpha) * geometric(&r2[..la], p.alpha);
    let fold_digits = p.parts.iter().map(|(g, _)| g.fold_digits).max();
    let b = base_powers(l.log_b, fold_digits.unwrap_or(0));
    for (g, ((gl, _), ga)) in p.parts.iter().zip(&lay.groups).enumerate() {
        let plane = gl.m * gl.src_digits * gl.d_a;
        let lq = log2(plane);
        debug_assert!(lq <= rho.len(), "every view inside the setup (§5)");
        let rows = (0..gl.n_a).fold(Fp2::ZERO, |acc, a| {
            acc + eq_rows[inner[g] + a] * eq_at(&rho[lq..], a)
        });
        let planes =
            High::new(&r2[lq..]).sum(index(ga.z, plane), gl.fold_digits, |u| Fp2::from(b[u]));
        let elements = eq_eval(&rho[la..lq], &r2[la..lq]);
        sink(Use::A(g), -(ring * elements * rows * planes));
    }

    // B and D: a coefficient's 64 under α^ℓ against a chunk's under α^k, and
    // above them the runs of δ digits.
    let runs = Runs::new(rho, r2, delta, places);
    let chunk = geometric(&rho[..CH], p.alpha) * geometric(&r2[..CH], p.alpha);

    // B on each outer slice's inner images: an image (a block's under one
    // row) is s_A runs of δ, s_A·δ columns from its place in its slice, and
    // s_A·δ̂ chunks at a multiple of themselves in t. Per view, every row's
    // runs an image at a time; per slice, its images' witness weights from
    // its group's offset and its own.
    let image = l.d_a * places;
    let j_t = log2(image);
    let ht = High::new(&r2[j_t..]);
    let ys = eq_table(&r2[CH + lp..j_t]);
    let mut views: Vec<((usize, usize), Profile)> = Vec::new();
    for ((gl, _), ga) in p.parts.iter().zip(&lay.groups) {
        let key = (gl.n_b, slice_width(gl));
        let v = match views.iter().position(|(k, _)| *k == key) {
            Some(v) => v,
            None => {
                views.push((key, runs.profile(key.0, key.1, &ys)));
                views.len() - 1
            }
        };
        let x = &views[v].1;
        let at = index(ga.t, image);
        for sl in ga.slices.clone() {
            let (first, blocks) = lay.slices[sl];
            let rows = &eq_rows[images + lay.outer_row(sl)..][..gl.n_b];
            let s = ht.sum(at + (first - ga.first) * gl.n_a, blocks * gl.n_a, |k| {
                rows.iter()
                    .zip(x)
                    .fold(Fp2::ZERO, |acc, (&w, xr)| acc + w * xr[k])
            });
            sink(Use::B(sl), chunk * s);
        }
    }

    // D on each opening slice's partials: a block's are s_op runs of δ,
    // s_op·δ columns from its place in its slice of the one view every slice
    // reads, and s_op·δ̂ chunks at a multiple of themselves in e. The view's
    // runs a block at a time; per slice, its blocks' witness weights from its
    // first.
    let fold = l.d_op() * places;
    let j_e = log2(fold);
    let he = High::new(&r2[j_e..]);
    let y = runs.profile(l.n_d, open_width(l), &eq_table(&r2[CH + lp..j_e]));
    let e_at = index(lay.e, fold);
    for (o, &(first, blocks)) in lay.opens.iter().enumerate() {
        let rows = &eq_rows[opening + o * l.n_d..][..l.n_d];
        let s = he.sum(e_at + first, blocks, |k| {
            rows.iter()
                .zip(&y)
                .fold(Fp2::ZERO, |acc, (&w, yr)| acc + w * yr[k])
        });
        sink(Use::D(o), chunk * s);
    }

    if !l.compress {
        return;
    }
    // F₁ on each chain's first binary digits: element j = 128·k + j' of its
    // view, k its image row, 32 coefficients under α^ℓ, against the 32
    // entries from c1 + 4096·before + 32·j under α^k. A row's 128 elements
    // start at an offset of c1 that is aligned only at a chunk, the same
    // offset for every chain: its carry's two buckets, then a factor a row.
    let (l1, lr) = (log2(D_F1), log2(D_C * Q_BITS));
    let f1 = geometric(&rho[..l1], p.alpha) * geometric(&r2[..l1], p.alpha);
    let c = lay.c1.start >> l1;
    let (c_hi, c_lo) = (c >> (lr - l1), c & ((1 << (lr - l1)) - 1));
    let carry = shifted(&rho[l1..lr], &r2[l1..lr], c_lo);
    let hr = High::new(&r2[lr..]);
    for ch in 0..chains {
        let (first, rank) = lay.chain(ch);
        let at = c_hi + first / (D_C * Q_BITS);
        let s = (0..rank).fold(Fp2::ZERO, |acc, k| {
            let mut w = carry[0] * hr.at(at + k);
            if c_lo > 0 {
                w += carry[1] * hr.at(at + k + 1);
            }
            acc + eq_at(&rho[lr..], k) * w
        });
        sink(Use::F1(ch), eq_rows[first_map + ch] * f1 * s);
    }

    // F₂ on each chain's second binary digits: element j < 128 of its view,
    // 16 coefficients under α^ℓ, against the 16 entries from
    // c2 + 2048·ch + 16·j under α^k. Every axis is aligned, the view's
    // coefficients above 2048 zero.
    let (l2, lc) = (log2(D_F2), log2(D_F1 * Q_BITS));
    let f2 = geometric(&rho[..l2], p.alpha)
        * geometric(&r2[..l2], p.alpha)
        * eq_eval(&rho[l2..lc], &r2[l2..lc])
        * eq_at(&rho[lc..], 0);
    let hc = High::new(&r2[lc..]);
    let c2 = index(lay.c2, D_F1 * Q_BITS);
    for ch in 0..chains {
        sink(Use::F2(ch), eq_rows[second_map + ch] * f2 * hc.at(c2 + ch));
    }
}
