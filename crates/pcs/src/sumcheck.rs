//! The sumcheck prover every stage of an opening runs: low variable first,
//! each round sent at `0, 2, …, degree` (the verifier recovers 1), tables zero
//! outside a window and small integers until their first binding, and an
//! `eq(τ, ·)` factor computed on the fly from two half-size tables.
//! `docs/spec/pcs.md` §7.

use field::{Fp, Fp2};
use pcs_verify::proof::Round;
use pcs_verify::ring::fp;
use pcs_verify::verify::absorb_round;
use poly::eq_table;
use rayon::prelude::*;
use transcript::Transcript;

/// A table's entries.
pub enum Vals {
    Small(Vec<i16>),
    /// Base-field entries: the setup prefix a scan reads (`docs/spec/pcs.md`
    /// §4.1), at half an extension table's size until its first binding.
    Base(Vec<Fp>),
    Ext(Vec<Fp2>),
}

/// A multilinear table over `{0,1}^μ`: `vals` at `[start, start + len)`, zero
/// elsewhere.
pub struct Table {
    pub start: usize,
    pub vals: Vals,
}

impl Table {
    pub fn small(start: usize, v: Vec<i16>) -> Table {
        Table {
            start,
            vals: Vals::Small(v),
        }
    }

    pub fn ext(start: usize, v: Vec<Fp2>) -> Table {
        Table {
            start,
            vals: Vals::Ext(v),
        }
    }

    pub fn base(start: usize, v: Vec<Fp>) -> Table {
        Table {
            start,
            vals: Vals::Base(v),
        }
    }

    fn len(&self) -> usize {
        match &self.vals {
            Vals::Small(v) => v.len(),
            Vals::Base(v) => v.len(),
            Vals::Ext(v) => v.len(),
        }
    }

    #[inline]
    pub fn get(&self, i: usize) -> Fp2 {
        if i < self.start || i >= self.start + self.len() {
            return Fp2::ZERO;
        }
        match &self.vals {
            Vals::Small(v) => Fp2::from(fp(v[i - self.start] as i64)),
            Vals::Base(v) => Fp2::from(v[i - self.start]),
            Vals::Ext(v) => v[i - self.start],
        }
    }

    fn bind(&mut self, r: Fp2) {
        let lo = self.start / 2;
        let hi = (self.start + self.len()).div_ceil(2);
        let out: Vec<Fp2> = (lo..hi)
            .into_par_iter()
            .map(|i| {
                let a = self.get(2 * i);
                a + r * (self.get(2 * i + 1) - a)
            })
            .collect();
        *self = Table::ext(lo, out);
    }
}

/// The widest summand: a range stage over eight child nodes and its norm table.
const MAX_TABLES: usize = 12;

/// `eq(τ, ·)` over the variables a round has not bound, as two half tables.
struct SplitEq {
    lo: Vec<Fp2>,
    hi: Vec<Fp2>,
    bits: usize,
}

impl SplitEq {
    fn new(tau: &[Fp2]) -> SplitEq {
        let bits = tau.len() / 2;
        SplitEq {
            lo: eq_table(&tau[..bits]),
            hi: eq_table(&tau[bits..]),
            bits,
        }
    }

    #[inline]
    fn at(&self, i: usize) -> Fp2 {
        self.lo[i & ((1 << self.bits) - 1)] * self.hi[i >> self.bits]
    }
}

/// Prove `Σ_{x ∈ {0,1}^μ} f(e(x), tables(x)) = claim`, `e(x) = eq(τ, x)` when
/// `tau` is given and 1 otherwise; `f` applies `e` to whichever terms carry
/// it. With `dense` false, pairs outside every table's window are skipped,
/// which is sound only where `f` vanishes at all-zero tables. Returns the
/// rounds and the point; the tables end bound, each value at `get(0)`.
pub fn prove(
    t: &mut Transcript,
    mu: usize,
    tables: &mut [Table],
    tau: Option<&[Fp2]>,
    degree: usize,
    dense: bool,
    f: impl Fn(Fp2, &[Fp2]) -> Fp2 + Sync,
) -> (Vec<Round>, Vec<Fp2>) {
    let n = tables.len();
    assert!(
        n <= MAX_TABLES,
        "a sumcheck reads at most {MAX_TABLES} tables"
    );
    let mut rounds = Vec::with_capacity(mu);
    let mut point = Vec::with_capacity(mu);
    let mut prefix = Fp2::ONE;
    for j in 0..mu {
        let pairs = 1usize << (mu - j - 1);
        let (lo, hi) = if dense {
            (0, pairs)
        } else {
            let lo = tables.iter().map(|tb| tb.start / 2).min().unwrap_or(0);
            let hi = tables
                .iter()
                .map(|tb| (tb.start + tb.len()).div_ceil(2))
                .max()
                .unwrap_or(0)
                .min(pairs);
            (lo.min(hi), hi)
        };
        let rest = tau.map(|tau| SplitEq::new(&tau[j + 1..]));
        let tj = tau.map(|tau| tau[j]);
        let g: Vec<Fp2> = (lo..hi)
            .into_par_iter()
            .fold(
                || vec![Fp2::ZERO; degree + 1],
                |mut acc, p| {
                    let e_rest = rest.as_ref().map_or(Fp2::ONE, |s| s.at(p));
                    let mut v = [Fp2::ZERO; MAX_TABLES];
                    let mut d = [Fp2::ZERO; MAX_TABLES];
                    for (i, tb) in tables.iter().enumerate() {
                        v[i] = tb.get(2 * p);
                        d[i] = tb.get(2 * p + 1) - v[i];
                    }
                    let (v, d) = (&mut v[..n], &d[..n]);
                    for (x, slot) in acc.iter_mut().enumerate() {
                        let e = match tj {
                            Some(tj) => {
                                let xe = fp(x as i64);
                                // eq(τ_j, X) = (1 − τ_j)(1 − X) + τ_j·X.
                                prefix
                                    * ((Fp2::ONE - tj) * (Fp2::ONE - Fp2::from(xe)) + tj * xe)
                                    * e_rest
                            }
                            None => Fp2::ONE,
                        };
                        *slot += f(e, v);
                        for (vi, &di) in v.iter_mut().zip(d) {
                            *vi += di;
                        }
                    }
                    acc
                },
            )
            .reduce(
                || vec![Fp2::ZERO; degree + 1],
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x += y;
                    }
                    a
                },
            );
        let round: Round = core::iter::once(g[0])
            .chain(g[2..].iter().copied())
            .collect();
        let r = absorb_round(t, &round);
        // The extension tables first: binding one halves it, where a small
        // or a base table's first binding makes an extension table of half
        // its entries, at least as many bytes. So a round grows a table only
        // once the tables that shrink have let half of theirs go, and an
        // opening's tables peak lower (`docs/spec/pcs.md` §8.1). A binding
        // reads its own table alone, so the order reaches no value.
        let (ext, rest): (Vec<&mut Table>, Vec<&mut Table>) = tables
            .iter_mut()
            .partition(|tb| matches!(tb.vals, Vals::Ext(_)));
        for tb in ext.into_iter().chain(rest) {
            tb.bind(r);
        }
        if let Some(tj) = tj {
            prefix *= (Fp2::ONE - tj) * (Fp2::ONE - r) + tj * r;
        }
        rounds.push(round);
        point.push(r);
    }
    (rounds, point)
}

/// The rounds [`prove_packed`] runs on its packed letters before it binds a
/// table: one entry per sixteen of the original's.
const PACKED_ROUNDS: usize = 4;

/// `eq(τ_j, X) = (1 − τ_j)(1 − X) + τ_j·X` at the integer `x`.
fn eq_at_int(tj: Fp2, x: usize) -> Fp2 {
    let xe = fp(x as i64);
    (Fp2::ONE - tj) * (Fp2::ONE - Fp2::from(xe)) + tj * xe
}

/// `Σ_c w_c·h(a_c + X·(b_c − a_c))` at `X = 0, 1, …, degree`, class `c` the
/// line from `bound[c mod k]` to `bound[c / k]`, `k = |bound|`.
fn class_sums(
    w: &[Fp2],
    bound: &[Fp2],
    degree: usize,
    h: &(impl Fn(Fp2) -> Fp2 + Sync),
) -> Vec<Fp2> {
    let k = bound.len();
    (0..=degree)
        .map(|x| {
            let xe = Fp2::from(fp(x as i64));
            w.par_iter()
                .enumerate()
                .filter(|(_, &wc)| wc != Fp2::ZERO)
                .map(|(c, &wc)| {
                    let (a, b) = (bound[c % k], bound[c / k]);
                    wc * h(a + xe * (b - a))
                })
                .reduce(|| Fp2::ZERO, |x, y| x + y)
        })
        .collect()
}

/// The table one round binds a table of `bound`'s classes into: class
/// `c = lo + k·hi` takes `bound[lo] + r·(bound[hi] − bound[lo])`.
fn bind_classes(bound: &[Fp2], r: Fp2) -> Vec<Fp2> {
    let k = bound.len();
    (0..k * k)
        .map(|c| bound[c % k] + r * (bound[c / k] - bound[c % k]))
        .collect()
}

/// [`prove`] for `Σ_x eq(τ, x)·h(s(x))` over a table `s` whose every entry is
/// one of four `letters`, given as its 2-bit letter indices packed eight to a
/// `u16` (entry `8i + t` at bits `2t`) and letter 0 past the end; `letters[0]`
/// and `h(0)` are zero. Returns the rounds, the point and `s` bound there:
/// those [`prove`] returns over `s` itself, dense off.
///
/// The first four rounds bind no table. At round `j < 3` a pair spans
/// `2^(j+1)` entries, one of `4^(2^(j+1))` classes (16, 256, 65536), so the
/// round runs `h` once per class and point, weighed by the class's summed
/// `eq(τ[j+1..], p)`; every class mass is a sum over the octets' masses, one
/// pass over the codes. At round 3 a pair is two octets, each bound by a
/// lookup. Only then is a table built, one entry per sixteen of `s`'s.
pub fn prove_packed(
    t: &mut Transcript,
    mu: usize,
    codes: &[u16],
    tau: &[Fp2],
    letters: [Fp2; 4],
    degree: usize,
    h: impl Fn(Fp2) -> Fp2 + Sync,
) -> (Vec<Round>, Vec<Fp2>, Fp2) {
    assert!(mu >= PACKED_ROUNDS, "a packed table spans sixteen entries");
    assert!(codes.len() <= 1 << (mu - 3), "the codes fit the cube");
    debug_assert_eq!((letters[0], h(Fp2::ZERO)), (Fp2::ZERO, Fp2::ZERO));
    // Octet q's mass, `eq(τ[3..], q)`, by code. A round-0 pair is the octet's
    // `u`-th pair of entries, weighed `eq(τ[1..3], u)·eq(τ[3..], q)`, and a
    // round-1 pair its `v`-th half, `eq(τ[2], v)·eq(τ[3..], q)`.
    let octet = SplitEq::new(&tau[3..]);
    let run = codes.len().div_ceil(rayon::current_num_threads()).max(1);
    let w2 = codes
        .par_chunks(run)
        .enumerate()
        .map(|(i, cs)| {
            let mut acc = vec![Fp2::ZERO; 1 << 16];
            for (k, &c) in cs.iter().enumerate() {
                acc[c as usize] += octet.at(i * run + k);
            }
            acc
        })
        .reduce(
            || vec![Fp2::ZERO; 1 << 16],
            |mut a, b| {
                a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                a
            },
        );
    let (pair, half) = (eq_table(&tau[1..3]), eq_table(&tau[2..3]));
    let (mut w0, mut w1) = (vec![Fp2::ZERO; 16], vec![Fp2::ZERO; 256]);
    for (c, &m) in w2.iter().enumerate().filter(|(_, &m)| m != Fp2::ZERO) {
        for (u, &e) in pair.iter().enumerate() {
            w0[(c >> (4 * u)) & 0xf] += e * m;
        }
        for (v, &e) in half.iter().enumerate() {
            w1[(c >> (8 * v)) & 0xff] += e * m;
        }
    }
    let mut rounds = Vec::with_capacity(mu);
    let mut point = Vec::with_capacity(mu);
    let mut prefix = Fp2::ONE;
    let mut bound = letters.to_vec();
    let mut absorb = |j: usize, sums: Vec<Fp2>, rounds: &mut Vec<Round>, point: &mut Vec<Fp2>| {
        let g: Vec<Fp2> = sums
            .iter()
            .enumerate()
            .map(|(x, &s)| prefix * eq_at_int(tau[j], x) * s)
            .collect();
        let round: Round = core::iter::once(g[0])
            .chain(g[2..].iter().copied())
            .collect();
        let r = absorb_round(t, &round);
        prefix *= (Fp2::ONE - tau[j]) * (Fp2::ONE - r) + tau[j] * r;
        rounds.push(round);
        point.push(r);
        r
    };
    for (j, w) in [w0, w1, w2].iter().enumerate() {
        let r = absorb(
            j,
            class_sums(w, &bound, degree, &h),
            &mut rounds,
            &mut point,
        );
        bound = bind_classes(&bound, r);
    }
    // Round 3: octets 2p and 2p + 1, each its code's bound value.
    let octet_at = |i: usize| bound[codes.get(i).map_or(0, |&c| c as usize)];
    let pairs = codes.len().div_ceil(2);
    let rest = SplitEq::new(&tau[PACKED_ROUNDS..]);
    let sums = (0..pairs)
        .into_par_iter()
        .fold(
            || vec![Fp2::ZERO; degree + 1],
            |mut acc, p| {
                let (a, b) = (octet_at(2 * p), octet_at(2 * p + 1));
                let (e, d) = (rest.at(p), b - a);
                let mut v = a;
                for slot in acc.iter_mut() {
                    *slot += e * h(v);
                    v += d;
                }
                acc
            },
        )
        .reduce(
            || vec![Fp2::ZERO; degree + 1],
            |mut a, b| {
                a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                a
            },
        );
    let r = absorb(3, sums, &mut rounds, &mut point);
    let mut tables = [Table::ext(
        0,
        (0..pairs)
            .into_par_iter()
            .map(|p| octet_at(2 * p) + r * (octet_at(2 * p + 1) - octet_at(2 * p)))
            .collect(),
    )];
    let (more, at) = prove(
        t,
        mu - PACKED_ROUNDS,
        &mut tables,
        Some(&tau[PACKED_ROUNDS..]),
        degree,
        false,
        |e, v| prefix * e * h(v[0]),
    );
    rounds.extend(more);
    point.extend(at);
    (rounds, point, tables[0].get(0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use constants::transcript_tags::PCS_MESSAGE;

    fn fp2(rng: &mut test_support::Rng) -> Fp2 {
        Fp2 {
            c0: Fp::from_u64(rng.next_u64()),
            c1: Fp::from_u64(rng.next_u64()),
        }
    }

    fn before() -> Transcript {
        let mut t = Transcript::new();
        t.append_ext(PCS_MESSAGE, &[Fp2::ONE]);
        t
    }

    /// A fold's fused summand: the witness's digits `v[0]`, the dense
    /// weights `v[1]` and the binary weights `v[2]`, `e = eq(τ, x)`.
    fn summand(gamma: Fp2) -> impl Fn(Fp2, &[Fp2]) -> Fp2 + Sync {
        move |e, v| v[0] * v[1] + (e * gamma + v[2]) * v[0] * (v[0] + Fp2::ONE)
    }

    /// A fold's fused tables over `2^mu` entries from seed `seed`: digits of
    /// `b⋆ = 2^3` on `[0, len)`, as `i16`, `small` entries long, every one
    /// from `len` on zero; dense weights on `[0, len)`; binary weights on
    /// `[start, len)`.
    fn fused(seed: u64, len: usize, start: usize, small: usize) -> Vec<Table> {
        let mut rng = test_support::Rng::new(seed);
        let digits = (0..small)
            .map(|i| match i < len {
                true => (rng.next_u64() % 8) as i16 - 4,
                false => 0,
            })
            .collect();
        let dense = (0..len).map(|_| fp2(&mut rng)).collect();
        let binary = (start..len).map(|_| fp2(&mut rng)).collect();
        vec![
            Table::small(0, digits),
            Table::ext(0, dense),
            Table::ext(start, binary),
        ]
    }

    /// **A witness's table cut at its layout's end proves as the whole one**
    /// (`docs/spec/pcs.md` §8.1): the fused sumcheck over a witness of
    /// `2^10` entries, its last 324 zero padding, run once with the table
    /// over all `2^10` and once over the first 700 alone, sends the same
    /// rounds, draws the same point and binds every table to the same value.
    #[test]
    fn a_witness_cut_at_its_layout_end_proves_as_the_whole_one() {
        let (mu, len, start) = (10, 700, 640);
        let tau: Vec<Fp2> = {
            let mut rng = test_support::Rng::new(7);
            (0..mu).map(|_| fp2(&mut rng)).collect()
        };
        let gamma = Fp2::from(Fp::from_u64(11));
        let run = |small: usize| {
            let mut tables = fused(3, len, start, small);
            let mut t = before();
            let (rounds, point) = prove(
                &mut t,
                mu,
                &mut tables,
                Some(&tau),
                3,
                false,
                summand(gamma),
            );
            let values: Vec<Fp2> = tables.iter().map(|tb| tb.get(0)).collect();
            (rounds, point, values, t.challenge(PCS_MESSAGE))
        };
        assert_eq!(run(len), run(1 << mu));
    }

    /// The rounds of [`prove`] by their definition, every table bound in the
    /// order given: round `j`'s value at `x` is the sum over every pair of
    /// `f` on each table's line through `x`, `eq(τ, ·)` a table of its own,
    /// bound with the rest.
    fn by_definition(
        t: &mut Transcript,
        mu: usize,
        tables: &mut [Table],
        tau: &[Fp2],
        degree: usize,
        f: impl Fn(Fp2, &[Fp2]) -> Fp2,
    ) -> (Vec<Round>, Vec<Fp2>) {
        let mut eq = Table::ext(0, eq_table(tau));
        let mut point = Vec::new();
        let mut rounds = Vec::new();
        for j in 0..mu {
            let g: Vec<Fp2> = (0..=degree)
                .map(|x| {
                    let x = Fp2::from(fp(x as i64));
                    let line = |tb: &Table, p: usize| {
                        let a = tb.get(2 * p);
                        a + x * (tb.get(2 * p + 1) - a)
                    };
                    (0..1usize << (mu - j - 1)).fold(Fp2::ZERO, |acc, p| {
                        let v: Vec<Fp2> = tables.iter().map(|tb| line(tb, p)).collect();
                        acc + f(line(&eq, p), &v)
                    })
                })
                .collect();
            let round: Round = core::iter::once(g[0])
                .chain(g[2..].iter().copied())
                .collect();
            let r = absorb_round(t, &round);
            for tb in tables.iter_mut().chain([&mut eq]) {
                tb.bind(r);
            }
            rounds.push(round);
            point.push(r);
        }
        (rounds, point)
    }

    /// **A round's bindings, in any order, reach no value**
    /// (`docs/spec/pcs.md` §8.1): [`prove`] binds the extension tables
    /// first, and its rounds, point and bound tables are those of the
    /// sumcheck by definition, which binds the small table first, as the
    /// tables are given.
    #[test]
    fn the_binding_order_reaches_no_value() {
        let (mu, len, start) = (8, 200, 130);
        let tau: Vec<Fp2> = {
            let mut rng = test_support::Rng::new(9);
            (0..mu).map(|_| fp2(&mut rng)).collect()
        };
        let gamma = Fp2::from(Fp::from_u64(13));
        let mut tables = fused(5, len, start, len);
        let mut t = before();
        let proved = prove(
            &mut t,
            mu,
            &mut tables,
            Some(&tau),
            3,
            false,
            summand(gamma),
        );
        let mut reference = fused(5, len, start, len);
        let mut u = before();
        let defined = by_definition(&mut u, mu, &mut reference, &tau, 3, summand(gamma));
        assert_eq!(proved, defined);
        let values = |tables: &[Table]| -> Vec<Fp2> { tables.iter().map(|tb| tb.get(0)).collect() };
        assert_eq!(values(&tables), values(&reference));
        assert_eq!(t.challenge(PCS_MESSAGE), u.challenge(PCS_MESSAGE));
    }
}
