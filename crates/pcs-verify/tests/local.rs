//! The local rows' weight from its factors (R9, `docs/spec/pcs.md` §4.2): the
//! pieces `local::local` is built from, each against a direct sum over
//! `poly::eq_table` — a geometric axis is its per-bit product; a padded digit
//! axis is its `popcount(δ)` windows, zero on its padding; a family of runs of
//! `2^j` at multiples of `2^j` is its vector's factor on the low `j` bits
//! times its scalars' on the rest, and off those multiples it is not; a
//! family's scalars are summed at consecutive runs — and every run family met
//! with a part that is not zero, so that a sign flipped in any one of them is
//! caught. Every layout of the contract tests, here and in `verifier-core`,
//! holds the factors to the walk family by family (`common::check_local`).

mod common;

use common::{check_fold, Claims, Rng};
use field::{Fp, Fp2};
use pcs_verify::local::{digits, geometric, High, Local, Run, RUNS};
use pcs_verify::params::{Level, Method, FAMILY_128, FAMILY_64, OPEN_SLICE};
use pcs_verify::relation::setup_len;
use pcs_verify::ring::powers;
use pcs_verify::verify::log2_ceil;
use poly::eq_table;

/// `b^u` for `u < n`, `b = 2^log`.
fn powers_of(log: u32, n: usize) -> Vec<Fp> {
    let b = Fp::from_u64(1 << log);
    let mut out = vec![Fp::ONE];
    while out.len() < n {
        let last = *out.last().expect("one power");
        out.push(last * b);
    }
    out
}

/// The point of `{0, 1}^n` that is index `u`'s bits.
fn place(u: usize, n: usize) -> Vec<Fp2> {
    (0..n)
        .map(|t| {
            if (u >> t) & 1 == 1 {
                Fp2::ONE
            } else {
                Fp2::ZERO
            }
        })
        .collect()
}

#[test]
fn a_geometric_axis_is_its_per_bit_product() {
    let mut rng = Rng(1);
    for n in 0..=9 {
        let (r, x) = (rng.fp2s(n), rng.fp2());
        let (mut direct, mut power) = (Fp2::ZERO, Fp2::ONE);
        for e in eq_table(&r) {
            direct += power * e;
            power *= x;
        }
        assert_eq!(geometric(&r, x), direct, "{n} bits");
    }
}

/// Every `b⋆` a level takes — `δ` 22, 16, 13 and 11 digits — and every `δ`
/// of 32 places, each in its `δ̂` places and in twice as many.
#[test]
fn a_padded_digit_axis_is_its_popcount_windows() {
    let mut rng = Rng(2);
    let mut cases: Vec<(u32, usize)> = vec![(3, 22), (4, 16), (5, 13), (6, 11)];
    cases.extend((1..=32).map(|delta| (2, delta)));
    for (log_b, delta) in cases {
        let b = powers_of(log_b, delta.max(2));
        let fit = delta.next_power_of_two().trailing_zeros() as usize;
        for n in [fit, fit + 1] {
            let r = rng.fp2s(n);
            let eq = eq_table(&r);
            let direct = (0..delta).fold(Fp2::ZERO, |acc, u| acc + eq[u] * b[u]);
            assert_eq!(digits(&r, &b, delta), direct, "δ = {delta} in 2^{n}");
            // At a place, its digit's power; on the padding, nothing.
            for u in 0..1 << n {
                let want = if u < delta {
                    Fp2::from(b[u])
                } else {
                    Fp2::ZERO
                };
                assert_eq!(
                    digits(&place(u, n), &b, delta),
                    want,
                    "δ = {delta}, place {u}"
                );
            }
        }
    }
}

/// A family of `n` runs of `2^j` entries, run `i` from `(base + i)·2^j` under
/// scalar `s_i`: its vector's factor on `r_{<j}` times `High`'s sum on
/// `r_{≥j}` is the family's sum — a geometric vector `x^w` at every `j`, and
/// a value's digits in their places under a chunk's `x^k` — from every kind
/// of first run, across the high table's 64-run buckets. The same family one
/// entry off its multiples is another sum.
#[test]
fn a_run_of_2_to_the_j_at_a_multiple_of_itself_factors() {
    let mut rng = Rng(3);
    let mu = 13;
    let r = rng.fp2s(mu);
    let eq = eq_table(&r);
    let x = rng.fp2();
    let xs = powers(x, 1 << mu);
    // Σ_i s_i·Σ_w v(w)·eq(r, (base + i)·2^j + off + w).
    let family = |j: usize, base: usize, s: &[Fp2], off: usize, v: &dyn Fn(usize) -> Fp2| {
        s.iter().enumerate().fold(Fp2::ZERO, |acc, (i, &si)| {
            let start = ((base + i) << j) + off;
            let run = (0..1usize << j).fold(Fp2::ZERO, |a, w| a + v(w) * eq[start + w]);
            acc + si * run
        })
    };
    let firsts = |j: usize| {
        let runs = 1usize << (mu - j);
        [
            (0, runs),
            (runs / 2, runs / 2),
            (runs - 1, 1),
            (runs / 3, runs / 3 + 1),
        ]
    };
    let geometric_vector = |w: usize| xs[w];
    for j in [0, 1, 5, 6, 7, 11, 13] {
        let vector = geometric(&r[..j], x);
        for (base, n) in firsts(j) {
            let s = rng.fp2s(n);
            let factored = vector * High::new(&r[j..]).sum(base, n, |i| s[i]);
            let direct = family(j, base, &s, 0, &geometric_vector);
            assert_eq!(factored, direct, "{n} runs of 2^{j} from run {base}");
            if j > 0 && n > 0 && ((base + n) << j) < 1 << mu {
                let moved = family(j, base, &s, 1, &geometric_vector);
                assert_ne!(factored, moved, "{n} runs of 2^{j} off their multiple");
            }
        }
    }
    // u·64 + k ↦ b^u·x^k for u < δ, zero on the padding: 11 digits in 16
    // places, 22 in 32.
    for (log_b, delta) in [(6, 11), (3, 22)] {
        let b = powers_of(log_b, delta);
        let j = 6 + delta.next_power_of_two().trailing_zeros() as usize;
        let digit_vector = |w: usize| {
            if w >> 6 < delta {
                xs[w & 63] * b[w >> 6]
            } else {
                Fp2::ZERO
            }
        };
        let vector = geometric(&r[..6], x) * digits(&r[6..j], &b, delta);
        for (base, n) in firsts(j) {
            let s = rng.fp2s(n);
            let factored = vector * High::new(&r[j..]).sum(base, n, |i| s[i]);
            let direct = family(j, base, &s, 0, &digit_vector);
            assert_eq!(factored, direct, "δ = {delta}: {n} runs from run {base}");
        }
    }
}

/// `High`'s sum of scalars at consecutive runs, and one run's `eq`, against
/// the table, from every kind of start: a bucket's first run, inside one,
/// across several.
#[test]
fn a_familys_scalars_are_summed_at_consecutive_runs() {
    let mut rng = Rng(4);
    for len in [0, 3, 6, 7, 10] {
        let r = rng.fp2s(len);
        let eq = eq_table(&r);
        let high = High::new(&r);
        for (i, &e) in eq.iter().enumerate() {
            assert_eq!(high.at(i), e, "eq at {i} of {len} bits");
        }
        let size = 1usize << len;
        for _ in 0..16 {
            let base = rng.u64() as usize % size;
            let n = rng.u64() as usize % (size - base + 1);
            let s = rng.fp2s(n);
            let direct = (0..n).fold(Fp2::ZERO, |acc, i| acc + s[i] * eq[base + i]);
            assert_eq!(high.sum(base, n, |i| s[i]), direct, "{n} from {base}");
        }
    }
}

/// A root-like packing group at `d_A = 256`, `2^16` sources in four digits,
/// `b⋆ = 2^3`: `n_B = 3` puts a rank that is not a power of two inside the
/// images' bit axis.
fn pack(m: usize, n_a: usize, n_b: usize, fold_digits: usize, blocks: usize) -> Level {
    Level {
        method: Method::Pack,
        d_a: 256,
        family: FAMILY_128,
        m,
        input_len: blocks * m * 256,
        blocks,
        src_log: 16,
        src_digits: 4,
        n_a,
        n_b,
        n_d: 2,
        log_b: 3,
        open_digits: 22,
        fold_digits,
        slice_blocks: 32,
        open_blocks: OPEN_SLICE,
        compress: true,
        s_max: None,
    }
}

/// A trace level on the Euclidean route, `b⋆ = 2^5`: 13 digits in 16 places.
fn trace(blocks: usize, compress: bool) -> Level {
    Level {
        method: Method::Trace,
        d_a: 64,
        family: FAMILY_64,
        m: 4,
        input_len: blocks * 4 * 64,
        blocks,
        src_log: 0,
        src_digits: 1,
        n_a: 2,
        n_b: 1,
        n_d: 3,
        log_b: 5,
        open_digits: 13,
        fold_digits: 4,
        slice_blocks: 32,
        open_blocks: OPEN_SLICE,
        compress,
        s_max: Some(1 << 40),
    }
}

/// Fold `parts` at one draw: the factors, which `check_fold` holds to the
/// walk family by family and to the runs' local part.
fn draw(parts: &[(&Level, Vec<usize>)], claims: &Claims, seed: u64) -> Local {
    let mut rng = Rng(seed);
    let need = parts
        .iter()
        .map(|(l, _)| setup_len(l))
        .max()
        .expect("a group");
    let setup: Vec<Fp> = (0..need).map(|_| rng.fp()).collect();
    check_fold(parts, claims, &setup, seed)
}

/// Every run family takes a part that is not zero at some fold — a batched
/// root of two compressed groups, whose `n_B` is 3, and a trace level on the
/// Euclidean route, compressed and not — so that `check_fold`, which holds
/// the factors to the walk family by family, catches a sign flipped in any
/// one of them: the flipped family's part, and with it `m_local(r₂)`, moves
/// off the reference.
#[test]
fn a_sign_flipped_in_any_family_is_caught() {
    let mut met = [false; RUNS];
    let mut flips = |m: &Local| {
        for run in Run::ALL {
            let part = m.get(run);
            if part == Fp2::ZERO {
                continue;
            }
            met[run as usize] = true;
            let mut flipped = m.clone();
            flipped.runs[run as usize] = -part;
            assert_ne!(flipped.get(run), part, "{run:?} flipped");
            assert_ne!(flipped.value(), m.value(), "{run:?} flipped in m_local");
        }
    };
    let (one, two) = (pack(2, 2, 3, 7, 40), pack(1, 1, 2, 8, 30));
    let parts: Vec<(&Level, Vec<usize>)> = vec![(&one, vec![24, 16]), (&two, vec![30])];
    // A point per group: its packing, tail and position variables, then the
    // blocks of one of its claims, a column each.
    let claims = Claims::Root(
        parts
            .iter()
            .zip([2, 3])
            .map(|((g, _), columns)| {
                let vars = g.stride().trailing_zeros() as usize
                    + g.family.dim.trailing_zeros() as usize
                    + g.m.trailing_zeros() as usize
                    + log2_ceil(g.blocks / columns);
                (vars, columns)
            })
            .collect(),
    );
    for seed in 0..2 {
        flips(&draw(&parts, &claims, 100 + seed));
    }
    for compress in [true, false] {
        let l = trace(37, compress);
        let parts = [(&l, vec![37])];
        flips(&draw(&parts, &Claims::After(log2_ceil(l.input_len)), 200));
    }
    for run in Run::ALL {
        assert!(met[run as usize], "{run:?} is never met");
    }
}
