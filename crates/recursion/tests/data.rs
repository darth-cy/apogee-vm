//! The generic opening's data arithmetic (`docs/spec/recursion.md` §5.1
//! items 4 and 6), natively against the constants it replaces:
//!
//! - `DIGITS(x, k)` gives `x`'s base-64 digits, and an `x` of `64^k` or more
//!   has none: its last digit's `READ` refuses;
//! - `eq(r, x)` from digit factors is `eq_at(r, x)`, and a joined table's runs
//!   from a data `X` are `High`'s at the constant `X`, at digit carries (`a +
//!   u` past 64) and carries through every high digit (`H = 64^j − 1`);
//! - `[x ≥ t]` at its edges;
//! - the opening matrix's slices, width and rank from the total `B` are
//!   `pcs_verify::Schedule::plan`'s at every `B` to 1,100, at 255, 256 and
//!   257, at each rank step, and on single-family batches the planner lays
//!   out; each slice's blocks, the last's the rest;
//! - and what they cost, emitted: `3(k − 1)` rows a split, four a comparison.

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use pcs_verify::params::{Schedule, GROUPING, OPEN_SLICE};
use recursion::classes::{kind_of, standard_pairs};
use recursion::emit::{self, Spec, Stores};
use recursion::programs::opening::arith::{eq_at, High};
use recursion::programs::opening::data::{
    digits, ge, ge_data, open_matrix, rank_at, rank_steps, slice_blocks, Factors, Joined,
};
use recursion::{Builder, Native, Tape};
use test_support::Rng;
use verifier_core::VerifyError;

const CLASS: VerifyError = VerifyError::Constraint { layer: 3 };

fn native<T>(body: impl FnOnce(&mut Native) -> T) -> Result<T, recursion::Fail> {
    Native::new(Tape::new(Vec::new())).call("data", ADVICE_ORIGIN, body)
}

fn fp2(rng: &mut Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64() % field::A64_C5),
        c1: Fp::from_u64(rng.next_u64() % field::A64_C5),
    }
}

fn base(x: u64) -> Fp2 {
    Fp2::from(Fp::from_u64(x))
}

/// A root level, which every supported kind's shares in what the matrix
/// reads.
fn root() -> pcs_verify::params::Level {
    let (f, h) = standard_pairs()[0];
    kind_of(f, h).unwrap().shape().root().unwrap()
}

#[test]
fn digits_are_xs_and_past_64_to_the_k_there_are_none() {
    let mut rng = Rng::new(11);
    for k in 1..=8usize {
        let top = 1u64 << (6 * k);
        let mut xs = vec![0, 1, 63, 64, top - 1, top / 2];
        xs.extend((0..20).map(|_| rng.next_u64() % top));
        for x in xs.into_iter().filter(|&x| x < top) {
            let (d, _) = native(|n| {
                let v = n.base(x);
                digits(n, v, k, CLASS)
            })
            .expect("a split refuses nothing");
            let got: Vec<u64> = d.iter().map(|v| v.c0.to_u64()).collect();
            let want: Vec<u64> = (0..k).map(|i| (x >> (6 * i)) & 63).collect();
            assert_eq!(got, want, "x {x}, k {k}");
        }
        // Past 64^k the last digit's READ refuses it.
        let r: Vec<Fp2> = (0..6 * k).map(|_| fp2(&mut rng)).collect();
        let fail = native(|n| {
            let r: Vec<_> = r.iter().map(|&x| n.constant(x)).collect();
            let f = Factors::new(n, &r, k);
            let v = n.base(top);
            f.of(n, v, CLASS)
        });
        assert!(fail.is_err(), "k {k}: 64^k has no digits");
    }
}

#[test]
fn digit_factors_are_eq_at_the_index() {
    let mut rng = Rng::new(12);
    for (coords, k) in [(6, 1), (7, 2), (12, 2), (17, 3), (28, 5), (30, 5)] {
        let r: Vec<Fp2> = (0..coords).map(|_| fp2(&mut rng)).collect();
        for _ in 0..12 {
            // Indices inside the cube and past it, which weigh 0.
            let x = rng.next_u64() % (1u64 << (6 * k));
            let (got, want) = native(|n| {
                let rv: Vec<_> = r.iter().map(|&x| n.constant(x)).collect();
                let f = Factors::new(n, &rv, k);
                let v = n.base(x);
                let got = f.of(n, v, CLASS);
                let want = eq_at(n, &rv, x as usize);
                (got, want)
            })
            .unwrap();
            assert_eq!(got, want, "{coords} coordinates, x {x}");
        }
    }
}

#[test]
fn a_joined_tables_runs_are_highs_at_the_constant_offset() {
    let mut rng = Rng::new(13);
    let coords = 22;
    let k = 4;
    let r: Vec<Fp2> = (0..coords).map(|_| fp2(&mut rng)).collect();
    let fs: Vec<Fp2> = (0..300).map(|_| fp2(&mut rng)).collect();
    // Low digits that carry, and high parts that carry through every digit.
    let mut cases = vec![(0u64, 1usize), (63, 2), (62, 65), (64 * 63 + 60, 70)];
    cases.push(((64 * 64 - 1) * 64 + 50, 30));
    cases.push(((1 << 18) - 64 + 7, 120));
    for _ in 0..6 {
        cases.push((
            rng.next_u64() % (1 << 21),
            1 + (rng.next_u64() % 250) as usize,
        ));
    }
    for (x, runs) in cases {
        let (got, want) = native(|n| {
            let rv: Vec<_> = r.iter().map(|&v| n.constant(v)).collect();
            let fv: Vec<_> = fs.iter().map(|&v| n.constant(v)).collect();
            let xv = n.base(x);
            let j = Joined::new(n, &rv, xv, runs, k, CLASS);
            let got = j.sum(n, runs, CLASS, |_, u| fv[u]);
            let mut h = High::new(n, &rv);
            let want = h.sum(n, x as usize, runs, |_, u| fv[u]);
            (got, want)
        })
        .unwrap();
        assert_eq!(got, want, "X {x}, {runs} runs");
    }
}

#[test]
fn a_comparison_holds_at_its_edges() {
    for (x, t) in [
        (0u64, 0u64),
        (0, 1),
        (1, 1),
        (255, 256),
        (256, 256),
        (65535, 1),
        (65535, 65535),
    ] {
        let (o, od) = native(|n| {
            let xv = n.base(x);
            let tv = n.base(t);
            (ge(n, xv, t, 16, CLASS), ge_data(n, xv, tv, 16, CLASS))
        })
        .unwrap();
        let want = base((x >= t) as u64);
        assert_eq!((o, od), (want, want), "[{x} ≥ {t}]");
    }
}

/// The opening matrix's native values at `B` blocks: `pcs_verify`'s.
fn want(blocks: usize) -> (u64, u64, u64) {
    let w = blocks.min(OPEN_SLICE);
    (
        blocks.div_ceil(w) as u64,
        w as u64,
        rank_at(&root(), w) as u64,
    )
}

#[test]
fn the_opening_matrix_is_the_planners_at_every_total() {
    let root = root();
    let (_, steps) = rank_steps(&root);
    assert!(!steps.is_empty(), "the rank steps up below 256 blocks");
    let mut totals: Vec<usize> = (1..=1100).collect();
    totals.extend([2047, 2048, 2049, 65535, 82_236]);
    for (t, _) in &steps {
        let t = *t as usize;
        totals.extend([t - 1, t, t + 1]);
    }
    for blocks in totals {
        let (got, each) = native(|n| {
            let total = n.base(blocks as u64);
            let m = open_matrix(n, total, &root, CLASS);
            let slices = m.slices.c0.to_u64();
            let each: Vec<u64> = (0..slices)
                .map(|i| {
                    let iv = n.base(i);
                    slice_blocks(n, &m, total, iv, CLASS).c0.to_u64()
                })
                .collect();
            ((slices, m.width.c0.to_u64(), m.rank.c0.to_u64()), each)
        })
        .unwrap();
        assert_eq!(got, want(blocks), "B {blocks}");
        let w = got.1 as usize;
        let mut left = blocks;
        for (i, &e) in each.iter().enumerate() {
            assert_eq!(e as usize, w.min(left), "B {blocks}, slice {i}");
            left -= e as usize;
        }
        assert_eq!(left, 0, "B {blocks}: the slices cover the blocks");
    }
}

#[test]
fn the_opening_matrix_is_the_planners_on_planned_batches() {
    for (f, h) in standard_pairs() {
        let kind = kind_of(f, h).unwrap();
        for n in [1usize, 2, 3, 5, 8, 13] {
            let shapes = vec![kind.shape(); n];
            let s = Schedule::plan(&shapes, GROUPING).expect("it plans");
            let blocks: usize = s.groups.iter().map(|g| g.level.blocks).sum();
            let l = &s.groups[0].level;
            let w = l.open_blocks;
            assert_eq!(
                (blocks.div_ceil(w) as u64, w as u64, l.n_d as u64),
                want(blocks),
                "({f}, {h}) × {n}"
            );
        }
    }
}

#[test]
fn what_the_arithmetic_costs() {
    let rows = |body: &dyn Fn(&mut recursion::Emit)| {
        let p = emit::program("data", &Spec::new(Stores::None), |b| body(b)).expect("admitted");
        p.counts.arith
    };
    let empty = rows(&|b| {
        let x = b.base(5);
        b.assert_zero(x, CLASS);
    });
    for k in 2..=6 {
        let split = rows(&|b| {
            let x = b.base(5);
            let (d, _) = digits(b, x, k, CLASS);
            let s = d.iter().fold(b.zero(), |a, &v| b.add(a, v));
            b.assert_zero(s, CLASS);
        });
        // The split's 3(k − 1) rows; the constants 2^10, −64 and the sum's
        // 0, and its k adds.
        assert_eq!(split - empty, 3 * (k as u64 - 1) + 3 + k as u64, "k {k}");
    }
    let cmp = rows(&|b| {
        let x = b.base(5);
        let o = ge(b, x, 3, 16, CLASS);
        b.assert_zero(o, CLASS);
    });
    // Its constant and four rows, the operand's assertion beside them.
    assert_eq!(cmp - empty, 1 + 4, "a comparison");
}
