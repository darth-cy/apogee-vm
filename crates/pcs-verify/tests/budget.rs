//! The Fiat–Shamir budget (`docs/spec/pcs.md` §5.1): `Tree`'s products are
//! rounded the way each check needs, a schedule past (219) or (172) is
//! refused with its ledger, and the planner's refusals are what they were.
//! Mixed batches at the standard heights, the menu and the format's bounded
//! batches are
//! `verifier-core`'s `tests/budget.rs`.

use pcs_verify::budget::Approx;
use pcs_verify::params::{LAMBDA_FS, Q_MAX, TREE_DEGREE};
use pcs_verify::sample::Family;
use pcs_verify::{Grouping, Ledger, Refusal, Schedule, Shape};

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

fn shape(num_vars: u32, columns: &[usize]) -> Shape {
    Shape {
        num_vars,
        columns: columns.to_vec(),
    }
}

/// A small batch of three shapes: two column groups, one, and three.
fn batch() -> Vec<Shape> {
    vec![shape(16, &[4, 2]), shape(13, &[3]), shape(12, &[2, 5, 1])]
}

/// `Approx` rounds up to at least, and down to at most, the exact product,
/// for products of the factors `Tree` multiplies — a sumcheck round's 3 to 6,
/// a fold's `1 + B`, the root's `ξ_ring` — while it fits in `u128`; both
/// are exact while it fits in 64 bits.
#[test]
fn the_rounding_is_directed() {
    for base in [2u128, 3, 4, 5, 6, 7, 4096, 5588, 1 + 446_464] {
        let (mut exact, mut up, mut down) = (1u128, Approx::ONE, Approx::ONE);
        while let Some(next) = exact.checked_mul(base) {
            exact = next;
            up = up.mul(Approx::new(base, true), true);
            down = down.mul(Approx::new(base, false), false);
            assert!(Approx::new(exact, false).le(up), "{base}: up");
            assert!(down.le(Approx::new(exact, true)), "{base}: down");
            if exact < 1 << 64 {
                assert_eq!(
                    (up, down),
                    (Approx::new(exact, true), Approx::new(exact, true))
                );
            }
        }
    }
    assert!(Approx::new(3, true)
        .pow(22, true)
        .le(Approx::new(3u128.pow(22), true)));
}

/// **A schedule past the budget is refused** with its ledger. The batch
/// plans within it; the same schedule with its terminal's challenges drawn
/// from a shell of 128 members, `±X^j`, is past (219) — its terminal blocks
/// over 128 alone exceed `2^−40/(Q_max + 1)` — and with its tail after the
/// root run eight times over is past (172) alone: every repeated fold adds
/// a fold's error, far inside (219), and its rounds' factors to `Tree`.
#[test]
fn a_schedule_past_the_budget_is_refused() {
    for g in GROUPINGS {
        let s = Schedule::plan(&batch(), g).expect("the batch plans");
        let l = Ledger::of(&s);
        let units = l
            .error()
            .expect("a planned schedule's error is below 2^-63");
        assert!(units <= Ledger::threshold(), "{g:?}");
        // The check's integers and the reports' float agree.
        let bits = 191.0 - (units as f64).log2();
        assert!(
            (bits - l.error_bits()).abs() < 1e-6,
            "{bits} {}",
            l.error_bits()
        );
        assert!(l.clone().check().is_ok(), "{g:?}");
        println!(
            "{g:?}: ε_int 2^-{:.2}, (219) margin {:.2} bits at λ_FS {LAMBDA_FS}, Q_max 2^{}; \
             Tree 2^{:.1}, N_exp 2^{:.2}, (172) margin {:.0} bits at degree {TREE_DEGREE}",
            l.error_bits(),
            l.fs_margin(),
            Q_MAX.trailing_zeros(),
            l.tree.log2(),
            (l.explicit as f64).log2(),
            l.tree_margin(),
        );

        let mut weak = s.clone();
        weak.terminal.family = Family {
            dim: 64,
            ones: 1,
            twos: 0,
        };
        let refused = Ledger::of(&weak).check().unwrap_err();
        let Refusal::Budget(ledger) = &refused else {
            panic!("{g:?}: {refused}");
        };
        assert!(ledger.error().is_none_or(|e| e > Ledger::threshold()));
        assert_eq!(
            refused.message(),
            "the batch's schedule exceeds the Fiat–Shamir budget"
        );
        assert!(refused.to_string().contains("(219)"), "{refused}");
        println!("{g:?}, a 128-member terminal shell: {refused}");

        let mut deep = s.clone();
        deep.levels = (0..8).flat_map(|_| s.levels.clone()).collect();
        let l = Ledger::of(&deep);
        assert!(
            l.error().unwrap() <= Ledger::threshold(),
            "{g:?}: (219) holds"
        );
        let refused = l.check().unwrap_err();
        let Refusal::Tree(ledger) = &refused else {
            panic!("{g:?}: {refused}");
        };
        assert!(!ledger.tree.le(ledger.tree_bound()));
        assert_eq!(
            refused.message(),
            "the batch's schedule exceeds the extractor's tree bound"
        );
        assert!(refused.to_string().contains("(172)"), "{refused}");
        println!("{g:?}, {} folds: {refused}", deep.folds());
    }
}

/// The planner's refusals stand: no shard, and a batch whose root successor
/// is past every table row (`tests/refuse.rs`), are refused as unplanned,
/// and `Schedule::new` is `Schedule::plan` without its reason.
#[test]
fn the_planner_refuses_what_it_refused() {
    let big = shape(28, &[128]);
    for g in GROUPINGS {
        assert_eq!(Schedule::plan(&[], g), Err(Refusal::Unplanned));
        assert_eq!(
            Schedule::plan(&vec![big.clone(); 32], g),
            Err(Refusal::Unplanned)
        );
        assert_eq!(Refusal::Unplanned.message(), "no table plans the batch");
        for shapes in [batch(), vec![big.clone(); 16], vec![shape(12, &[1])]] {
            assert_eq!(
                Schedule::new(&shapes, g),
                Schedule::plan(&shapes, g).ok(),
                "{g:?}"
            );
            assert!(Schedule::new(&shapes, g).is_some(), "{g:?}");
        }
    }
}
