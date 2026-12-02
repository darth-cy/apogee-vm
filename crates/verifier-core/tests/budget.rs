//! The Fiat–Shamir budget over the format (`docs/spec/pcs.md` §5.1): the
//! reference block's batch, every menu shape alone and `MAX_BATCH_SHARDS` of
//! it, and the bounded worst batches — `MAX_BATCH_SHARDS` kinds of
//! `MAX_KIND_COLUMNS` columns at every height `Kind::bounded` admits — plan
//! within (219) and (172), each case's margins printed and the least
//! reported. A schedule past either is refused in `pcs-verify`'s
//! `tests/budget.rs`.

use constants::family;
use constraints::family_circuit;
use pcs_verify::{Grouping, Ledger, Schedule, Shape, GROUPING};
use verifier_core::{opening_shape, Kind, Profile, MAX_BATCH_SHARDS, MAX_KIND_COLUMNS};

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

/// The least margins seen, each with its case.
struct Least {
    fs: (f64, String),
    tree: (f64, String),
}

impl Least {
    fn new() -> Least {
        Least {
            fs: (f64::MAX, String::new()),
            tree: (f64::MAX, String::new()),
        }
    }

    /// Plan `shapes` under `g`, which must be within the budget, and keep
    /// its margins.
    fn plan(&mut self, name: &str, shapes: &[Shape], g: Grouping, print: bool) {
        let s = Schedule::plan(shapes, g).unwrap_or_else(|r| panic!("{name}, {g:?}: {r}"));
        let l = Ledger::of(&s);
        assert!(l.clone().check().is_ok(), "{name}, {g:?}");
        if print {
            println!(
                "{name}, {g:?}: {} folds, ε_int 2^-{:.2}, (219) margin {:.2} bits; \
                 Tree 2^{:.0}, N_exp 2^{:.2}, (172) margin {:.0} bits",
                s.folds(),
                l.error_bits(),
                l.fs_margin(),
                l.tree.log2(),
                (l.explicit as f64).log2(),
                l.tree_margin(),
            );
        }
        if l.fs_margin() < self.fs.0 {
            self.fs = (l.fs_margin(), format!("{name}, {g:?}"));
        }
        if l.tree_margin() < self.tree.0 {
            self.tree = (l.tree_margin(), format!("{name}, {g:?}"));
        }
    }

    fn report(&self) {
        println!("least (219) margin {:.2} bits: {}", self.fs.0, self.fs.1);
        println!(
            "least (172) margin {:.0} bits: {}",
            self.tree.0, self.tree.1
        );
    }
}

/// **The reference block and the menu are within the budget**: the
/// reference block's 43 shards as one batch under either grouping, and
/// every registered family at every menu height it has a circuit for, alone
/// under either grouping and `MAX_BATCH_SHARDS` of it under `GROUPING`.
#[test]
fn the_reference_block_and_the_menu_are_within_the_budget() {
    let mut least = Least::new();
    let reference: Vec<Shape> = Profile::reference()
        .shape()
        .expect("the registry holds the reference profile's circuits")
        .iter()
        .map(Kind::shape)
        .collect();
    assert_eq!(reference.len(), 43);
    for g in GROUPINGS {
        least.plan("the reference block", &reference, g, true);
    }
    let mut shapes = 0;
    for f in (0..family::COUNT).filter(|f| !family::RETIRED.contains(f)) {
        for vars in family::HEIGHT_MENU.map(u32::trailing_zeros) {
            let Some(c) = family_circuit(f, vars) else {
                continue;
            };
            let shape = opening_shape(&c.artifact);
            let name = format!("family {f} at 2^{vars}");
            for g in GROUPINGS {
                least.plan(&name, std::slice::from_ref(&shape), g, false);
            }
            let full = vec![shape; MAX_BATCH_SHARDS as usize];
            least.plan(
                &format!("{name}, {MAX_BATCH_SHARDS} shards"),
                &full,
                GROUPING,
                false,
            );
            shapes += 1;
        }
    }
    assert!(shapes > 0, "the registry has circuits");
    println!("{shapes} menu shapes");
    least.report();
}

/// **The bounded worst batches are within the budget**: `MAX_BATCH_SHARDS`
/// positions of a kind of `MAX_KIND_COLUMNS` columns — in one group, and
/// three equal ones — at every height from `2^12` to `2^22`, each kind one
/// `Kind::bounded` admits, under either grouping. The largest, at `2^22`,
/// is the format's worst `ε_int`.
#[test]
fn the_bounded_worst_batches_are_within_the_budget() {
    let mut least = Least::new();
    let third = MAX_KIND_COLUMNS / 3;
    for num_vars in 12..=22 {
        for columns in [
            [MAX_KIND_COLUMNS, 0, 0],
            [third, third, MAX_KIND_COLUMNS - 2 * third],
        ] {
            let kind = Kind { num_vars, columns };
            assert_eq!(kind.bounded(), Ok(()), "{kind:?}");
            let batch = vec![kind.shape(); MAX_BATCH_SHARDS as usize];
            let name = format!("{MAX_BATCH_SHARDS} x 2^{num_vars} by {columns:?}");
            for g in GROUPINGS {
                least.plan(&name, &batch, g, num_vars == 22);
            }
        }
    }
    least.report();
}
