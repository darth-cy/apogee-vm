//! The Fiat–Shamir budget over the format (`docs/spec/pcs.md` §5.1): mixed
//! batches of the supported families at their standard heights, every menu
//! shape alone and `MAX_BATCH_SHARDS` of it, and the bounded worst batches —
//! `MAX_BATCH_SHARDS` kinds of
//! `MAX_KIND_COLUMNS` columns at every height `Kind::bounded` admits — plan
//! within (219) and (172), each case's margins printed and the least
//! reported. A schedule past either is refused in `pcs-verify`'s
//! `tests/budget.rs`.

use constants::family;
use constraints::family_circuit;
use pcs_verify::{Grouping, Ledger, Schedule, Shape, GROUPING};
use verifier_core::{opening_shape, Kind, MAX_BATCH_SHARDS, MAX_KIND_COLUMNS};

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

/// Every supported application family's shard at its standard height
/// (`docs/spec/circuits.md` §1.1, `family::DEFAULT_HEIGHTS`): every family
/// neither retired nor `RX`'s, which have no standard height.
fn standard() -> Vec<(u32, Shape)> {
    (0..family::COUNT)
        .filter(|f| !family::RETIRED.contains(f) && *f < family::RX_IO)
        .map(|f| {
            let vars = family::DEFAULT_HEIGHTS[f as usize].trailing_zeros();
            let c = family_circuit(f, vars)
                .unwrap_or_else(|| panic!("family {f} has a circuit at its standard height"));
            (f, opening_shape(&c.artifact))
        })
        .collect()
}

/// SplitMix64, for seeded mixes without a dependency.
struct Rng(u64);

impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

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

/// **Mixed standard batches and the menu are within the budget**: one shard
/// of every supported family at its standard height as one batch, and
/// seeded mixes of them, 1 to `MAX_BATCH_SHARDS` shards in random order,
/// under either grouping; and every registered family at every menu height
/// it has a circuit for, alone under either grouping and `MAX_BATCH_SHARDS`
/// of it under `GROUPING`.
#[test]
fn mixed_standard_batches_and_the_menu_are_within_the_budget() {
    let mut least = Least::new();
    let standard = standard();
    let every: Vec<Shape> = standard.iter().map(|(_, s)| s.clone()).collect();
    for g in GROUPINGS {
        least.plan(
            "every supported family at its standard height",
            &every,
            g,
            true,
        );
    }
    let mut rng = Rng(0x5354_414e_4441_5244);
    for round in 0..8 {
        let n = 1 + (rng.u64() % u64::from(MAX_BATCH_SHARDS)) as usize;
        let mix: Vec<Shape> = (0..n)
            .map(|_| {
                standard[(rng.u64() % standard.len() as u64) as usize]
                    .1
                    .clone()
            })
            .collect();
        for g in GROUPINGS {
            least.plan(
                &format!("standard mix {round} of {n} shards"),
                &mix,
                g,
                false,
            );
        }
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
