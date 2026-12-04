//! The leaf's table (`docs/spec/recursion.md` §6.4): over every supported
//! `(family, height)` pair at its standard height, at a batch bound `K`,
//! every program a leaf's run calls is emitted once, by its name, and the
//! table's rows fit the leaf class's heights. What the table holds a run's
//! calls to is the native run's names (`node::run`), which the plan finds
//! here (`recursion::plan`).

use recursion::class::Class;
use recursion::classes::standard_pairs;
use recursion::table::{self, names, Leaf};

/// **The leaf's table over the standard pairs emits and fits `N22`.** At
/// `K = 8`: `BATCH_BEGIN(8)`, a `SHARD` a pair, a `STATEMENT` a memory
/// commitment's length at every position, the generic opening's programs
/// and a tail a successor size the class set reaches, every program named
/// once; each family's rows below `N22`'s heights.
#[test]
fn the_leaf_table_over_the_standard_pairs_fits_n22() {
    let pairs = standard_pairs();
    let leaf = Leaf::new(Class::N22, &pairs, 8).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let t = table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    let names: std::collections::BTreeSet<&str> = t.programs().map(|p| p.name.as_str()).collect();
    assert_eq!(names.len(), t.entries.len(), "every program named once");
    for name in [names::START, names::FINISH, names::FLIP, names::PROFILE] {
        assert!(names.contains(name), "{name}");
    }
    assert!(
        names.contains(names::batch_begin(8).as_str()),
        "BATCH_BEGIN(8)"
    );
    for &(f, h) in &pairs {
        let shard = names::shard(f, h.trailing_zeros());
        assert!(names.contains(shard.as_str()), "{shard}");
    }
    for mu in leaf.roots.keys() {
        let end = names::root_end_mu(*mu);
        assert!(names.contains(end.as_str()), "{end}");
    }
    let rows = t.rows();
    let heights = Class::N22.heights();
    println!(
        "the leaf's table at K = 8: {} programs, {} successor sizes; rows {rows:?} of {heights:?}",
        t.entries.len(),
        leaf.roots.len()
    );
    assert!(rows.arith < heights.arith, "RX_ARITH");
    assert!(rows.chal < heights.chal, "RX_CHAL");
    assert!(rows.io < heights.io, "RX_IO");
    assert!(rows.rounds < heights.rounds, "RX_ROUNDS");
}
