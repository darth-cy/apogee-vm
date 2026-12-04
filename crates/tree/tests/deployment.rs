//! A deployment's two classes (`docs/spec/orchestration.md` §1.3, §1.5): the
//! leaf's table and the join's, emitted and held below their classes'
//! heights, light; and, `#[ignore]`d for the dev server, the whole
//! deployment at the standard pairs, each class's image derived and its
//! identity committed, with its time and peak memory.

use std::time::Instant;

use constants::family;
use recursion::class::{Class, Rows};
use recursion::programs::frame::{BASE, NODE};
use recursion::table::names;
use recursion::Table;
use tree::{
    check_fan_in, configs, node_batch, node_pairs, tables, DeploymentError, JOIN_CLASS, LEAF_CLASS,
    WINDOW_FAMILIES,
};

/// The smallest deployment: the window families and one instruction
/// family, each at its standard height.
fn small_pairs() -> Vec<(u32, u32)> {
    let mut pairs = vec![
        (family::ADD_SUB_LUI_AUIPC, 1 << 20),
        (family::INIT_TEARDOWN, 1 << 18),
        (family::ZERO_WINDOWS, 1 << 18),
        (family::ADVICE_WINDOWS, 1 << 18),
        (family::PUBLIC_INPUT, 1 << 12),
        (family::PUBLIC_OUTPUT, 1 << 12),
    ];
    pairs.sort_unstable();
    pairs
}

/// Each RX family's part of `t` below its class's height.
fn below(t: &Table, class: Class) -> Result<Rows, String> {
    let (rows, h) = (t.rows(), class.heights());
    for ((name, r), (_, cap)) in rows.named().into_iter().zip(h.named()) {
        if r >= cap {
            return Err(format!("{}'s {name}: {r} rows of {cap}", class.name()));
        }
    }
    Ok(rows)
}

/// **The two tables are a function of the pairs and `K`**: the leaf's holds
/// a batch's programs and no closing; the join's holds the node statements'
/// batch programs at their batch bound, `OPEN`'s header for a base block at
/// every family count a config of the pairs can have and for each node
/// config, `KEY` and the closings; each RX family's part of each table is
/// below its class's height (`docs/spec/orchestration.md` §1.3).
#[test]
fn the_two_tables_are_built_and_fit_their_classes() {
    let pairs = small_pairs();
    let begun = Instant::now();
    let (leaf, join) = tables(&pairs, 2).unwrap_or_else(|e| panic!("the tables: {e}"));
    let took = begun.elapsed().as_secs_f64();

    assert_eq!(leaf.class, LEAF_CLASS);
    assert_eq!(join.class, JOIN_CLASS);
    assert_eq!(leaf.leaf.k, 2);
    assert_eq!(leaf.leaf.pairs, pairs);
    assert_eq!(join.leaf.k, node_batch());
    assert_eq!(join.leaf.pairs, node_pairs());
    assert!(
        node_batch() >= 1 && node_pairs().len() == LEAF_CLASS.config().len(),
        "both classes N22: one node config"
    );

    // The leaf closes no block.
    for name in [names::KEY, names::close(true), names::close(false)] {
        assert!(leaf.get(name).is_none(), "the leaf holds no {name}");
    }
    // The join's headers: a base block's at every count from the window
    // families to every pair, a node's at its config's.
    assert_eq!(
        configs(&pairs),
        (WINDOW_FAMILIES.len()..=pairs.len())
            .map(|m| (BASE, m))
            .chain([(NODE, LEAF_CLASS.config().len())])
            .collect::<Vec<_>>()
    );
    for (kind, m) in configs(&pairs) {
        let ctx = if kind == BASE { 1 } else { 0 };
        let name = names::header(ctx, kind, m);
        assert!(join.get(&name).is_some(), "the join holds {name}");
    }
    for name in [names::KEY, names::close(true), names::close(false)] {
        assert!(join.get(name).is_some(), "the join holds {name}");
    }

    let leaf_rows = below(&leaf, LEAF_CLASS).unwrap_or_else(|e| panic!("{e}"));
    let join_rows = below(&join, JOIN_CLASS).unwrap_or_else(|e| panic!("{e}"));
    eprintln!(
        "tables of {} pairs at K = 2 in {took:.1} s: the leaf {} programs, {:?}; the join {} \
         programs, {:?}",
        pairs.len(),
        leaf.programs().count(),
        leaf_rows.named(),
        join.programs().count(),
        join_rows.named(),
    );
}

/// **`F` is held to the join** (`docs/spec/orchestration.md` §1.4, "The join
/// holds `F`"): over the standard tables, `check_fan_in` accepts the most
/// children the join holds, `recursion::cost::fan_in`, two or more, and
/// refuses one more; and `Deployment::new` refuses that `F` before anything
/// heavy, its tables made and its images not.
#[test]
fn f_is_held_to_the_join_before_anything_heavy() {
    let pairs = recursion::classes::standard_pairs();
    let (_, join) = tables(&pairs, 32).unwrap_or_else(|e| panic!("the tables: {e}"));
    let most = check_fan_in(&join, 2).unwrap_or_else(|e| panic!("F = 2: {e}"));
    assert!(most >= 2, "the join holds two children: {most}");
    let f = u32::try_from(most).expect("a fan-in");
    assert_eq!(check_fan_in(&join, f), Ok(most));
    let over = DeploymentError::Join { f: f + 1, most };
    assert_eq!(check_fan_in(&join, f + 1), Err(over.clone()));
    let sizes = tree::Sizes {
        threads: 1,
        w1: 1,
        w: 1,
        h: 1,
        e: 1,
        o_k: 1,
        p: 1,
        r_l: vec![1],
        r_j: vec![1],
        d: 1,
    };
    let begun = Instant::now();
    let refused = tree::Deployment::new(&pairs, 32, f + 1, sizes).map(|_| ());
    assert_eq!(refused, Err(over));
    eprintln!(
        "the standard join holds F ≤ {most}; F = {} refused in {:.1} s",
        f + 1,
        begun.elapsed().as_secs_f64()
    );
}

/// **The standard pairs' tables fit at `K = 32`**: the leaf's over every
/// standard pair, and the join's with a base header at every family count
/// from the window families to all of them (`docs/spec/orchestration.md`
/// §1.3, `docs/spec/recursion.md` §6.4).
#[test]
fn the_standard_tables_fit_at_k_32() {
    let pairs = recursion::classes::standard_pairs();
    let begun = Instant::now();
    let (leaf, join) = tables(&pairs, 32).unwrap_or_else(|e| panic!("the tables: {e}"));
    let took = begun.elapsed().as_secs_f64();
    let leaf_rows = below(&leaf, LEAF_CLASS).unwrap_or_else(|e| panic!("{e}"));
    let join_rows = below(&join, JOIN_CLASS).unwrap_or_else(|e| panic!("{e}"));
    eprintln!(
        "the standard tables ({} pairs) at K = 32 in {took:.1} s: the leaf {} programs, {:?}; \
         the join {} programs, {:?}",
        pairs.len(),
        leaf.programs().count(),
        leaf_rows.named(),
        join.programs().count(),
        join_rows.named(),
    );
}

/// **The standard deployment builds** (dev box): at `K = 32` and `F = 3`,
/// each class's image derived at `N22` and its identity committed, the two
/// distinct and the admitted list the leaf's then the join's; then each
/// class's node setup, whose key's identity is the deployment's
/// (`docs/spec/orchestration.md` §1.5, §2.1). The build's time is printed;
/// its peak memory is the gate's `/usr/bin/time -v` (`docs/tools.md` §10).
#[test]
#[ignore = "derives N22's two images and commits their setups: the dev server, --release --test-threads=1"]
fn the_standard_deployment_builds() {
    let pairs = recursion::classes::standard_pairs();
    let (k, f) = (32, 3);
    let measured = tree::Measured {
        threads: 1,
        w1: 1,
        w: 1,
        h: 1,
        e: 1,
        d: 1,
        leaf_extra: 0,
        r_j: vec![1],
    };
    let sizes = tree::Sizes::derive(&pairs, k, LEAF_CLASS, &measured)
        .unwrap_or_else(|e| panic!("the sizes: {e}"));
    let begun = Instant::now();
    let d = tree::Deployment::new(&pairs, k, f, sizes)
        .unwrap_or_else(|e| panic!("the deployment: {e}"));
    let built = begun.elapsed().as_secs_f64();
    assert_ne!(d.leaf.identity, d.join.identity);
    assert_eq!(d.admitted(), vec![d.leaf.identity, d.join.identity]);
    let nodes = tree::NodeSetup::new(&d).unwrap_or_else(|e| panic!("the node setups: {e}"));
    assert_eq!(nodes.leaf.identity(), d.leaf.identity);
    assert_eq!(nodes.join.identity(), d.join.identity);
    eprintln!(
        "the standard deployment at K = {k}, F = {f}: built in {built:.1} s, both node setups by \
         {:.1} s",
        begun.elapsed().as_secs_f64()
    );
}
