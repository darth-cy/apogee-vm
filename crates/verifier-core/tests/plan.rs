//! The planner over the menu (`docs/spec/pcs.md` §5): every registered shape
//! alone, the reference block as one batch, and batches of `MAX_BATCH_SHARDS`
//! shards — of every menu shape, and of the menu's largest together — plan
//! under either grouping, every view within the setup a key carries; the
//! ceiling's room under the planner's own limit (`docs/spec/proof.md` §5.1);
//! every fold's successor is aligned (§4, R10), and the tail after the root is
//! one a root successor's class.

#[path = "../../pcs-verify/tests/common/mod.rs"]
mod common;

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::time::Instant;

use common::check_aligned;
use constants::family;
use constraints::family_circuit;
use pcs_verify::params::{Level, Terminal};
use pcs_verify::relation::Layout;
use pcs_verify::{setup_need, Grouping, Schedule, Shape, SETUP_LEN};
use verifier_core::opening_shape;

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

/// The most shards an opening batch holds (`docs/spec/proof.md` §5.1).
const MAX_BATCH_SHARDS: usize = verifier_core::MAX_BATCH_SHARDS as usize;

/// Every registered family at every menu height it has a circuit for: the
/// family, the height's variables, and the shape of its shards.
fn menu() -> Vec<(u32, u32, Shape)> {
    let mut out = Vec::new();
    for f in (0..family::COUNT).filter(|f| !family::RETIRED.contains(f)) {
        for vars in family::HEIGHT_MENU.map(u32::trailing_zeros) {
            if let Some(c) = family_circuit(f, vars) {
                out.push((f, vars, opening_shape(&c.artifact)));
            }
        }
    }
    out
}

fn shape_of(f: u32, vars: u32) -> Shape {
    opening_shape(&family_circuit(f, vars).expect("a menu shape").artifact)
}

fn entries(s: &Shape) -> usize {
    s.columns.iter().sum::<usize>() << s.num_vars
}

/// Whether a table plans `shapes` under `g` with every view in the setup.
fn plans(shapes: &[Shape], g: Grouping) -> bool {
    Schedule::new(shapes, g).is_some_and(|s| setup_need(&s) <= SETUP_LEN)
}

/// Every menu shape opened alone plans within the setup under either
/// grouping, and its one group under `Grouping::Shard` is its root level.
#[test]
fn every_menu_shape_alone_plans_as_its_root() {
    for (f, vars, shape) in menu() {
        let root = shape.root().expect("a menu shape has a root level");
        for g in GROUPINGS {
            assert!(
                plans(std::slice::from_ref(&shape), g),
                "family {f} at 2^{vars}, {g:?}"
            );
        }
        let s = Schedule::new(&[shape], Grouping::Shard).unwrap();
        assert_eq!(s.groups[0].level, root, "family {f} at 2^{vars}");
    }
}

/// Every fold of `s` has an aligned successor: every local run a power of two
/// at a multiple of itself, every segment inside its class.
fn aligned(s: &Schedule) {
    for h in 0..s.folds() {
        let parts = s.parts(h);
        check_aligned(&parts, &Layout::new(&parts));
    }
}

/// Every menu shape alone, under either grouping, has an aligned successor
/// at every fold, and any two of one root class one tail (R10): the tails a
/// node verifies are as few as the classes.
#[test]
fn every_menu_successor_is_aligned_and_its_tail_its_class() {
    let mut tails: BTreeMap<usize, (Vec<Level>, Terminal)> = BTreeMap::new();
    for (f, vars, shape) in menu() {
        for g in GROUPINGS {
            let s = Schedule::new(std::slice::from_ref(&shape), g).unwrap();
            aligned(&s);
            let class = Layout::new(&s.parts(0)).class();
            let tail = (s.levels.clone(), s.terminal.clone());
            let first = tails.entry(class).or_insert_with(|| tail.clone());
            assert_eq!(
                *first, tail,
                "family {f} at 2^{vars}, {g:?}: one class, one tail"
            );
        }
    }
    println!(
        "{} root classes on the menu: {:?}",
        tails.len(),
        tails.keys()
    );
}

/// The reference block's 43 shards (the measured Amazon run of 2026-11-22)
/// open as one batch, within the setup, under either grouping, every fold's
/// successor aligned.
#[test]
fn the_reference_block_plans_as_one_batch() {
    use family as x;
    let block = [
        (x::ADD_SUB_LUI_AUIPC, 22, 1),
        (x::JUMP_BRANCH_SLT, 20, 1),
        (x::BITWISE, 20, 1),
        (x::MUL_DIV, 20, 1),
        (x::MEM_WORD, 20, 2),
        (x::MEM_SUBWORD, 20, 1),
        (x::INIT_TEARDOWN, 16, 1),
        (x::ZERO_WINDOWS, 16, 6),
        (x::PUBLIC_INPUT, 12, 1),
        (x::PUBLIC_OUTPUT, 12, 1),
        (x::ADVICE_WINDOWS, 16, 6),
        (x::POSEIDON2, 16, 1),
        (x::POSEIDON2_ROUNDS, 16, 9),
        (x::FALCON, 16, 1),
        (x::FALCON_SPLIT, 16, 1),
        (x::FALCON_PRODUCT, 16, 1),
        (x::FALCON_SAMPLE, 16, 1),
        (x::FALCON_DECODE, 16, 4),
        (x::MPT, 16, 1),
        (x::MPT_NODES, 16, 1),
        (x::MPT_ROUNDS, 16, 1),
    ];
    let shapes: Vec<Shape> = block
        .iter()
        .flat_map(|&(f, vars, count)| vec![shape_of(f, vars); count])
        .collect();
    assert_eq!(shapes.len(), 43);
    for g in GROUPINGS {
        assert!(plans(&shapes, g), "{g:?}");
        let s = Schedule::new(&shapes, g).unwrap();
        aligned(&s);
        let root = Layout::new(&s.parts(0));
        println!(
            "{g:?}: root successor {} of class 2^{}, folds {}",
            root.len,
            root.vars(),
            s.folds()
        );
    }
}

/// The batch bound: `MAX_BATCH_SHARDS` shards of every menu shape, of the
/// menu's largest shapes together, and of every family at its tallest
/// height, plan within the setup under either grouping — up to 192 groups a
/// batch under `Grouping::Commitment`. A case that does not is reported with
/// the most shards of it that do.
#[test]
fn a_batch_of_max_batch_shards_plans() {
    let menu = menu();
    let mut cases: Vec<(String, Vec<Shape>)> = menu
        .iter()
        .map(|(f, vars, s)| {
            (
                format!("family {f} at 2^{vars}"),
                vec![s.clone(); MAX_BATCH_SHARDS],
            )
        })
        .collect();
    let mut by_size: Vec<&Shape> = menu.iter().map(|(.., s)| s).collect();
    by_size.sort_by_key(|&s| (Reverse(entries(s)), s));
    by_size.dedup();
    let largest: Vec<Shape> = by_size
        .into_iter()
        .take(MAX_BATCH_SHARDS)
        .cloned()
        .collect();
    cases.push(("the menu's largest shapes".into(), largest));
    let tallest: Vec<Shape> = (0..family::COUNT)
        .filter_map(|f| menu.iter().rev().find(|(g, ..)| *g == f))
        .map(|(.., s)| s.clone())
        .cycle()
        .take(MAX_BATCH_SHARDS)
        .collect();
    cases.push(("every family at its tallest height".into(), tallest));

    let mut short = Vec::new();
    for g in GROUPINGS {
        for (name, shapes) in &cases {
            let start = Instant::now();
            let s = Schedule::new(shapes, g);
            let took = start.elapsed().as_secs_f64();
            match s.filter(|s| setup_need(s) <= SETUP_LEN) {
                Some(s) => println!(
                    "{name}, {g:?}: {} groups, folds {}, level 1 input (the root class) {}, setup {}, planned in {took:.3}s",
                    s.groups.len(),
                    s.folds(),
                    s.levels.first().map_or(0, |l| l.input_len),
                    setup_need(&s),
                ),
                None => {
                    let most = (1..shapes.len())
                        .rev()
                        .find(|&n| plans(&shapes[..n], g))
                        .unwrap_or(0);
                    short.push(format!("{name}, {g:?}: plans at most {most} shards"));
                }
            }
        }
    }
    assert!(
        short.is_empty(),
        "batches of {MAX_BATCH_SHARDS} shards that do not plan:\n{}",
        short.join("\n")
    );
}

/// **The ceiling leaves the planner room** (`docs/spec/proof.md` §5.1). The
/// planner plans a batch only while the terminal it weighs at the root
/// successor's class has a rank: `η² = 64·‖c‖₁²·S_max` within the rank
/// table's last Euclidean row, `⌈log2 η²⌉ = 66`, about 8.9·10^10 entries, so
/// a class of at most `2^36` (R10 plans the tail from the class). Twice
/// `MAX_BATCH_SHARDS` shards of every menu shape still plan under
/// `Grouping::Shard`, the protocol's, so there the ceiling is at most half of
/// what the planner takes. Under `Grouping::Commitment`, the three-group
/// path, a shard's root successor is longer, and a quarter more than
/// `MAX_BATCH_SHARDS` plan: `RX_IO` at `2^22`, the fewest, plans 322. Four
/// times as many of the menu's costliest shard, the one with the most
/// entries, do not plan under either, so the limit is real and the ceiling is
/// what keeps a batch under it.
#[test]
fn the_ceiling_leaves_the_planner_room() {
    let menu = menu();
    let mut short = Vec::new();
    for (g, room) in [
        (Grouping::Shard, 2 * MAX_BATCH_SHARDS),
        (
            Grouping::Commitment,
            MAX_BATCH_SHARDS + MAX_BATCH_SHARDS / 4,
        ),
    ] {
        for (f, vars, shape) in &menu {
            if !plans(&vec![shape.clone(); room], g) {
                short.push(format!("{room} shards of family {f} at 2^{vars}, {g:?}"));
            }
        }
    }
    assert!(
        short.is_empty(),
        "batches past the ceiling of {MAX_BATCH_SHARDS} that do not plan:\n{}",
        short.join("\n")
    );

    let costliest = menu
        .iter()
        .map(|(.., s)| s)
        .max_by_key(|&s| (entries(s), Reverse(s)))
        .expect("a menu");
    let one = Schedule::new(std::slice::from_ref(costliest), Grouping::Shard)
        .expect("the costliest shape plans alone");
    let alone = Layout::new(&one.parts(0)).len;
    for g in GROUPINGS {
        assert!(
            Schedule::new(&vec![costliest.clone(); 4 * MAX_BATCH_SHARDS], g).is_none(),
            "four times {MAX_BATCH_SHARDS} of the costliest shape, {alone} root-successor \
             entries alone, plan under {g:?}: the planner's limit has moved"
        );
    }
}
