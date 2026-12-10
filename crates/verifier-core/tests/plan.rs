//! The planner over the menu (`docs/spec/pcs.md` §5): every registered shape
//! alone, every supported family at its standard height as one batch, and
//! batches of `K` shards — of every menu shape, and of the menu's largest
//! together — plan, every view within the setup a key carries; `K`'s room
//! under the planner's own limit (`docs/spec/proof.md` §5.1); every fold's
//! successor is aligned (§4, R10), and the tail after the root is one a root
//! successor's class.

#[path = "../../pcs-verify/tests/common/mod.rs"]
mod common;

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::time::Instant;

use common::check_aligned;
use constants::family;
use constants::K;
use constraints::family_circuit;
use pcs_verify::params::{Level, Terminal};
use pcs_verify::relation::Layout;
use pcs_verify::{setup_need, Schedule, Shape, SETUP_LEN};
use verifier_core::opening_shape;

/// The most shards an opening batch holds (`docs/spec/proof.md` §5.1).
const BATCH: usize = K as usize;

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

/// Whether a table plans `shapes` with every view in the setup.
fn plans(shapes: &[Shape]) -> bool {
    Schedule::new(shapes).is_some_and(|s| setup_need(&s) <= SETUP_LEN)
}

/// Every menu shape opened alone plans within the setup, and its one group
/// is its root level.
#[test]
fn every_menu_shape_alone_plans_as_its_root() {
    for (f, vars, shape) in menu() {
        let root = shape.root().expect("a menu shape has a root level");
        assert!(
            plans(std::slice::from_ref(&shape)),
            "family {f} at 2^{vars}"
        );
        let s = Schedule::new(&[shape]).unwrap();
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

/// Every menu shape alone has an aligned successor at every fold, and any two
/// of one root class one tail (R10): the tails a node verifies are as few as
/// the classes.
#[test]
fn every_menu_successor_is_aligned_and_its_tail_its_class() {
    let mut tails: BTreeMap<usize, (Vec<Level>, Terminal)> = BTreeMap::new();
    for (f, vars, shape) in menu() {
        let s = Schedule::new(std::slice::from_ref(&shape)).unwrap();
        aligned(&s);
        let class = Layout::new(&s.parts(0)).class();
        let tail = (s.levels.clone(), s.terminal.clone());
        let first = tails.entry(class).or_insert_with(|| tail.clone());
        assert_eq!(*first, tail, "family {f} at 2^{vars}: one class, one tail");
    }
    println!(
        "{} root classes on the menu: {:?}",
        tails.len(),
        tails.keys()
    );
}

/// One shard of every supported application family at its standard height
/// (`docs/spec/circuits.md` §1.1, `family::DEFAULT_HEIGHTS`; every family
/// neither retired nor `RX`'s, which have no standard height) opens as one
/// batch, within the setup, every fold's successor aligned.
#[test]
fn every_standard_family_plans_as_one_batch() {
    let shapes: Vec<Shape> = (0..family::COUNT)
        .filter(|f| !family::RETIRED.contains(f) && *f < family::RX_IO)
        .map(|f| shape_of(f, family::DEFAULT_HEIGHTS[f as usize].trailing_zeros()))
        .collect();
    assert!(!shapes.is_empty());
    assert!(plans(&shapes));
    let s = Schedule::new(&shapes).unwrap();
    aligned(&s);
    let root = Layout::new(&s.parts(0));
    println!(
        "root successor {} of class 2^{}, folds {}",
        root.len,
        root.vars(),
        s.folds()
    );
}

/// The batch bound: `K` shards of every menu shape, of the menu's largest
/// shapes together, and of every family at its tallest height, plan within
/// the setup. A case that does not is reported with the most shards of it
/// that do.
#[test]
fn a_batch_of_k_shards_plans() {
    let menu = menu();
    let mut cases: Vec<(String, Vec<Shape>)> = menu
        .iter()
        .map(|(f, vars, s)| (format!("family {f} at 2^{vars}"), vec![s.clone(); BATCH]))
        .collect();
    let mut by_size: Vec<&Shape> = menu.iter().map(|(.., s)| s).collect();
    by_size.sort_by_key(|&s| (Reverse(entries(s)), s));
    by_size.dedup();
    let largest: Vec<Shape> = by_size.into_iter().take(BATCH).cloned().collect();
    cases.push(("the menu's largest shapes".into(), largest));
    let tallest: Vec<Shape> = (0..family::COUNT)
        .filter_map(|f| menu.iter().rev().find(|(g, ..)| *g == f))
        .map(|(.., s)| s.clone())
        .cycle()
        .take(BATCH)
        .collect();
    cases.push(("every family at its tallest height".into(), tallest));

    let mut short = Vec::new();
    for (name, shapes) in &cases {
        let start = Instant::now();
        let s = Schedule::new(shapes);
        let took = start.elapsed().as_secs_f64();
        match s.filter(|s| setup_need(s) <= SETUP_LEN) {
            Some(s) => println!(
                "{name}: {} groups, folds {}, level 1 input (the root class) {}, setup {}, planned in {took:.3}s",
                s.groups.len(),
                s.folds(),
                s.levels.first().map_or(0, |l| l.input_len),
                setup_need(&s),
            ),
            None => {
                let most = (1..shapes.len())
                    .rev()
                    .find(|&n| plans(&shapes[..n]))
                    .unwrap_or(0);
                short.push(format!("{name}: plans at most {most} shards"));
            }
        }
    }
    assert!(
        short.is_empty(),
        "batches of {BATCH} shards that do not plan:\n{}",
        short.join("\n")
    );
}

/// **`K` leaves the planner room** (`docs/spec/proof.md` §5.1). The planner
/// plans a batch only while the terminal it weighs at the root successor's
/// class has a rank: `η² = 64·‖c‖₁²·S_max` within the rank table's last
/// Euclidean row, `⌈log2 η²⌉ = 66`, about 8.9·10^10 entries, so a class of at
/// most `2^36` (R10 plans the tail from the class). Sixteen times `K` shards
/// of every menu shape still plan. Thirty-two times `K` of the menu's
/// costliest shard, the one with the most entries, do not, so the limit is
/// real and `K` is what keeps a batch under it.
#[test]
fn k_leaves_the_planner_room() {
    let menu = menu();
    let room = 16 * BATCH;
    let mut short = Vec::new();
    for (f, vars, shape) in &menu {
        if !plans(&vec![shape.clone(); room]) {
            short.push(format!("{room} shards of family {f} at 2^{vars}"));
        }
    }
    assert!(
        short.is_empty(),
        "batches past K, {BATCH}, that do not plan:\n{}",
        short.join("\n")
    );

    let costliest = menu
        .iter()
        .map(|(.., s)| s)
        .max_by_key(|&s| (entries(s), Reverse(s)))
        .expect("a menu");
    let one =
        Schedule::new(std::slice::from_ref(costliest)).expect("the costliest shape plans alone");
    let alone = Layout::new(&one.parts(0)).len;
    assert!(
        Schedule::new(&vec![costliest.clone(); 32 * BATCH]).is_none(),
        "32 times {BATCH} of the costliest shape, {alone} root-successor \
         entries alone, plan: the planner's limit has moved"
    );
}
