//! What a node costs (`docs/spec/orchestration.md` §1.4): a run's cost is
//! what its plan lays out, and grows with its calls while its price stays
//! its class's, past the class's limits as the plan refuses them; each
//! class's price over its statement, and, recorded at the first run, the
//! three prices beside the design's §8.2. Ignored, with the proving suites:
//! the cost grows with the items of a proved block, and the reference leaf
//! fits `N20` and not a universal `N18`.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::path::Path;

use field::{Fp, Fp2};
use pcs_verify::params::GROUPING;
use pcs_verify::SetupClaim;
use prover::BatchCut;
use recursion::class::{Class, Menu, Rows};
use recursion::cost::{
    cost, cost_of, Cost, Price, COMMIT_CPU_US, GKR_CELLS_PER_CPU_S, OPEN_CPU_US,
};
use recursion::native::{Call, Item, Run};
use recursion::plan::{lay, plan, PlanError};
use recursion::programs::frame::Record;
use recursion::programs::opening::Root;
use recursion::table::{self, names, Table};
use verifier_core::{
    BlockProof, NodeInput, NodeJournal, NodeLists, Profile, ProgramIdentity, VerifyingKey,
    ZERO_DIGEST,
};

/// `class`'s table at the reference deployment's menu.
fn reference(class: Class) -> Table {
    table::table(class, &Menu::reference(class))
        .unwrap_or_else(|e| panic!("{}'s table: {e}", class.name()))
}

/// A leaf's input: layer 1, admitting one identity no base block has.
fn leaf_input() -> NodeInput {
    NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity([Fp::from_u64(7); 8])],
    }
}

/// Every RX family's rows together.
fn total(rows: &Rows) -> u64 {
    rows.named().iter().map(|&(_, n)| n).sum()
}

/// `b` costs more than `a`: no family's rows fewer and some more, more
/// calls and more advice, at one class's price and table.
fn grows(a: &Cost, b: &Cost, what: &str) {
    for ((family, x), (_, y)) in a.rows.named().into_iter().zip(b.rows.named()) {
        assert!(x <= y, "{what}: {family} from {x} rows to {y}");
    }
    assert!(total(&a.rows) < total(&b.rows), "{what}: the rows grow");
    assert!(a.calls < b.calls, "{what}: the calls grow");
    assert!(a.advice < b.advice, "{what}: the advice grows");
    assert_eq!(
        (a.class, a.price, a.table),
        (b.class, b.price, b.table),
        "{what}: the class's price and table, whatever the items"
    );
}

// -- synthetic runs ------------------------------------------------------------------

fn journal() -> NodeJournal {
    NodeJournal {
        fam: ZERO_DIGEST,
        layer: 1,
        setup: SetupClaim {
            rho: [Fp2::ZERO; pcs_verify::SETUP_VARS],
            s: Fp2::ZERO,
        },
        nblocks: 0,
        blocks: ZERO_DIGEST,
        nsegs: 0,
        segs: ZERO_DIGEST,
    }
}

/// `n` phase calls, each `(program, lanes of data)`, from four of the
/// table's programs in turn.
fn phases(n: usize) -> Vec<(String, usize)> {
    let cycle: [(String, usize); 4] = [
        (names::BATCH_BEGIN.into(), 33 + 30),
        (names::shard_end(6), 33 + 95 + 16),
        (names::merge(true).into(), 33 + 95 + 46 + 36),
        (names::close(0), 33 + 82 + 36),
    ];
    (0..n).map(|j| cycle[j % cycle.len()].clone()).collect()
}

/// A run of `phases` as the native run records one: `START`, each phase
/// call then its `FLIP`, `FINISH`.
fn synthetic(phases: &[(String, usize)]) -> Run {
    let record = Record::from_lanes(&[Fp::ZERO; Record::<Fp>::LANES]);
    let call = |program: &str, data: Vec<Fp>| Call {
        program: program.into(),
        data,
        record,
    };
    let mut calls = vec![call(names::START, Vec::new())];
    for (j, (name, lanes)) in phases.iter().enumerate() {
        let data = (0..*lanes)
            .map(|i| Fp::from_u64((1000 * j + i + 1) as u64))
            .collect();
        calls.push(call(name, data));
        calls.push(call(names::FLIP, Vec::new()));
    }
    calls.push(call(names::FINISH, vec![Fp::from_u64(7); 115]));
    Run {
        journal: journal(),
        lists: NodeLists::default(),
        calls,
    }
}

/// **A run's cost is what its plan lays out** (`docs/spec/orchestration.md`
/// §1.4): the plan's rows, every slot's frame row among `RX_IO`'s; the
/// advice's bytes; a call a phase and its `FLIP`; the table's rows and the
/// class's price; within the class, nothing passed.
#[test]
fn a_runs_cost_is_what_its_plan_lays_out() {
    let t = reference(Class::N18);
    for n in [0, 1, 4, 9] {
        let run = synthetic(&phases(n));
        let p = lay(&t, run.clone()).unwrap_or_else(|e| panic!("{n} phases: {e:?}"));
        let c = cost_of(&t, &run).unwrap_or_else(|e| panic!("{n} phases: {e:?}"));
        assert_eq!(c.class, Class::N18);
        assert_eq!(c.rows, p.rows, "{n} phases: the plan's rows");
        assert_eq!(c.advice, p.advice.len() as u64, "{n} phases: its advice");
        assert_eq!(c.calls, 2 * n as u64, "{n} phases: a call and a FLIP each");
        let run_slots = p.frames.iter().filter(|f| f.program.is_some()).count();
        assert_eq!(c.calls, run_slots as u64, "{n} phases: the slots that run");
        assert!(
            c.rows.io >= u64::from(Class::N18.slots()),
            "a frame row a slot"
        );
        assert_eq!(c.perms(), c.rows.rounds / 16);
        assert_eq!(c.table, t.rows());
        assert_eq!(c.price, Price::of(Class::N18));
        assert_eq!(c.over(), None, "{n} phases fit N18");
        assert!(c.fits());
    }
    // A call whose program the table lacks: N18 closes no block from
    // segments.
    let off = cost_of(&t, &synthetic(&[(names::close(1), 33)]));
    assert_eq!(off.err(), Some(PlanError::NoProgram(names::close(1))));
}

/// **The cost grows with the calls**, at the class's one price; past the
/// prover slots it is still counted, and `Cost::over` is the plan's refusal.
#[test]
fn the_cost_grows_with_the_calls() {
    let t = reference(Class::N18);
    let costs: Vec<Cost> = (0..=8)
        .map(|n| cost_of(&t, &synthetic(&phases(n))).expect("a cost"))
        .collect();
    for (n, pair) in costs.windows(2).enumerate() {
        grows(&pair[0], &pair[1], &format!("{n} to {} phases", n + 1));
    }
    let slots = Class::N18.slots() as usize - 2;
    let many = synthetic(&phases(slots / 2 + 1));
    let c = cost_of(&t, &many).expect("counted past the slots");
    grows(&costs[8], &c, "past the slots");
    let refused = lay(&t, many).err();
    assert!(
        matches!(
            refused,
            Some(PlanError::Capacity {
                what: "prover slots",
                ..
            })
        ),
        "{refused:?}"
    );
    assert_eq!(c.over(), refused, "the plan's refusal");
    assert!(!c.fits());
}

// -- the price -----------------------------------------------------------------------

/// **Each class's price is its statement's** (`docs/spec/orchestration.md`
/// §1.4): its committed entries every position's kind's columns times its
/// rows, its cells those and its gate lists', its successor at least its root
/// fold's; its CPU-seconds the design's §8.1 constants over them; and each
/// larger class's more of each.
#[test]
fn each_class_prices_its_statement() {
    let prices: Vec<Price> = Class::ALL.iter().map(|&c| Price::of(c)).collect();
    let near = |a: f64, b: f64| (a - b).abs() <= 1e-9 * b.abs().max(1.0);
    for (&class, p) in Class::ALL.iter().zip(&prices) {
        let name = class.name();
        assert_eq!(Price::of(class), *p, "{name}: one price");
        let kinds = class.shape().expect("its node shape");
        let committed: u64 = kinds.iter().map(|k| (k.width() as u64) << k.num_vars).sum();
        assert_eq!(p.committed, committed, "{name}: its kinds' columns");
        assert!(p.cells > p.committed, "{name}: and its gate lists'");
        let root = Root::new(&kinds, GROUPING).expect("a table plans the node shape");
        let root = root.plan.layout.len as u64;
        assert!(root > 0 && p.successor >= root, "{name}: every fold's");
        assert!(near(p.gkr(), p.cells as f64 / GKR_CELLS_PER_CPU_S));
        assert!(near(
            p.commitment(),
            p.committed as f64 * COMMIT_CPU_US / 1e6
        ));
        assert!(near(p.opening(), p.successor as f64 * OPEN_CPU_US / 1e6));
        assert!(near(p.cpu(), p.gkr() + p.commitment() + p.opening()));
    }
    for (pair, classes) in prices.windows(2).zip(Class::ALL.windows(2)) {
        let (a, b) = (&pair[0], &pair[1]);
        let what = format!("{} to {}", classes[0].name(), classes[1].name());
        assert!(a.cells < b.cells, "{what}: cells");
        assert!(a.committed < b.committed, "{what}: committed entries");
        assert!(a.successor < b.successor, "{what}: successor entries");
    }
}

/// Each class's price, `(class, cells, committed, successor)`, to record at
/// the first run.
const RECORDED: [(Class, u64, u64, u64); 3] = [
    (Class::N18, 0, 0, 0),
    (Class::N20, 0, 0, 0),
    (Class::N22, 0, 0, 0),
];

/// **The three prices, recorded**, beside the design's §8.2 for `N20` (0.35
/// billion cells, 82 million successor entries, 151 CPU-s) and
/// orchestration.md §1.4's estimate at the classes' heights (0.7 billion
/// cells, 0.3 billion committed entries, about 100 million successor
/// entries, about 260 CPU-s).
#[test]
#[ignore = "record at the first dev-server run"]
fn each_class_price_is_recorded() {
    for (class, cells, committed, successor) in RECORDED {
        let p = Price::of(class);
        println!(
            "{}: {} cells, {} committed entries, {} successor entries; GKR {:.1}, \
             commitment {:.1}, opening {:.1}: {:.1} CPU-s",
            class.name(),
            p.cells,
            p.committed,
            p.successor,
            p.gkr(),
            p.commitment(),
            p.opening(),
            p.cpu()
        );
        assert_eq!(
            (p.cells, p.committed, p.successor),
            (cells, committed, successor),
            "{}: its price as recorded",
            class.name()
        );
    }
}

// -- proved items --------------------------------------------------------------------

/// `guests/public-io`'s advice, as `tests/node.rs` proves it.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **The cost grows with the items** (`docs/spec/orchestration.md` §1.4): a
/// leaf of one, two and three public-io blocks, each one batch under its
/// statement's shape, at `N20` with that profile on its menu: each block more
/// rows, calls and advice, at one price; where the class holds them, the
/// plan's rows and advice.
#[test]
#[ignore = "a 2^20 statement; run with --include-ignored --test-threads=1"]
fn the_cost_grows_with_the_items() {
    let setup = common::public_io_setup();
    let io = common::public_io_io(&advice());
    let shape = common::statement_kinds(&setup, &io);
    let cut = BatchCut::for_leaf(vec![shape.clone()], BatchCut::DEFAULT);
    let block = common::streamed_cut(&setup, &io, cut);
    let vk = &setup.vk;
    let profile = Profile::of(&vk.config, &block.statement.shard_counts);
    assert_eq!(
        profile.shape().as_ref(),
        Some(&shape),
        "its profile's shape"
    );
    let t = table::table(Class::N20, &Menu::new(&[Class::N20], &[profile]))
        .unwrap_or_else(|e| panic!("N20's table: {e}"));
    let input = leaf_input();
    let mut costs: Vec<Cost> = Vec::new();
    for n in 1..=3 {
        let items = vec![Item::Block { vk, block: &block }; n];
        let c = cost(&t, &input, &items).unwrap_or_else(|e| panic!("{n} blocks: {e:?}"));
        if let Ok(p) = plan(&t, &input, &items) {
            assert_eq!(c.rows, p.rows, "{n} blocks: the plan's rows");
            assert_eq!(c.advice, p.advice.len() as u64, "{n} blocks: its advice");
            assert!(c.fits());
        }
        println!(
            "{n} blocks: {:?}, {} permutations, {} calls, {} advice bytes, over {:?}",
            c.rows,
            c.perms(),
            c.calls,
            c.advice,
            c.over()
        );
        costs.push(c);
    }
    for (n, pair) in costs.windows(2).enumerate() {
        grows(
            &pair[0],
            &pair[1],
            &format!("{} to {} blocks", n + 1, n + 2),
        );
    }
}

/// The reference block proved for recursion, one batch under the reference
/// shape (`docs/spec/orchestration.md` §1.2), and its key: the dev server's
/// proof archive, `<directory>/<stem>` in `APOGEE_REFERENCE_LEAF`
/// (`verifier::proof_archive`), proved under
/// `BatchCut::for_leaf([the reference shape], machine)`: what
/// `tests/leaf.rs`'s `the_reference_block_proved_for_recursion_is_archived`
/// writes.
fn reference_leaf() -> (VerifyingKey, BlockProof) {
    let path = std::env::var("APOGEE_REFERENCE_LEAF")
        .expect("APOGEE_REFERENCE_LEAF names the reference block's archive, proved for recursion");
    let path = Path::new(&path);
    let dir = path
        .parent()
        .expect("APOGEE_REFERENCE_LEAF is <directory>/<stem>");
    let stem = path
        .file_name()
        .and_then(|s| s.to_str())
        .expect("APOGEE_REFERENCE_LEAF is <directory>/<stem>");
    let (vk, _, public, block) =
        verifier::proof_archive::read_proof(dir, stem).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(&public, block.statement(), "the archive's statement");
    (vk, block)
}

fn report(what: &str, c: &Cost) {
    println!(
        "{what}: rows {:?} ({} permutations), {} calls, {} advice bytes; table {:?}; \
         price {:.1} CPU-s; over {:?}",
        c.rows,
        c.perms(),
        c.calls,
        c.advice,
        c.table,
        c.cpu(),
        c.over()
    );
}

/// **The reference leaf fits `N20` and not a universal `N18`**
/// (`docs/spec/orchestration.md` §1.2, §1.4): the reference block, one batch
/// under its shape, verified whole by one leaf, is within every limit of
/// `N20` at the reference deployment's menu, its cost the plan's; at `N18`
/// with the reference profile on its menu, either no table is emitted or
/// some limit is passed.
#[test]
#[ignore = "record at the first dev-server run"]
fn the_reference_leaf_fits_n20_and_not_a_universal_n18() {
    let (vk, block) = reference_leaf();
    let shape = Profile::reference().shape().expect("the reference shape");
    assert_eq!(block.openings.len(), 1, "one batch");
    assert_eq!(
        block.openings[0].shape.as_ref().map(|s| &s.kinds),
        Some(&shape),
        "under the reference shape"
    );
    let items = [Item::Block {
        vk: &vk,
        block: &block,
    }];
    let input = leaf_input();

    let n20 = reference(Class::N20);
    let c = cost(&n20, &input, &items).unwrap_or_else(|e| panic!("N20: {e:?}"));
    report("N20", &c);
    assert_eq!(c.over(), None, "the reference leaf fits N20");
    let p = plan(&n20, &input, &items).unwrap_or_else(|e| panic!("N20's plan: {e:?}"));
    assert_eq!(c.rows, p.rows, "the plan's rows");

    let universal = Menu::new(&[Class::N18], &[Profile::reference()]);
    match table::table(Class::N18, &universal) {
        Err(e) => println!("a universal N18 has no table: {e}"),
        Ok(n18) => {
            let c = cost(&n18, &input, &items).unwrap_or_else(|e| panic!("N18: {e:?}"));
            report("a universal N18", &c);
            assert!(!c.fits(), "the reference leaf does not fit a universal N18");
        }
    }
}
