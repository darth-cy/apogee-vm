//! What a leaf costs (`docs/spec/orchestration.md` §1.4): a run's cost is
//! what its plan lays out, and grows with its calls while its price stays
//! its class's, past the class's limits as the plan refuses them; each
//! class's price over its statement, and, recorded at the first run, the
//! two prices. Ignored, with the proving suites: the cost grows with a
//! proved batch's shards.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use field::{Fp, Fp2};
use pcs_verify::params::GROUPING;
use pcs_verify::SetupClaim;
use recursion::class::{Class, Rows};
use recursion::classes::standard_pairs;
use recursion::cost::{
    cost, cost_of, Cost, Price, COMMIT_CPU_US, GKR_CELLS_PER_CPU_S, OPEN_CPU_US,
};
use recursion::native::{Call, Item, LeafBatch, Run};
use recursion::node::{Sink, CLAIM_LANES};
use recursion::plan::{lay, plan, PlanError};
use recursion::programs::frame::{Record, NODE_LANES};
use recursion::programs::opening::Root;
use recursion::table::{self, names, Leaf, Table};
use verifier_core::{NodeInput, NodeJournal, NodeLists, ProgramIdentity, ZERO_DIGEST};

/// The leaf's `K` here.
const K: usize = 8;

/// `N22`'s leaf table over the standard pairs at `K = 8`.
fn leaf_table() -> Table {
    let leaf =
        Leaf::new(Class::N22, &standard_pairs(), K).unwrap_or_else(|e| panic!("the leaf: {e}"));
    table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"))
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
/// calls and more advice; at one class's price, and, where `same_table`,
/// one table.
fn grows(a: &Cost, b: &Cost, what: &str, same_table: bool) {
    for ((family, x), (_, y)) in a.rows.named().into_iter().zip(b.rows.named()) {
        assert!(x <= y, "{what}: {family} from {x} rows to {y}");
    }
    assert!(total(&a.rows) < total(&b.rows), "{what}: the rows grow");
    assert!(a.calls < b.calls, "{what}: the calls grow");
    assert!(a.advice < b.advice, "{what}: the advice grows");
    assert_eq!(
        (a.class, a.price),
        (b.class, b.price),
        "{what}: the class's price"
    );
    if same_table {
        assert_eq!(a.table, b.table, "{what}: the table, whatever the calls");
    }
}

// -- synthetic runs ------------------------------------------------------------------

fn journal() -> NodeJournal {
    NodeJournal {
        layer: 1,
        fam: ZERO_DIGEST,
        setup: SetupClaim {
            rho: [Fp2::ZERO; pcs_verify::SETUP_VARS],
            s: Fp2::ZERO,
        },
        nblocks: 0,
        nsegs: 0,
        h_start: ZERO_DIGEST,
        h_end: ZERO_DIGEST,
        segs: ZERO_DIGEST,
    }
}

/// `n` phase calls, each `(program, lanes of data)`, from four of the
/// leaf's programs in turn.
fn phases(n: usize) -> Vec<(String, usize)> {
    let cycle: [(String, usize); 4] = [
        (names::batch_begin(K), 63),
        (names::shard_end(6), 144),
        (names::merge(true).into(), 210),
        (names::batch_end(Sink::Segs), 151),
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
    let finish = Record::<Fp>::LANES + NODE_LANES + CLAIM_LANES;
    calls.push(call(names::FINISH, vec![Fp::from_u64(7); finish]));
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
    let t = leaf_table();
    let class = t.class;
    for n in [0, 1, 4, 9] {
        let run = synthetic(&phases(n));
        let p = lay(&t, run.clone()).unwrap_or_else(|e| panic!("{n} phases: {e:?}"));
        let c = cost_of(&t, &run).unwrap_or_else(|e| panic!("{n} phases: {e:?}"));
        assert_eq!(c.class, class);
        assert_eq!(c.rows, p.rows, "{n} phases: the plan's rows");
        assert_eq!(c.advice, p.advice.len() as u64, "{n} phases: its advice");
        assert_eq!(c.calls, 2 * n as u64, "{n} phases: a call and a FLIP each");
        let run_slots = p.frames.iter().filter(|f| f.program.is_some()).count();
        assert_eq!(c.calls, run_slots as u64, "{n} phases: the slots that run");
        assert!(c.rows.io >= u64::from(class.slots()), "a frame row a slot");
        assert_eq!(c.perms(), c.rows.rounds / 16);
        assert_eq!(c.table, t.rows());
        assert_eq!(c.price, Price::of(class));
        assert_eq!(c.over(), None, "{n} phases fit {}", class.name());
        assert!(c.fits());
    }
    // A call whose program the leaf's table lacks: a join's CLOSE.
    let off = cost_of(&t, &synthetic(&[(names::close(false).to_string(), 33)]));
    assert_eq!(
        off.err(),
        Some(PlanError::NoProgram(names::close(false).to_string()))
    );
}

/// **The cost grows with the calls**, at the class's one price; past the
/// prover slots it is still counted, and `Cost::over` is the plan's refusal.
#[test]
fn the_cost_grows_with_the_calls() {
    let t = leaf_table();
    let costs: Vec<Cost> = (0..=8)
        .map(|n| cost_of(&t, &synthetic(&phases(n))).expect("a cost"))
        .collect();
    for (n, pair) in costs.windows(2).enumerate() {
        grows(
            &pair[0],
            &pair[1],
            &format!("{n} to {} phases", n + 1),
            true,
        );
    }
    let slots = t.class.slots() as usize - 2;
    let many = synthetic(&phases(slots / 2 + 1));
    let c = cost_of(&t, &many).expect("counted past the slots");
    grows(&costs[8], &c, "past the slots", true);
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
/// fold's; its CPU-seconds the design's constants over them; and each larger
/// class's more of each.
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

/// **The two prices**, printed at the first dev-server run to record them
/// beside `docs/spec/orchestration.md` §1.4.
#[test]
#[ignore = "record at the first dev-server run"]
fn each_class_price_is_recorded() {
    for class in Class::ALL {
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
    }
}

// -- proved items --------------------------------------------------------------------

/// `guests/public-io`'s advice, as `tests/leaf.rs` proves it.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **The cost grows with a batch's shards** (`docs/spec/orchestration.md`
/// §1.4): `guests/public-io`'s block proved at `K = 1` and at `K = 4`, the
/// leaf of each over its first batch, one shard and then four: more rows,
/// calls and advice at one price; where the class holds them, the plan's
/// rows and advice.
#[test]
#[ignore = "proves guests/public-io's block twice (a 2^20 statement): the dev server, --release --test-threads=1"]
fn the_cost_grows_with_a_batchs_shards() {
    let setup = common::public_io_setup();
    let io = common::public_io_io(&advice());
    let vk = &setup.vk;
    let pairs: Vec<(u32, u32)> = vk.config.families.clone();
    let input = leaf_input();
    let mut costs: Vec<Cost> = Vec::new();
    for k in [1u32, 4] {
        let block = common::streamed_k(&setup, &io, k);
        let leaf =
            Leaf::new(Class::N22, &pairs, k as usize).unwrap_or_else(|e| panic!("the leaf: {e}"));
        let t = table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"));
        let items = [Item::Batch(
            LeafBatch::of_block(vk, &block, 0, k).expect("batch 0's handoff"),
        )];
        let c = cost(&t, &input, &items).unwrap_or_else(|e| panic!("K {k}: {e:?}"));
        if let Ok(p) = plan(&t, &input, &items) {
            assert_eq!(c.rows, p.rows, "K {k}: the plan's rows");
            assert_eq!(c.advice, p.advice.len() as u64, "K {k}: its advice");
            assert!(c.fits());
        }
        println!(
            "K {k}: {:?}, {} permutations, {} calls, {} advice bytes, over {:?}",
            c.rows,
            c.perms(),
            c.calls,
            c.advice,
            c.over()
        );
        costs.push(c);
    }
    grows(&costs[0], &costs[1], "one shard to four", false);
}

/// **The join holds `F`** (`docs/spec/orchestration.md` §1.4): the standard
/// deployment's join — the batch programs over the node statement's pairs
/// at its shard count, the closing programs over the standard pairs, a
/// header at every base family count and at the node config's, as
/// `tree::tables` makes it — holds `fan_in` children at their most, two or
/// more, every program a child calls in its table; and one child more
/// passes a limit of the class.
#[test]
fn the_join_holds_its_fan_in_and_no_more() {
    use recursion::cost::{estimate, fan_in, worst_child};
    use recursion::programs::frame::{BASE, NODE};

    let class = Class::N22;
    let pairs = standard_pairs();
    let node_k = class.shape().expect("N22's node shape").len();
    let nodes = Leaf::new(class, &class.config(), node_k).expect("the node leaf");
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class.config().len()));
    let t = table::join_table(&nodes, &pairs, &configs).expect("the join's table");

    let most = fan_in(&t).expect("every program a child calls is in the table");
    let child = worst_child(&t).expect("a child at its most");
    let run = |f: usize| {
        let mut calls: Vec<String> = (0..f).flat_map(|_| child.iter().cloned()).collect();
        calls.push(names::PASS.into());
        estimate(&t, &calls).expect("estimated")
    };
    assert!(most >= 2, "a join holds two children at the least: {most}");
    let fits = run(most);
    assert!(fits.fits(), "F = {most} fits: {:?}", fits.over());
    let over = run(most + 1).over().expect("one child more passes a limit");
    let h = class.heights();
    eprintln!(
        "the join holds F ≤ {most}: RX_ARITH {:.1}% of 2^22, slots {}/{}, a child {} calls; \
         F = {} passes {over:?}",
        100.0 * fits.rows.arith as f64 / h.arith as f64,
        fits.calls,
        class.slots() - 2,
        child.len(),
        most + 1,
    );
}
