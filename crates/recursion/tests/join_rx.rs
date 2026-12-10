//! The K-shard join in RX against its native run (`docs/spec/recursion.md`
//! §6.6 item 2), over the harness `tests/rx/mod.rs` shares with
//! `tests/leaf_rx.rs`.
//!
//! - **Value for value.** In every slot the RX call stores what its program
//!   stores natively, and nothing else, and the journal the executor returns
//!   is the native run's. Every program kind the native run calls is
//!   compared: each child's batch over its node statement, the takeover
//!   (`CLOSE(0, NODE)`, `TAKE`, its lists), the closing of the block its
//!   children complete (`OPEN(1, BASE)`'s header, `IDENTITY`, `ADMIT`,
//!   `KEY`, `GLOBAL`, `BOUNDARY`, `CLOSE(1, BASE)`) and `PASS`.
//! - **Refusal for refusal.** The advice altered at one call, the RX run
//!   refuses at the slot of the call the native run refuses at, or both
//!   accept with the same values: the first and last lane of each program
//!   variant's first call.
//! - **`host::check`.** The join's execution over the plan's advice passes
//!   the circuit check, every shard held to its circuit.
//!
//! A join's children are proved leaves, so its run is the heavy suite's,
//! `#[ignore]`d for the dev server. The light suite holds the join's image at
//! its class. A join's closing natively, held to `verifier_core`'s, is
//! `tests/join.rs`'s.

#[path = "../../prover/tests/common/mod.rs"]
mod common;
mod rx;

use recursion::programs::frame::{BASE, NODE};
use recursion::table::join_table;
use recursion::{prove_leaf, NodeSetup};
use rx::*;
use verifier_core::ClosingInputs;

/// The join's table over the application `pairs` (`docs/spec/recursion.md`
/// §6.4), as `tree::tables` builds it: the batch programs over the node
/// statement's pairs at `N22` at its shard count, the closing programs over
/// `pairs`, and a header for a base block at every family count a config of
/// `pairs` can have, from the five window families to all of them, and for
/// the node config.
fn join_of(pairs: &[(u32, u32)]) -> Table {
    let class = Class::N22;
    let node_k = class.shape().expect("N22's node shape").len();
    let nodes =
        Leaf::new(class, &class.config(), node_k).unwrap_or_else(|e| panic!("the node leaf: {e}"));
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class.config().len()));
    join_table(&nodes, pairs, &configs).unwrap_or_else(|e| panic!("the join's table: {e}"))
}

/// **The join's image loads and derives at its class's heights**: `N22`'s
/// join over the standard pairs, its table emitted, its image loaded and
/// decoded as the tracer takes it, its fixed programs, `KEY` and both
/// `CLOSE`s in it.
#[test]
fn the_joins_image_loads_and_derives_at_its_class() {
    let vm = Vm::of(join_of(&standard_pairs()));
    assert_eq!(vm.table.class, Class::N22);
    for name in [
        names::START,
        names::FINISH,
        names::FLIP,
        names::KEY,
        names::close(true),
        names::close(false),
    ] {
        assert!(vm.table.get(name).is_some(), "{name}");
    }
}

fn public_io_advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **A join's RX run is its native run** (§6.6 item 2): `guests/public-io`'s
/// block proved at `K = 4`, a leaf of `N22` proved over each of its batches,
/// and the join of `N22` over those leaves, closing the block they
/// complete.
///
/// - Value for value: RX accepts the honest run, every slot storing what it
///   stores natively and the journal the native one, and every program kind
///   the native run calls is compared.
/// - Refusal for refusal: a lie at the first and last lane of each program
///   variant's first call, natively and in RX, refused at the same slot or
///   accepted by both; at least one refused.
/// - `host::check`: the honest execution passes the circuit check.
#[test]
#[ignore = "proves guests/public-io's block, sets up N22's leaf, proves a leaf a batch and runs N22's join in RX: the dev server, --release --test-threads=1"]
fn a_joins_rx_run_is_its_native_run() {
    const K: u32 = 4;
    let setup = common::public_io_setup();
    let block = common::streamed_k(&setup, &common::public_io_io(&public_io_advice()), K);
    let vk = &setup.vk;
    let pairs: Vec<(u32, u32)> = vk.config.families.clone();

    // The leaf, set up; the join's image and identity.
    let leaf =
        Leaf::new(Class::N22, &pairs, K as usize).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let leaf_node = NodeSetup::new(table::table(&leaf).unwrap_or_else(|e| panic!("{e}")))
        .unwrap_or_else(|e| panic!("N22's leaf image: {e}"));
    let vm = Vm::of(join_of(&pairs));
    let join_identity = program::program_identity(&vm.loaded, &vm.tables, &vm.config)
        .unwrap_or_else(|e| panic!("the join's identity: {e}"));
    let admitted = vec![leaf_node.identity(), join_identity];

    // A leaf a batch, each proved and verified at layer 1.
    let mut leaves = Vec::new();
    while let Ok(batch) = LeafBatch::of_block(vk, &block, leaves.len(), K) {
        let proof = prove_leaf(&leaf_node, &admitted, &[Item::Batch(batch)], 1)
            .unwrap_or_else(|e| panic!("leaf {}: {e}", leaves.len()));
        leaves.push(proof);
    }
    assert!(leaves.len() >= 2, "a block of more than K shards");

    // The join over them, closing the block from its closing inputs.
    let items: Vec<Item> = leaves
        .iter()
        .map(|p| {
            let public = p.public();
            Item::Child(Child {
                batch: LeafBatch::of_node(leaf_node.vk(), &p.block, 1)
                    .unwrap_or_else(|e| panic!("a leaf's batch: {e}")),
                closing: ClosingInputs::of(public),
                input: NodeInput::from_bytes(&public.input)
                    .unwrap_or_else(|e| panic!("a leaf's input: {e}")),
                journal: p.journal.clone(),
                segments: p.lists.segments.clone(),
            })
        })
        .collect();
    let closings = [Closing {
        vk,
        inputs: ClosingInputs::of(block.statement()),
        h_before: ZERO_DIGEST,
    }];
    let input = NodeInput {
        layer: 2,
        admitted: admitted.clone(),
    };

    // Value for value, every kind the run calls compared.
    let (verdict, kinds, plan) = differential(&vm, &input, &items, &closings, None, true);
    assert_eq!(verdict, Verdict::Accepted, "the honest join");
    let plan = plan.expect("an accepted run's plan");
    assert_eq!(plan.run.journal.nblocks, 1, "the join closed the block");
    let called: BTreeSet<&str> = plan
        .run
        .calls
        .iter()
        .map(|c| kind(&c.program))
        .filter(|k| *k != names::FLIP)
        .collect();
    for k in &called {
        assert!(
            kinds.contains_key(*k),
            "{k}: called natively, compared in RX"
        );
    }
    println!("compared value for value: {kinds:?}");

    // Refusal for refusal at each variant's first call.
    let mut refused = 0;
    let calls = &plan.run.calls;
    for (v, i) in firsts(calls) {
        let n = calls[i].data.len();
        for lane in [0, n - 1] {
            let (verdict, _, _) =
                differential(&vm, &input, &items, &closings, Some((i, lane)), false);
            println!("{v}, lane {lane}: {verdict:?}");
            refused += matches!(verdict, Verdict::Refused { .. }) as usize;
        }
    }
    assert!(refused > 0, "a lie in the advice refused somewhere");

    // The circuit check over the honest execution.
    let class = vm.table.class;
    let node = prover::ProverSetup::new(prover::Program {
        image: vm.loaded.clone(),
        tables: vm.tables.clone(),
        config: vm.config.clone(),
    })
    .unwrap_or_else(|e| panic!("{}'s image registers: {e:?}", class.name()));
    let report = host::check(
        &node,
        &io(&input, &plan.advice),
        host::DEFAULT_MAX_IN_FLIGHT,
        4 * u64::from(class.slots()),
    )
    .unwrap_or_else(|e| panic!("the join's execution: {e}"));
    assert_eq!(report.journal, plan.run.journal.to_bytes(), "the journal");
    println!(
        "{}: {} leaves, {} cycles, {} shards checked",
        class.name(),
        leaves.len(),
        report.cycles,
        report.shards
    );
}
