//! The K-shard join in RX against its native run (`docs/spec/recursion.md`
//! §6.6 item 2), over the harness [`super`] shares with [`super::leaf`].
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

use super::*;
use crate::programs::frame::{BASE, NODE};
use crate::table::join_table;
use crate::{prove_leaf, NodeSetup};
use verifier_core::ClosingInputs;

/// The join's table over the application `pairs` (`docs/spec/recursion.md`
/// §6.4), as `prove_final` builds it over the standard pairs: the batch
/// programs over the node statement's pairs at the class's shard count, the
/// closing programs over `pairs`, and a header for a base block at every
/// family count a config of `pairs` can have, from the five window families
/// to all of them, and for the node config.
fn join_of(pairs: &[(u32, u32)]) -> Table {
    let node_k = class::shape().expect("the node shape").len();
    let nodes =
        Leaf::new(&class::config(), node_k).unwrap_or_else(|e| panic!("the node leaf: {e}"));
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class::config().len()));
    join_table(&nodes, pairs, &configs).unwrap_or_else(|e| panic!("the join's table: {e}"))
}

/// **The join's image loads and derives at the class's heights**: the join
/// over the standard pairs, its table emitted, its image loaded and decoded
/// as the tracer takes it, its fixed programs, `KEY` and both `CLOSE`s in it.
#[test]
fn the_joins_image_loads_and_derives_at_its_class() {
    let vm = Vm::of(join_of(&standard_pairs()));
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
/// block proved in the runs of `K`, one batch, a leaf of `N22` proved over
/// it, and the join of `N22` over that leaf, closing the block it
/// completes.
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
    use constants::K;
    let setup = common::public_io_setup();
    let block = common::streamed(&setup, &common::public_io_io(&public_io_advice()));
    let vk = &setup.vk;
    let pairs: Vec<(u32, u32)> = vk.config.families.clone();

    // The leaf, set up; the join's image and identity.
    let leaf = Leaf::new(&pairs, K as usize).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let leaf_node = NodeSetup::new(table::table(&leaf).unwrap_or_else(|e| panic!("{e}")))
        .unwrap_or_else(|e| panic!("the leaf's image: {e}"));
    let vm = Vm::of(join_of(&pairs));
    let join_identity = program::program_identity(&vm.loaded, &vm.tables, &vm.config)
        .unwrap_or_else(|e| panic!("the join's identity: {e}"));
    let admitted = vec![leaf_node.identity(), join_identity];

    // A leaf a batch, each proved and verified at layer 1.
    let mut leaves = Vec::new();
    while let Ok(batch) = LeafBatch::of_block(vk, &block, leaves.len()) {
        let proof = prove_leaf(&leaf_node, &admitted, &[Item::Batch(batch)], 1)
            .unwrap_or_else(|e| panic!("leaf {}: {e}", leaves.len()));
        leaves.push(proof);
    }
    assert_eq!(leaves.len(), 1, "a block of K shards or fewer, one batch");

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
    assert_eq!(
        plan.run.journal.as_ref().unwrap().nblocks,
        1,
        "the join closed the block"
    );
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
    let node = NodeSetup::new(vm.table).unwrap_or_else(|e| panic!("the image registers: {e:?}"));
    let report = host::check(
        &node.setup,
        &io(&input, &plan.advice),
        host::DEFAULT_MAX_IN_FLIGHT,
        4 * u64::from(class::SLOTS),
    )
    .unwrap_or_else(|e| panic!("the join's execution: {e}"));
    assert_eq!(
        report.journal,
        plan.run.journal.as_ref().unwrap().to_bytes(),
        "the journal"
    );
    println!(
        "{} leaves, {} cycles, {} shards checked",
        leaves.len(),
        report.cycles,
        report.shards
    );
}
