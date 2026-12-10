//! The K-shard leaf in RX against its native run (`docs/spec/recursion.md`
//! §6.6 item 2): a leaf's programs run by the emulator over the plan's
//! advice, held to the native back end.
//!
//! - **Value for value.** In every slot the RX call stores what its program
//!   stores natively, and nothing else: `START` the plan's frames and `Σ_0`,
//!   a phase call `Σ′ = seal(LEDGER, R′)` at `LEDGER_OUT`, a `FLIP` that `Σ′`
//!   at `LEDGER_IN`, `FINISH` the journal window; every slot reads the frame
//!   the plan laid; and the journal the executor returns is the native run's.
//!   Every program kind the native run calls is compared.
//! - **Refusal for refusal.** The advice altered at one call, as a prover
//!   lying in it would alter it (`native::run_watched`), the RX run refuses
//!   at the slot of the call the native run refuses at, or both accept with
//!   the same values: the first and last lane of each program variant's
//!   first call.
//! - **`host::check`.** The leaf's execution over the plan's advice passes
//!   the circuit check, every shard held to its circuit, committing nothing.
//!
//! A leaf takes a batch's handoff, which only a proved block gives, and an
//! application block's execution families are `2^20` at the least: so the
//! leaf's run is the heavy suite's, `#[ignore]`d for the dev server. The
//! light suite holds the driver's slots and the leaf's image at its class.
//! The harness is `tests/rx/mod.rs`, which `tests/join_rx.rs` shares.

#[path = "../../prover/tests/common/mod.rs"]
mod common;
mod rx;

use rx::*;

/// **Each slot's call is the `ecall` at its own pc**, in every class's
/// driver, and the driver's exit is no slot's.
#[test]
fn each_slots_call_is_the_ecall_at_its_own_pc() {
    const ECALL: u32 = 0x0000_0073;
    for class in Class::ALL {
        let k = class.slots();
        let code = image::driver(class.layout().frames, k);
        let ecalls: Vec<u32> = code
            .iter()
            .enumerate()
            .filter(|&(_, &w)| w == ECALL)
            .map(|(i, _)| RAM_ORIGIN + 4 * i as u32)
            .collect();
        assert_eq!(ecalls.len() as u32, k + 1, "a call a slot, then the exit");
        for (s, &pc) in ecalls[..k as usize].iter().enumerate() {
            assert_eq!(slot_of(pc), Some(s as u32), "{}: slot {s}", class.name());
        }
        assert_eq!(slot_of(ecalls[k as usize]), None, "the exit");
    }
}

/// **The leaf's image loads and derives at its class's heights**: `N22`'s
/// leaf over the standard pairs at `K = 8`, its table emitted, its image
/// loaded and decoded as the tracer takes it, `START` and `FINISH` in the
/// first and last slots' reach.
#[test]
fn the_leafs_image_loads_and_derives_at_its_class() {
    let leaf =
        Leaf::new(Class::N22, &standard_pairs(), 8).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let t = table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    let vm = Vm::of(t);
    assert_eq!(vm.table.class, Class::N22);
    for name in [names::START, names::FINISH, names::FLIP] {
        assert!(vm.table.get(name).is_some(), "{name}");
    }
    assert!(vm.slots() >= 3, "START, a call and FINISH");
}

// ---------------------------------------------------------------------------
// The heavy suite: a proved block's batch as a leaf takes it
// ---------------------------------------------------------------------------

fn public_io_advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **A leaf's RX run is its native run** (§6.6 item 2): `guests/public-io`'s
/// block proved at `K = 4`, its first batch's handoff, the leaf of `N22`
/// over the block's config pairs at that `K`.
///
/// - Value for value: RX accepts the honest run, every slot storing what it
///   stores natively and the journal the native one, and every program kind
///   the native run calls is compared.
/// - Refusal for refusal: a lie at the first and last lane of each program
///   variant's first call, natively and in RX, refused at the same slot or
///   accepted by both; at least one refused.
/// - `host::check`: the honest execution passes the circuit check, every
///   shard held to its circuit, its journal the native one.
#[test]
#[ignore = "proves guests/public-io's block (a 2^20 statement) and runs N22's leaf in RX: the dev server, --release --test-threads=1"]
fn a_leafs_rx_run_is_its_native_run() {
    const K: u32 = 4;
    let setup = common::public_io_setup();
    let block = common::streamed_k(&setup, &common::public_io_io(&public_io_advice()), K);
    let vk = &setup.vk;
    let pairs: Vec<(u32, u32)> = vk.config.families.clone();
    let leaf =
        Leaf::new(Class::N22, &pairs, K as usize).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let vm = Vm::of(table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}")));
    let input = leaf_input();
    let items = [Item::Batch(
        LeafBatch::of_block(vk, &block, 0, K).expect("batch 0's handoff"),
    )];

    // Value for value, every kind the run calls compared.
    let (verdict, kinds, plan) = differential(&vm, &input, &items, &[], None, true);
    assert_eq!(verdict, Verdict::Accepted, "the honest leaf");
    let plan = plan.expect("an accepted run's plan");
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
            let (verdict, _, _) = differential(&vm, &input, &items, &[], Some((i, lane)), false);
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
    .unwrap_or_else(|e| panic!("the leaf's execution: {e}"));
    assert_eq!(report.journal, plan.run.journal.to_bytes(), "the journal");
    println!(
        "{}: {} cycles, {} shards checked",
        class.name(),
        report.cycles,
        report.shards
    );
}
