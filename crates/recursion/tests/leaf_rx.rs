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
//! `tests/rx_vs_native.rs` keeps the node's `OPEN` and closing suites,
//! stage 4b's.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use constants::delegation::rx::COUNT;
use constants::family;
use constants::guest_memory::{PUBLIC_OUTPUT_ORIGIN, RAM_ORIGIN};
use constants::recursion::seal;
use emulator::{trace_run, EmuError, Execution, GuestIo};
use field::{Fp, Fp2};
use loader::{load_elf, ProgramImage};
use pcs_verify::SetupClaim;
use program::{decode_program, DecodedTables};
use recursion::class::Class;
use recursion::classes::standard_pairs;
use recursion::image::{self, finish_data, FRAME_BYTES, START_DATA};
use recursion::native::{self, Call, Item, LeafBatch, Refusal, Run, Watch};
use recursion::node::{CLAIM_LANES, JOURNAL_LANES};
use recursion::plan::{lay, Plan};
use recursion::programs::frame::{initial_node, initial_record, Record, NODE_LANES};
use recursion::table::{self, names, Leaf, Table};
use trace::FamilyTraces;
use verifier_core::{
    public_io_words, seal as seal_of, NodeInput, NodeJournal, NodeLists, ProgramIdentity, VmConfig,
    ZERO_DIGEST,
};

// ---------------------------------------------------------------------------
// The harness: a class's image, a slot's pc, an RX run's calls
// ---------------------------------------------------------------------------

/// `FINISH`'s data: `R`, the node blob, the running claim.
const FINISH_LANES: usize = Record::<Fp>::LANES + NODE_LANES + CLAIM_LANES;

/// A leaf's table, its image as the loader reads it, and that image decoded
/// at the class's heights, as the tracer takes it.
struct Vm {
    table: Table,
    loaded: ProgramImage,
    tables: DecodedTables,
    config: VmConfig,
}

impl Vm {
    fn of(table: Table) -> Vm {
        let class = table.class;
        let loaded = load_elf(&image::image(&table))
            .unwrap_or_else(|e| panic!("{}'s image loads: {e:?}", class.name()));
        let (tables, config) = decode_program(&loaded, &class.params())
            .unwrap_or_else(|e| panic!("{}'s image derives: {e}", class.name()));
        Vm {
            table,
            loaded,
            tables,
            config,
        }
    }

    /// `K`, the class's slots.
    fn slots(&self) -> u32 {
        self.table.class.slots()
    }

    /// The image, slot `K − 1` running `FINISH` where `finish` holds and
    /// nothing otherwise: its frame's `COUNT` 0, so that the calls of a run
    /// `FINISH` refuses, or that stops before it, run to the driver's exit.
    fn image(&self, finish: bool) -> ProgramImage {
        let mut img = self.loaded.clone();
        if !finish {
            let layout = self.table.layout;
            let at = layout.frames + FRAME_BYTES * (self.slots() - 1) + 4 * COUNT as u32;
            let segment = img
                .segments
                .iter_mut()
                .find(|s| s.vaddr == layout.frames)
                .expect("the frames' segment");
            let off = (at - segment.vaddr) as usize;
            segment.bytes[off..off + 4].copy_from_slice(&0u32.to_le_bytes());
        }
        img
    }

    /// The node of `input` over `advice`, untraced: its exit or its refusal.
    fn execute(
        &self,
        input: &NodeInput,
        advice: &[u8],
        finish: bool,
    ) -> Result<Execution, EmuError> {
        emulator::run(&self.image(finish), &io(input, advice))
    }

    /// The node of `input` over `advice`, traced: each slot's call, and the
    /// execution, which must exit 0.
    fn trace(&self, input: &NodeInput, advice: &[u8], finish: bool) -> (Vec<RxCall>, Execution) {
        let (traces, _, _, execution) = trace_run(
            &self.image(finish),
            &io(input, advice),
            &self.tables,
            &self.config,
        )
        .unwrap_or_else(|e| panic!("the RX run refuses at slot {:?}: {e}", refused_at(&e)));
        assert_eq!(execution.exit_code, 0, "the driver exits 0");
        (rx_calls(&traces), execution)
    }
}

/// The node's public input, and `advice`, a plan's advice, as the host hands
/// them to the executor: the payload, whose length the executor writes
/// itself as word 0 (`docs/spec/public-values.md` §3, §6;
/// `docs/spec/recursion.md` §2.4), unpadded. No program reads word 0:
/// `START`'s data begins at `ADVICE_ORIGIN + 4`, the payload's first byte.
fn io(input: &NodeInput, advice: &[u8]) -> GuestIo {
    GuestIo {
        input: input.to_bytes(),
        advice: advice.to_vec(),
    }
}

/// A leaf's input: layer 1, admitting one identity no key here has.
fn leaf_input() -> NodeInput {
    NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity([Fp::from_u64(7); 8])],
    }
}

/// The slot whose call is the `ecall` at `pc`: the driver's word `2s + 3`
/// for slot `s` (`docs/spec/recursion.md` §2.2). `None` for any other pc.
fn slot_of(pc: u32) -> Option<u32> {
    let i = pc.checked_sub(RAM_ORIGIN)? / 4;
    (i >= 3 && i % 2 == 1).then(|| (i - 3) / 2)
}

/// The slot a refused run stopped at: where its `RX_RUN` call faulted.
fn refused_at(e: &EmuError) -> Option<u32> {
    match *e {
        EmuError::DelegationFrame { pc, .. }
        | EmuError::OutOfBounds { pc, .. }
        | EmuError::Misaligned { pc, .. }
        | EmuError::DelegationCallTooLong { pc, .. } => slot_of(pc),
        _ => None,
    }
}

/// A program's kind: its name before its parameters.
fn kind(name: &str) -> &str {
    name.split('(').next().unwrap_or(name)
}

/// A program's variant: its name but its numbers, so that one program a
/// position, a piece, a successor size or a first merge stands for those
/// its counts and positions tell apart.
fn variant(name: &str) -> String {
    name.chars().filter(|c| !c.is_ascii_digit()).collect()
}

/// One `RX_RUN` call as the tracer recorded it: its frame's address and
/// words, and each RAM word its ops accessed, `(before, after)`.
#[derive(Debug)]
struct RxCall {
    at: u32,
    frame: [u32; 4],
    words: BTreeMap<u32, (u32, u32)>,
}

/// Every `RX_RUN` call of `traces`, in order: its `RX_IO` entries, the
/// frame's first, then one an op, each word an op accesses at its address,
/// read and written (`docs/spec/rx.md` §7), every other word `ABSENT`, at
/// address 0, which no lane has.
fn rx_calls(traces: &FamilyTraces) -> Vec<RxCall> {
    let io = traces
        .delegation(family::RX_IO)
        .expect("the node's RX_IO buffer");
    let mut out = Vec::new();
    let mut e = 0;
    for n in io.calls() {
        let n = n as usize;
        let frame = core::array::from_fn(|w| io.words[w].read_value[e] as u32);
        let mut words = BTreeMap::new();
        for op in e + 1..e + n {
            for col in &io.words {
                let addr = col.addr[op];
                if addr == 0 {
                    continue;
                }
                let access = (col.read_value[op] as u32, col.write_value[op] as u32);
                assert!(
                    words.insert(addr, access).is_none(),
                    "a call accesses {addr:#x} twice"
                );
            }
        }
        out.push(RxCall {
            at: io.base[e],
            frame,
            words,
        });
        e += n;
    }
    out
}

// ---------------------------------------------------------------------------
// The native values, slot by slot
// ---------------------------------------------------------------------------

/// `seal(LEDGER, R)`: what a call that left `R` stores (L3).
fn sigma(r: &Record<Fp>) -> [Fp; 8] {
    seal_of(seal::LEDGER, &r.lanes())
}

/// `lanes` as RAM words from `at`, each lane its low word, then its high.
fn put_lanes(out: &mut BTreeMap<u32, u32>, at: u32, lanes: &[Fp]) {
    for (j, x) in lanes.iter().enumerate() {
        let v = x.to_u64();
        let a = at + 8 * j as u32;
        out.insert(a, v as u32);
        out.insert(a + 4, (v >> 32) as u32);
    }
}

/// The frame slot `s` reads: `START`'s and `FINISH`'s the image's, `FINISH`
/// run empty where `finish` does not hold; every other the plan's.
fn frame_of(vm: &Vm, plan: &Plan, s: usize, finish: bool) -> [u32; 4] {
    let k = vm.slots() as usize;
    let entry = |name: &str| vm.table.get(name).expect("a fixed program");
    match s {
        0 => {
            let e = entry(names::START);
            [e.rpc as u32, e.ops(), START_DATA, 0]
        }
        s if s == k - 1 => {
            let e = entry(names::FINISH);
            let count = if finish { e.ops() } else { 0 };
            [e.rpc as u32, count, finish_data(vm.table.class), 0]
        }
        s => plan.frames[s - 1].words(),
    }
}

/// What slot `s`'s program stores natively in the laid-out run of `plan`,
/// word by word, and its name: `START` the prover's frames, then `Σ_0`; a
/// phase call `Σ′` at `LEDGER_OUT`; a `FLIP` the `Σ′` it found at
/// `LEDGER_IN`; `FINISH`, where it runs, the journal behind its length
/// word; a slot past the last call nothing.
fn native_stores(vm: &Vm, plan: &Plan, s: usize, finish: bool) -> (String, BTreeMap<u32, u32>) {
    let k = vm.slots() as usize;
    let layout = vm.table.layout;
    let calls = &plan.run.calls;
    let last = calls.len() - 2;
    let mut want = BTreeMap::new();
    let name = match s {
        0 => {
            for (j, f) in plan.frames.iter().enumerate() {
                for (w, &x) in f.words().iter().enumerate() {
                    want.insert(
                        layout.frames + FRAME_BYTES * (j as u32 + 1) + 4 * w as u32,
                        x,
                    );
                }
            }
            put_lanes(&mut want, layout.ledger.input, &sigma(&calls[0].record));
            names::START.to_string()
        }
        s if s <= last => {
            let c = &calls[s];
            let to = match c.program == names::FLIP {
                true => layout.ledger.input,
                false => layout.ledger.output,
            };
            put_lanes(&mut want, to, &sigma(&c.record));
            c.program.clone()
        }
        s if s == k - 1 && finish => {
            let words = public_io_words(&plan.run.journal.to_bytes());
            for (w, &x) in words.iter().take(2 * JOURNAL_LANES).enumerate() {
                want.insert(PUBLIC_OUTPUT_ORIGIN + 4 * w as u32, x);
            }
            names::FINISH.to_string()
        }
        _ => "no call".to_string(),
    };
    (name, want)
}

/// **Value for value** (`docs/spec/recursion.md` §6.6 item 2): every slot's
/// RX call, `rx`, of the node `plan` lays out reads the frame the plan laid
/// and stores what its program stores natively, and nothing else. The
/// program kinds compared, each with its calls.
fn hold(vm: &Vm, plan: &Plan, rx: &[RxCall], finish: bool) -> BTreeMap<String, usize> {
    let layout = vm.table.layout;
    assert_eq!(rx.len(), vm.slots() as usize, "an RX_RUN call a slot");
    let mut kinds = BTreeMap::new();
    for (s, call) in rx.iter().enumerate() {
        assert_eq!(
            call.at,
            layout.frames + FRAME_BYTES * s as u32,
            "slot {s}'s frame, the calls in slot order"
        );
        let (name, want) = native_stores(vm, plan, s, finish);
        assert_eq!(
            call.frame,
            frame_of(vm, plan, s, finish),
            "slot {s} ({name}): its frame, as START copied it"
        );
        for (&addr, &word) in &want {
            let got = call.words.get(&addr).map(|&(_, after)| after);
            assert_eq!(
                got,
                Some(word),
                "slot {s} ({name}): the word at {addr:#x} in RX, against the native {word:#x}"
            );
        }
        for (&addr, &(before, after)) in &call.words {
            assert!(
                before == after || want.contains_key(&addr),
                "slot {s} ({name}) stores {after:#x} at {addr:#x}, which its program does not \
                 store natively"
            );
        }
        match want.is_empty() {
            true => assert!(call.words.is_empty(), "slot {s} runs no op"),
            false => *kinds.entry(kind(&name).to_string()).or_insert(0) += 1,
        }
    }
    kinds
}

// ---------------------------------------------------------------------------
// The native run watched, and the advice its calls lay out
// ---------------------------------------------------------------------------

/// A record no call has: the placeholder of a call whose record no check
/// reads.
fn blank() -> Record<Fp> {
    Record::from_lanes(&[Fp::ZERO; Record::<Fp>::LANES])
}

/// A native run watched: every call `run_watched` showed, `seen[j]` the
/// run's call `j + 1` (`START`, call 0, is the plan's), with the lanes it
/// ran on; and the run's verdict.
struct Watched {
    seen: Vec<Call>,
    result: Result<Run, Refusal>,
}

/// The leaf of `input` over `items` in `vm`'s class and layout, natively,
/// lane `lane` of call `at`'s data moved by one where `edit` is
/// `Some((at, lane))`: a prover's lie in that call's advice.
fn watched(vm: &Vm, input: &NodeInput, items: &[Item], edit: Option<(usize, usize)>) -> Watched {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let log = Rc::clone(&seen);
    let watch: Watch = Box::new(move |i: usize, program: &str, data: &mut [Fp]| {
        if let Some((at, lane)) = edit {
            if i == at {
                data[lane] += Fp::ONE;
            }
        }
        let mut log = log.borrow_mut();
        assert_eq!(i, log.len() + 1, "the calls after START, in order");
        log.push(Call {
            program: program.into(),
            data: data.to_vec(),
            record: blank(),
        });
    });
    let t = &vm.table;
    let result = native::run_watched(t.layout, input, &t.leaf, items, watch);
    let seen = seen.take();
    Watched { seen, result }
}

/// `seen` with each call's record the `R` the next call with data begins
/// with: the record the call left, as the native run lays it out for the
/// next (`docs/spec/recursion.md` §2.4, §6.5). The last's stays blank.
fn with_records(seen: &[Call]) -> Vec<Call> {
    let mut out = seen.to_vec();
    let mut next = None;
    for c in out.iter_mut().rev() {
        let head = (!c.data.is_empty()).then(|| Record::from_lanes(&c.data[..Record::<Fp>::LANES]));
        if let Some(r) = next {
            c.record = r;
        }
        if head.is_some() {
            next = head;
        }
    }
    out
}

/// A journal no check reads: a laid-out prefix's, whose `FINISH` refuses
/// or does not run.
fn placeholder() -> NodeJournal {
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

/// The plan of the run `START`, `calls`, then `FINISH` where `calls` does
/// not end with it, its data zeros: a run the native run refused, its calls
/// up to the refused one or before it.
fn lay_calls(vm: &Vm, input: &NodeInput, calls: &[Call]) -> Plan {
    let r0 = initial_record(&initial_node(input.layer, &input.fam()));
    let mut run = vec![Call {
        program: names::START.into(),
        data: vec![Fp::ZERO; vm.table.layout.prover_lanes()],
        record: r0,
    }];
    run.extend_from_slice(calls);
    if run.last().map(|c| c.program.as_str()) != Some(names::FINISH) {
        run.push(Call {
            program: names::FINISH.into(),
            data: vec![Fp::ZERO; FINISH_LANES],
            record: blank(),
        });
    }
    let run = Run {
        journal: placeholder(),
        lists: NodeLists::default(),
        calls: run,
    };
    lay(&vm.table, run).unwrap_or_else(|e| panic!("the calls lay out: {e:?}"))
}

/// Where a run stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    Accepted,
    /// At slot `slot`'s call, of `program`.
    Refused {
        slot: u32,
        program: String,
    },
}

/// **The differential** (`docs/spec/recursion.md` §6.6 item 2): the leaf of
/// `input` over `items` natively, `edit` applied, then in RX over the
/// advice its calls lay out.
///
/// - Accepted natively: RX accepts, every slot storing what it stores
///   natively ([`hold`]), and the journal is the native one.
/// - Refused at a call: RX refuses at that call's slot; and where `values`
///   holds, RX over the calls before it, `FINISH`'s slot run empty, stores
///   what they stored natively.
///
/// The verdict, the kinds compared value for value, and the native run
/// where it accepted.
fn differential(
    vm: &Vm,
    input: &NodeInput,
    items: &[Item],
    edit: Option<(usize, usize)>,
    values: bool,
) -> (Verdict, BTreeMap<String, usize>, Option<Plan>) {
    let w = watched(vm, input, items, edit);
    match w.result {
        Ok(run) => {
            let plan = lay(&vm.table, run).unwrap_or_else(|e| panic!("the run lays out: {e:?}"));
            let (rx, execution) = vm.trace(input, &plan.advice, true);
            assert_eq!(
                execution.io.output,
                plan.run.journal.to_bytes(),
                "the journal in RX, against the native one"
            );
            let kinds = hold(vm, &plan, &rx, true);
            (Verdict::Accepted, kinds, Some(plan))
        }
        Err(Refusal::Call(fail)) => {
            let r = w.seen.len();
            let refused = &w.seen[r - 1];
            assert_eq!(
                refused.program, fail.program,
                "the native run refused at the last call it showed"
            );
            if let Some((at, _)) = edit {
                assert!(r >= at, "{fail}: a call before the lie refused");
            }
            let slot = match refused.program == names::FINISH {
                true => vm.slots() - 1,
                false => r as u32,
            };
            let calls = with_records(&w.seen);
            let plan = lay_calls(vm, input, &calls);
            match vm.execute(input, &plan.advice, true) {
                Ok(_) => panic!("refused natively at slot {slot} ({fail}), accepted in RX"),
                Err(e) => assert_eq!(
                    refused_at(&e),
                    Some(slot),
                    "refused natively at slot {slot} ({fail}); in RX: {e}"
                ),
            }
            let kinds = match values {
                false => BTreeMap::new(),
                true => {
                    let before = lay_calls(vm, input, &calls[..r - 1]);
                    let (rx, _) = vm.trace(input, &before.advice, false);
                    hold(vm, &before, &rx, false)
                }
            };
            let verdict = Verdict::Refused {
                slot,
                program: refused.program.clone(),
            };
            (verdict, kinds, None)
        }
        Err(other) => panic!("the run refused before any call: {other:?}"),
    }
}

/// Each program variant's first call with data, `(variant, its index in
/// the run's calls)`; `START`'s data the plan's, not the run's.
fn firsts(calls: &[Call]) -> Vec<(String, usize)> {
    let mut out: Vec<(String, usize)> = Vec::new();
    for (j, c) in calls.iter().enumerate() {
        let v = variant(&c.program);
        if c.program != names::START && !c.data.is_empty() && !out.iter().any(|(o, _)| *o == v) {
            out.push((v, j));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// The light suite
// ---------------------------------------------------------------------------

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
    let (verdict, kinds, plan) = differential(&vm, &input, &items, None, true);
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
            let (verdict, _, _) = differential(&vm, &input, &items, Some((i, lane)), false);
            println!("{v}, lane {lane}: {verdict:?}");
            refused += matches!(verdict, Verdict::Refused { .. }) as usize;
        }
    }
    assert!(refused > 0, "a lie in the advice refused somewhere");

    // The circuit check over the honest execution.
    let class = vm.table.class;
    let node = host::setup(&image::image(&vm.table), &class.params())
        .unwrap_or_else(|e| panic!("{}'s image registers: {e}", class.name()));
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
