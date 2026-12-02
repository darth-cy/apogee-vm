//! RX against native (`docs/spec/recursion.md` §6.6 items 2 and 5): a
//! node's programs run by the emulator over the plan's advice, held to the
//! native back end.
//!
//! - **Value for value.** In every slot the RX call stores what its program
//!   stores natively, and nothing else: `START` the plan's frames and `Σ_0`,
//!   a phase call `Σ′ = seal(LEDGER, R′)` at `LEDGER_OUT`, a `FLIP` that `Σ′`
//!   at `LEDGER_IN`, `FINISH` the journal window; every slot reads the frame
//!   the plan laid; and the journal the executor returns is the native run's.
//! - **Refusal for refusal.** The advice altered at one call, as a prover
//!   lying in it would alter it (`native::run_watched`), the RX run refuses
//!   at the slot of the call the native run refuses at, or both accept with
//!   the same values: a lane of each program variant's first call.
//! - **`host::check`.** A node's execution over the plan's advice passes the
//!   circuit check, every shard held to its circuit, committing nothing.
//! - **The ledger's twins** (item 5). The frame list tampered at a phase
//!   call — a prefix, a fragment, a count run long; its `dp` on a stale
//!   state, on `LEDGER_IN`, on the frames; its storing op alone, `START` or
//!   `FINISH` in its slot; the call run again after its `FLIP`; its slot or
//!   its `FLIP` run empty or dropped; two calls swapped — is refused at that
//!   call or at the next ledger check (§3.3); a call or its `FLIP` run twice
//!   in a row is the honest run.
//!
//! Every check follows the native run's calls, by the names the run gives
//! them and in its order: none names a program but `START`, `FLIP`,
//! `FINISH` and the closings the light runs end at, so whatever programs a
//! class's table holds, the calls that reach them are compared.
//!
//! Two suites. The light one, no proof: `OPEN` of synthetic statements (as
//! `tests/open.rs`'s) into `ctx1`, which `FINISH` then refuses with the
//! context open, and into `ctx0` for a block of no batch, which `CLOSE(0)`
//! refuses; the RX run of the calls before the refusal takes the image with
//! `FINISH`'s slot run empty. The heavy one, `#[ignore]`d with the proving
//! suites, proves `guests/public-io`'s block and runs nodes over it: the
//! block whole, and its batch as a leaf takes it, closed in `ctx1`, then
//! sunk into `segs`.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::OnceLock;

use constants::delegation::rx::COUNT;
use constants::family::{
    self, ADD_SUB_LUI_AUIPC as ADD, ADVICE_WINDOWS as ADV, INIT_TEARDOWN as INIT,
    PUBLIC_INPUT as PIN, PUBLIC_OUTPUT as POUT, ZERO_WINDOWS as ZERO,
};
use constants::guest_memory::{PUBLIC_OUTPUT_ORIGIN, RAM_ORIGIN};
use constants::recursion::seal;
use emulator::{trace_run, EmuError, Execution, GuestIo};
use field::{Fp, Fp2};
use loader::{load_elf, ProgramImage};
use pcs_verify::SetupClaim;
use program::{decode_program, DecodedTables};
use prover::BatchCut;
use recursion::class::{Class, Menu, Rows};
use recursion::image::{self, finish_data, FRAME_BYTES, START_DATA};
use recursion::native::{self, Call, Item, Refusal, Run, Watch};
use recursion::node::{Sink, CLAIM_LANES, JOURNAL_LANES};
use recursion::plan::{lay, plan, Plan, PlanError, Slot};
use recursion::programs::frame::{initial_node, initial_record, Record, NODE_LANES};
use recursion::table::{self, names, Table, TableError};
use trace::FamilyTraces;
use verifier_core::{
    committed_groups, identity_digest, opening_shape, public_io_words, seal as seal_of,
    statement_rows, statement_shards, BlockProof, BoundaryFinals, Commitment, FamilyCircuit,
    NodeInput, NodeJournal, NodeLists, Profile, ProgramIdentity, PublicInputs, Setup, VerifyingKey,
    VmConfig, ZERO_DIGEST,
};

// ---------------------------------------------------------------------------
// The harness: a class's image, a slot's pc, an RX run's calls
// ---------------------------------------------------------------------------

/// `FINISH`'s data: `R`, the node blob, the running claim.
const FINISH_LANES: usize = Record::<Fp>::LANES + NODE_LANES + CLAIM_LANES;

/// A class's table, its image as the loader reads it, and that image
/// decoded at the class's heights, as the tracer takes it.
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

    /// `K`.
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
/// `docs/spec/recursion.md` §2.4), unpadded, since no statement shape binds
/// these runs. No program reads word 0: `START`'s data begins at
/// `ADVICE_ORIGIN + 4`, the payload's first byte.
fn io(input: &NodeInput, advice: &[u8]) -> GuestIo {
    GuestIo {
        input: input.to_bytes(),
        advice: advice.to_vec(),
    }
}

/// A node of layer 1 admitting one identity no key here has.
fn node_input() -> NodeInput {
    NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity([Fp::from_u64(7); 8])],
    }
}

/// Whether any RX family's `rows` reach its height in `heights`: a table
/// there is one whose image does not derive (`RxTableTooShort`).
fn above(rows: &Rows, heights: &Rows) -> Option<(&'static str, u64, u64)> {
    rows.named()
        .into_iter()
        .zip(heights.named())
        .find(|((_, n), (_, h))| n >= h)
        .map(|((what, n), (_, h))| (what, n, h))
}

/// The smallest class whose table at `menu` lies below its heights, so its
/// image derives, and whose plan holds each run of `runs`: its image and
/// the plans. A class whose programs pass its limits, or whose runs pass
/// its capacity, is passed over.
fn fit(menu: &Menu, runs: &[(&NodeInput, &[Item])]) -> (Vm, Vec<Plan>) {
    let mut passed = Vec::new();
    for class in Class::ALL {
        let t = match table::table(class, menu) {
            Ok(t) => t,
            Err(e @ TableError::Emit { .. }) => {
                passed.push(format!("{}: {e}", class.name()));
                continue;
            }
            Err(e) => panic!("{}'s table: {e}", class.name()),
        };
        if let Some((what, n, h)) = above(&t.rows(), &class.heights()) {
            passed.push(format!(
                "{}: {n} {what} rows, at or above {h}",
                class.name()
            ));
            continue;
        }
        let plans: Result<Vec<Plan>, PlanError> = runs
            .iter()
            .map(|&(input, items)| plan(&t, input, items))
            .collect();
        match plans {
            Ok(plans) => return (Vm::of(t), plans),
            Err(e @ PlanError::Capacity { .. }) => {
                passed.push(format!("{}: {e:?}", class.name()));
            }
            Err(e) => panic!("{}'s plan: {e:?}", class.name()),
        }
    }
    panic!("no class holds the menu and its runs: {passed:#?}");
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
/// context, a sink, a string, a piece's kind or a first merge stands for
/// those its counts and positions tell apart.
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

/// The node of `input` over `items` in `vm`'s class and layout, natively,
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
    let result = native::run_watched(t.layout, input, &t.shapes(), items, watch);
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

/// **The differential** (`docs/spec/recursion.md` §6.6 item 2): the node of
/// `input` over `items` natively, `edit` applied, then in RX over the
/// advice its calls lay out.
///
/// - Accepted natively: RX accepts, every slot storing what it stores
///   natively ([`hold`]), and the journal is the native one.
/// - Refused at a call: RX refuses at that call's slot; and where `values`
///   holds, RX over the calls before it, `FINISH`'s slot run empty, stores
///   what they stored natively.
///
/// The verdict, and the kinds compared value for value.
fn differential(
    vm: &Vm,
    input: &NodeInput,
    items: &[Item],
    edit: Option<(usize, usize)>,
    values: bool,
) -> (Verdict, BTreeMap<String, usize>) {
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
            (Verdict::Accepted, hold(vm, &plan, &rx, true))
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
            (verdict, kinds)
        }
        Err(other) => panic!("the run refused before any call: {other:?}"),
    }
}

/// Each program variant's first call with data, `(variant, its index in
/// the run's calls)`, `calls[j]` the run's call `j + from`; `START`'s data
/// the plan's, not the run's.
fn firsts(calls: &[Call], from: usize) -> Vec<(String, usize)> {
    let mut out: Vec<(String, usize)> = Vec::new();
    for (j, c) in calls.iter().enumerate() {
        let v = variant(&c.program);
        if c.program != names::START && !c.data.is_empty() && !out.iter().any(|(o, _)| *o == v) {
            out.push((v, j + from));
        }
    }
    out
}

/// A lie at each of `lanes` of each program variant's first call in
/// `calls` (`calls[j]` the run's call `j + from`), each held to the native
/// run by [`differential`]: the verdicts, by variant and lane.
fn lies(
    vm: &Vm,
    input: &NodeInput,
    items: &[Item],
    calls: &[Call],
    from: usize,
    lanes: impl Fn(usize) -> Vec<usize>,
) -> Vec<(String, usize, Verdict)> {
    let mut out = Vec::new();
    for (k, i) in firsts(calls, from) {
        for lane in lanes(calls[i - from].data.len()) {
            let (verdict, _) = differential(vm, input, items, Some((i, lane)), false);
            out.push((k.clone(), lane, verdict));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// The frame list's twins (§6.6 item 5)
// ---------------------------------------------------------------------------

/// An empty prover slot: `COUNT = 0`, which runs nothing.
fn empty() -> Slot {
    Slot {
        program: None,
        prog: 0,
        count: 0,
        data: 0,
    }
}

/// `advice` with its frame list `frames`, which `START` copies into the
/// prover's slots: the payload's first bytes, at `START_DATA`
/// (`docs/spec/recursion.md` §2.4).
fn with_frames(advice: &[u8], frames: &[Slot]) -> Vec<u8> {
    let mut out = advice.to_vec();
    for (j, f) in frames.iter().enumerate() {
        for (w, x) in f.words().iter().enumerate() {
            let o = FRAME_BYTES as usize * j + 4 * w;
            out[o..o + 4].copy_from_slice(&x.to_le_bytes());
        }
    }
    out
}

/// The prover slots that run a phase program: neither empty nor a `FLIP`.
fn phase_slots(frames: &[Slot]) -> Vec<u32> {
    frames
        .iter()
        .enumerate()
        .filter(|(_, f)| f.count > 0 && f.program.as_deref() != Some(names::FLIP))
        .map(|(j, _)| j as u32 + 1)
        .collect()
}

/// The slot of the first ledger check after slot `s`: the next phase
/// call's, or `FINISH`'s where it runs.
fn next_check(frames: &[Slot], s: u32, k: u32, finish: bool) -> Option<u32> {
    phase_slots(frames)
        .into_iter()
        .find(|&p| p > s)
        .or(finish.then_some(k - 1))
}

/// A frame list's twin: what it does, the prover slots it lays, and the
/// slots the ledger may refuse it at.
struct Twin {
    what: &'static str,
    frames: Vec<Slot>,
    at: Vec<u32>,
}

/// The twins of `plan`'s frame list at the phase call of slot `s`, and its
/// harmless repeats, which run as the honest list runs
/// (`docs/spec/recursion.md` §3.3). `r` is the next ledger check's slot.
fn twins(
    vm: &Vm,
    plan: &Plan,
    s: u32,
    finish: bool,
) -> (Vec<Twin>, Vec<(&'static str, Vec<Slot>)>) {
    let t = &vm.table;
    let k = vm.slots();
    let frames = &plan.frames;
    let at = |s: u32| frames[s as usize - 1].clone();
    let (victim, flip) = (at(s), at(s + 1));
    assert_eq!(
        flip.program.as_deref(),
        Some(names::FLIP),
        "a FLIP after the phase call"
    );
    let r = next_check(frames, s, k, finish).expect("a ledger check after the phase call");
    let n = victim.count;
    let with = |s: u32, slot: Slot| {
        let mut f = frames.clone();
        f[s as usize - 1] = slot;
        f
    };
    // The list with `remove` slots from `s` replaced by `insert`, its tail
    // empty slots cut or padded to the prover's slots.
    let spliced = |s: u32, remove: usize, insert: Vec<Slot>| {
        let j = s as usize - 1;
        let mut f = frames[..j].to_vec();
        f.extend(insert);
        f.extend_from_slice(&frames[j + remove..]);
        while f.len() > frames.len() {
            let cut = f.pop().expect("a slot");
            assert_eq!(cut.count, 0, "room for the twin's calls");
        }
        f.resize(frames.len(), empty());
        f
    };
    let fixed = |name: &str, data: u32| {
        let e = t.get(name).expect("a fixed program");
        Slot {
            program: Some(name.into()),
            prog: e.rpc as u32,
            count: e.ops(),
            data,
        }
    };
    // An earlier phase call's data: the state before it, which the ledger
    // no longer holds; FINISH's, a later one, where none is earlier.
    let stale = phase_slots(frames)
        .into_iter()
        .rev()
        .find(|&p| p < s)
        .map_or(finish_data(t.class), |p| at(p).data);
    // A drop of `m` slots moves the next check `m` slots up, unless it is
    // FINISH's, in its fixed slot.
    let moved = |m: u32| if r < k - 1 { r - m } else { k - 1 };

    let mut out = vec![
        Twin {
            what: "a prefix, its count short of its store",
            frames: with(
                s,
                Slot {
                    count: n - 1,
                    ..victim.clone()
                },
            ),
            at: vec![s, r],
        },
        Twin {
            what: "a fragment past its op 0",
            frames: with(
                s,
                Slot {
                    prog: victim.prog + 1,
                    count: n - 1,
                    ..victim.clone()
                },
            ),
            at: vec![s, r],
        },
        Twin {
            what: "its count run into the next program's op 0",
            frames: with(
                s,
                Slot {
                    count: n + 1,
                    ..victim.clone()
                },
            ),
            at: vec![s],
        },
        Twin {
            what: "its dp in an earlier call's data, a stale state",
            frames: with(
                s,
                Slot {
                    data: stale,
                    ..victim.clone()
                },
            ),
            at: vec![s],
        },
        Twin {
            what: "its dp on LEDGER_IN",
            frames: with(
                s,
                Slot {
                    data: t.layout.ledger.input,
                    ..victim.clone()
                },
            ),
            at: vec![s],
        },
        Twin {
            what: "its dp on the frames",
            frames: with(
                s,
                Slot {
                    data: t.layout.frames,
                    ..victim.clone()
                },
            ),
            at: vec![s],
        },
        Twin {
            what: "its storing op alone, a Σ′ of the prover's",
            frames: with(
                s,
                Slot {
                    prog: victim.prog + n - 1,
                    count: 1,
                    ..victim.clone()
                },
            ),
            at: vec![s],
        },
        Twin {
            what: "START in its slot, the frames and Σ_0 stored again",
            frames: with(s, fixed(names::START, START_DATA)),
            at: vec![s],
        },
        Twin {
            what: "FINISH in its slot, the journal stored early",
            frames: with(s, fixed(names::FINISH, finish_data(t.class))),
            at: vec![s],
        },
        Twin {
            what: "run again after its FLIP",
            frames: spliced(s + 2, 0, vec![victim.clone(), flip.clone()]),
            at: vec![s + 2],
        },
        Twin {
            what: "its slot run empty",
            frames: with(
                s,
                Slot {
                    count: 0,
                    ..victim.clone()
                },
            ),
            at: vec![r],
        },
        Twin {
            what: "its slot dropped",
            frames: spliced(s, 2, Vec::new()),
            at: vec![moved(2)],
        },
        Twin {
            what: "its FLIP run empty",
            frames: with(
                s + 1,
                Slot {
                    count: 0,
                    ..flip.clone()
                },
            ),
            at: vec![r],
        },
        Twin {
            what: "its FLIP dropped",
            frames: spliced(s + 1, 1, Vec::new()),
            at: vec![moved(1)],
        },
    ];
    // The next phase call right after the FLIP: the two swapped.
    if r == s + 2 && r < k - 1 {
        out.push(Twin {
            what: "swapped with the next call",
            frames: spliced(
                s,
                4,
                vec![at(s + 2), at(s + 3), victim.clone(), flip.clone()],
            ),
            at: vec![s],
        });
    }
    let harmless = vec![
        (
            "run twice before its FLIP",
            spliced(s + 1, 0, vec![victim.clone()]),
        ),
        ("its FLIP run twice", spliced(s + 2, 0, vec![flip])),
    ];
    (out, harmless)
}

/// **The ledger's twins** at each phase call of `victims`
/// (`docs/spec/recursion.md` §6.6 item 5): each refused in RX at a slot it
/// names, each harmless repeat the honest run, its journal the honest one.
fn refuse_twins(vm: &Vm, input: &NodeInput, plan: &Plan, victims: &[u32], finish: bool) {
    let honest = vm
        .execute(input, &plan.advice, finish)
        .unwrap_or_else(|e| panic!("the honest run refuses at {:?}: {e}", refused_at(&e)));
    for &s in victims {
        let name = plan.frames[s as usize - 1]
            .program
            .clone()
            .unwrap_or_default();
        let (refused, harmless) = twins(vm, plan, s, finish);
        for twin in refused {
            let advice = with_frames(&plan.advice, &twin.frames);
            match vm.execute(input, &advice, finish) {
                Ok(_) => panic!("slot {s} ({name}), {}: accepted", twin.what),
                Err(e) => {
                    let at = refused_at(&e);
                    assert!(
                        at.is_some_and(|a| twin.at.contains(&a)),
                        "slot {s} ({name}), {}: refused at slot {at:?}, not at one of {:?}: {e}",
                        twin.what,
                        twin.at
                    );
                }
            }
        }
        for (what, frames) in harmless {
            let run = vm
                .execute(input, &with_frames(&plan.advice, &frames), finish)
                .unwrap_or_else(|e| {
                    panic!(
                        "slot {s} ({name}), {what}: refused at {:?}: {e}",
                        refused_at(&e)
                    )
                });
            assert_eq!(
                run.io.output, honest.io.output,
                "slot {s} ({name}), {what}: the honest journal"
            );
        }
    }
}

/// Three phase calls with a phase call after them: the first, the middle
/// and the one before the last.
fn three(frames: &[Slot]) -> Vec<u32> {
    let p = phase_slots(frames);
    assert!(p.len() >= 3, "a run of three phase calls");
    let mut v = vec![p[0], p[p.len() / 2], p[p.len() - 2]];
    v.dedup();
    v
}

// ---------------------------------------------------------------------------
// The driver's pcs
// ---------------------------------------------------------------------------

/// Each slot's `RX_RUN` call is the driver's `ecall` at word `2s + 3`, and
/// the exit's `ecall` is no slot's (`docs/spec/recursion.md` §2.2): the
/// slot a refusal names is the call that faulted.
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

// ---------------------------------------------------------------------------
// The light suite: synthetic statements, no proof (as `tests/open.rs`'s)
// ---------------------------------------------------------------------------

/// The window families' height in the light key.
const WINDOW_HEIGHT: u32 = 1 << 16;

/// A commitment of group `g` (`M`, `W`, `S`) of `circuit`'s shape, its lanes
/// zero.
fn zeros(circuit: &FamilyCircuit, g: usize) -> Commitment {
    let columns = committed_groups(&circuit.artifact)[g];
    let (slices, len) = opening_shape(&circuit.artifact).commitment_shape(columns);
    Commitment(vec![vec![Fp::ZERO; len]; slices])
}

/// The window families, and `executed` at their heights, ascending.
fn families(executed: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut out = executed.to_vec();
    out.extend([
        (INIT, WINDOW_HEIGHT),
        (ZERO, WINDOW_HEIGHT),
        (PIN, family::PUBLIC_WINDOW_HEIGHT),
        (POUT, family::PUBLIC_WINDOW_HEIGHT),
        (ADV, WINDOW_HEIGHT),
    ]);
    out.sort_unstable();
    out
}

/// The key over `families`, its circuits the registry's, its setup
/// commitments zero lanes of their shapes, its identity consistent.
fn key_of(families: Vec<(u32, u32)>) -> VerifyingKey {
    let config = VmConfig {
        families,
        bytecode_size_words: 1 << 20,
    };
    let circuits: Vec<_> = config
        .families
        .iter()
        .map(|&(f, h)| {
            config
                .circuit(f, h.trailing_zeros())
                .expect("a registered circuit")
        })
        .collect();
    let setup_commitments: Vec<_> = circuits.iter().map(|c| zeros(c, 2)).collect();
    let entry_pc = 0x1_0000;
    VerifyingKey {
        code_version: family::CODE_VERSION,
        identity: identity_digest(
            family::CODE_VERSION,
            &config,
            entry_pc,
            &setup_commitments,
            &circuits,
        ),
        entry_pc,
        config,
        setup_commitments,
        circuits,
        pcs: Setup::default(),
    }
}

/// The finals of a run that exits with `status`, as `verifier-core`'s suites
/// write them.
fn finals(status: u32) -> BoundaryFinals {
    let mut b = BoundaryFinals {
        reg_ts: [0; 32],
        pc_ts: 4 * 30,
        reg_values: [0; 31],
    };
    b.reg_ts[10] = 4 * 30 + 3;
    b.reg_values[9] = status.into();
    for r in 1..8 {
        b.reg_ts[r] = 4 * r as u64 + 1;
        b.reg_values[r - 1] = (r as u64) << 33 | r as u64;
    }
    b
}

/// A statement under `vk`: `counts` a family by id (0 for any other), the
/// window ids, the strings; each shard's memory commitment zero lanes of its
/// shape and its roots distinct.
fn statement(
    vk: &VerifyingKey,
    counts: &[(u32, u32)],
    windows: Vec<u32>,
    input: Vec<u8>,
    output: Vec<u8>,
) -> PublicInputs {
    let shard_counts: Vec<u32> = vk
        .config
        .families
        .iter()
        .map(|(f, _)| counts.iter().find(|(g, _)| g == f).map_or(0, |(_, c)| *c))
        .collect();
    let shards = statement_shards(&vk.config, &shard_counts);
    let root = |x: u64| Fp2 {
        c0: Fp::from_u64(x),
        c1: Fp::from_u64(x * 3 + 1),
    };
    PublicInputs {
        input,
        output,
        exit_status: 0,
        shard_counts,
        windows,
        boundary: finals(0),
        memory_commitments: shards
            .iter()
            .map(|(f, _)| zeros(vk.circuit(*f).expect("a config family"), 0))
            .collect(),
        memory_roots: (0..shards.len() as u64)
            .map(|i| [root(2 * i + 1), root(2 * i + 2)])
            .collect(),
    }
}

/// The one shard each of `INIT_TEARDOWN` and the public pair every statement
/// has, and `more`.
fn counts(more: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut out = vec![(INIT, 1), (PIN, 1), (POUT, 1)];
    out.extend_from_slice(more);
    out
}

fn bytes(n: usize, seed: u8) -> Vec<u8> {
    (0..n)
        .map(|i| (i as u8).wrapping_mul(31).wrapping_add(seed))
        .collect()
}

/// A block of `public` under `vk` with no shard proof and no batch: `OPEN`
/// opens it and `CLOSE(0)` refuses it, no position taken (C3).
fn unproved(vk: &VerifyingKey, public: &PublicInputs) -> BlockProof {
    BlockProof {
        config: vk.config.clone(),
        statement: public.clone(),
        shards: Vec::new(),
        openings: Vec::new(),
    }
}

/// The light suite's key, statements and node: `verifier-core`'s add/sub
/// key; a statement of one shard a family, one of several with zero and
/// advice windows, and one whose strings take bulk pieces; the smallest
/// class whose table at the key's profile derives.
struct Light {
    vk: VerifyingKey,
    statements: Vec<PublicInputs>,
    vm: Vm,
}

fn light() -> &'static Light {
    static LIGHT: OnceLock<Light> = OnceLock::new();
    LIGHT.get_or_init(|| {
        let vk = key_of(families(&[(ADD, 1 << 20)]));
        let statements = vec![
            statement(&vk, &counts(&[(ADD, 1)]), vec![], vec![1, 2, 3], vec![]),
            statement(
                &vk,
                &counts(&[(ADD, 5), (ZERO, 3), (ADV, 2)]),
                vec![1, 5, 9],
                b"input".to_vec(),
                b"output".to_vec(),
            ),
            statement(
                &vk,
                &counts(&[(ADD, 1)]),
                vec![],
                bytes(63, 3),
                bytes(2000, 5),
            ),
        ];
        // The table's `OPEN` programs are its profile's config's, every family
        // of it, and a `POSITION` (and the window ids' `WINDOW`) its counted
        // families': one profile, the second statement's, which counts every
        // family any of the three has shards of, opens all three.
        let profile = Profile::of(&vk.config, &statements[1].shard_counts);
        let (vm, _) = fit(&Menu::new(&[], &[profile]), &[]);
        Light { vk, statements, vm }
    })
}

/// The light runs of `public`: `OPEN(1)`, which `FINISH` refuses with
/// `ctx1` open; and `OPEN(0)` of a block of no batch, which `CLOSE(0)`
/// refuses. Each with the program that refuses it.
fn light_runs<'a>(
    vk: &'a VerifyingKey,
    public: &'a PublicInputs,
    block: &'a BlockProof,
) -> [(Vec<Item<'a>>, String); 2] {
    [
        (vec![Item::Open { vk, public }], names::FINISH.to_string()),
        (vec![Item::Block { vk, block }], names::close(0)),
    ]
}

/// **`OPEN`'s calls store in RX what they store natively, and refuse where
/// they refuse** (§6.6 item 2): for each statement, into `ctx1` and into
/// `ctx0`, the native run refuses at `FINISH` or `CLOSE(0)`; RX over the
/// calls' advice refuses at that slot, and over the calls before it, with
/// `FINISH`'s slot run empty, every slot stores what it stores natively.
#[test]
fn open_stores_in_rx_what_it_stores_natively_and_refuses_where_it_refuses() {
    let l = light();
    let input = node_input();
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for (i, public) in l.statements.iter().enumerate() {
        let block = unproved(&l.vk, public);
        for (items, refuser) in light_runs(&l.vk, public, &block) {
            let (verdict, compared) = differential(&l.vm, &input, &items, None, true);
            match verdict {
                Verdict::Refused { program, .. } => {
                    assert_eq!(
                        program, refuser,
                        "statement {i}: refused natively by {refuser}"
                    );
                }
                Verdict::Accepted => panic!("statement {i}: a node with nothing closed accepted"),
            }
            for (k, n) in compared {
                *kinds.entry(k).or_insert(0) += n;
            }
        }
    }
    println!("compared, by kind: {kinds:?}");
    for k in [names::START, names::FLIP] {
        assert!(kinds.contains_key(k), "{k} compared");
    }
}

/// **A lie in any `OPEN` call's advice is refused in RX where it is refused
/// natively** (§6.6 item 2): each program variant's first call, its first
/// lane past `R` and its last moved by one, the native run refuses at a
/// call, and RX at that call's slot.
#[test]
fn a_lie_in_any_open_calls_advice_is_refused_in_rx_where_it_is_refused_natively() {
    let l = light();
    let input = node_input();
    let public = &l.statements[1];
    let block = unproved(&l.vk, public);
    for (items, _) in light_runs(&l.vk, public, &block) {
        let honest = watched(&l.vm, &input, &items, None);
        let lanes = |len: usize| {
            let mut v = vec![Record::<Fp>::LANES, len - 1];
            v.retain(|&j| j < len);
            v.dedup();
            v
        };
        for (k, lane, verdict) in lies(&l.vm, &input, &items, &honest.seen, 1, lanes) {
            println!("{k}, lane {lane}: {verdict:?}");
            assert_ne!(
                verdict,
                Verdict::Accepted,
                "{k}, lane {lane}: a lie accepted"
            );
        }
    }
}

/// **A statement past the row cap is refused in RX where it is refused
/// natively** (§6.6 item 2; `docs/spec/proof.md` §1.1): 4,096 add/sub shards
/// at `2^20` and the window shards, `2^32 + 2^16 + 2^13` rows, opened into
/// `ctx1`, which `HEADER`, its first call, refuses natively and in RX at its
/// slot.
#[test]
fn a_statement_past_the_row_cap_is_refused_in_rx_where_it_is_refused_natively() {
    let l = light();
    let public = statement(&l.vk, &counts(&[(ADD, 4096)]), vec![], vec![], vec![]);
    assert_eq!(
        statement_rows(&l.vk.config, &public.shard_counts),
        (1 << 32) + (1 << 16) + (1 << 13)
    );
    let items = [Item::Open {
        vk: &l.vk,
        public: &public,
    }];
    match differential(&l.vm, &node_input(), &items, None, false).0 {
        Verdict::Refused { program, .. } => {
            assert!(
                program.starts_with("HEADER("),
                "refused natively by {program}"
            );
        }
        Verdict::Accepted => panic!("a statement past the row cap accepted"),
    }
}

/// **The ledger's twins of `OPEN`'s calls** (§6.6 item 5): the calls before
/// `FINISH` of a statement opened into `ctx1`, `FINISH`'s slot run empty,
/// run in RX; each twin at three of its phase calls refused at that call or
/// the next ledger check, each harmless repeat the honest run.
#[test]
fn the_frame_list_twins_of_opens_calls_are_refused_by_the_ledger() {
    let l = light();
    let input = node_input();
    let public = &l.statements[1];
    let items = [Item::Open { vk: &l.vk, public }];
    let w = watched(&l.vm, &input, &items, None);
    assert!(
        matches!(&w.result, Err(Refusal::Call(f)) if f.program == names::FINISH),
        "FINISH refuses the open context"
    );
    let calls = with_records(&w.seen);
    let plan = lay_calls(&l.vm, &input, &calls[..calls.len() - 1]);
    refuse_twins(&l.vm, &input, &plan, &three(&plan.frames), false);
}

// ---------------------------------------------------------------------------
// The heavy suite: guests/public-io's block, proved
// ---------------------------------------------------------------------------

/// `guests/public-io`'s advice in its own suite, as `tests/node.rs`'s.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// The public-io block, proved under a menu of one shape, its statement's
/// kinds, one batch, as `tests/node.rs` proves it, and its key.
struct Proved {
    vk: VerifyingKey,
    block: BlockProof,
}

fn proved() -> &'static Proved {
    static PROVED: OnceLock<Proved> = OnceLock::new();
    PROVED.get_or_init(|| {
        let setup = common::public_io_setup();
        let io = common::public_io_io(&advice());
        let shape = common::statement_kinds(&setup, &io);
        let cut = BatchCut::for_leaf(vec![shape], BatchCut::DEFAULT);
        let block = common::streamed_cut(&setup, &io, cut);
        verifier::verify_block(&setup.vk, &block, block.statement(), 0)
            .expect("verify_block accepts the block");
        Proved {
            vk: setup.vk,
            block,
        }
    })
}

/// The heavy suite's node: the smallest class whose table at the block's
/// profile derives and holds both runs, the runs and their plans.
struct Heavy {
    vm: Vm,
    runs: Vec<Vec<Item<'static>>>,
    plans: Vec<Plan>,
}

/// The heavy runs: the block whole, `OPEN(0)`, its batch into `ctx0`,
/// `CLOSE(0)`; and a closing, `OPEN(1)`, the batch as a leaf takes it,
/// routed into `ctx1`, `CLOSE(1)`, then the batch again, sunk into `segs`,
/// its `MERGE` into the running claim.
fn heavy_runs(p: &'static Proved) -> Vec<Vec<Item<'static>>> {
    let (vk, block) = (&p.vk, &p.block);
    let leaf = Item::batch_of(vk, block, 0).expect("the block's batch");
    let Item::Batch {
        vk,
        public,
        glob,
        chain_a,
        shards,
        batch,
        ..
    } = leaf
    else {
        unreachable!("batch_of makes a batch")
    };
    let segs = Item::Batch {
        vk,
        public,
        glob,
        chain_a,
        shards,
        batch,
        sink: Some(Sink::Segs),
    };
    vec![
        vec![Item::Block { vk, block }],
        vec![Item::Open { vk, public }, leaf, Item::Close, segs],
    ]
}

fn heavy() -> &'static Heavy {
    static HEAVY: OnceLock<Heavy> = OnceLock::new();
    HEAVY.get_or_init(|| {
        let p = proved();
        let profile = Profile::of(&p.vk.config, &p.block.statement.shard_counts);
        let opened = p.block.openings[0].shape.as_ref().expect("under a shape");
        assert_eq!(
            profile.shape().as_ref(),
            Some(&opened.kinds),
            "the block's batch under its profile's shape"
        );
        let runs = heavy_runs(p);
        let input = node_input();
        let held: Vec<(&NodeInput, &[Item])> = runs
            .iter()
            .map(|items| (&input, items.as_slice()))
            .collect();
        let (vm, plans) = fit(&Menu::new(&[], &[profile]), &held);
        Heavy { vm, runs, plans }
    })
}

/// **Every slot of a proved block's nodes stores in RX what it stores
/// natively** (§6.6 item 2): each run's plan run by the tracer, every slot's
/// frame and stores the native run's, and the journal; the kinds compared
/// cover the runs' calls, and the table's kinds no run reaches are printed.
#[test]
#[ignore = "proves guests/public-io's block, a 2^20 statement, and traces a node; run with --include-ignored --test-threads=1"]
fn every_slot_of_a_proved_blocks_node_stores_in_rx_what_it_stores_natively() {
    let h = heavy();
    let input = node_input();
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for plan in &h.plans {
        let (rx, execution) = h.vm.trace(&input, &plan.advice, true);
        assert_eq!(
            execution.io.output,
            plan.run.journal.to_bytes(),
            "the journal in RX, against the native one"
        );
        let called: BTreeSet<&str> = plan.run.calls.iter().map(|c| kind(&c.program)).collect();
        let compared = hold(&h.vm, plan, &rx, true);
        for k in &called {
            assert!(compared.contains_key(*k), "{k}'s calls compared");
        }
        for (k, n) in compared {
            *kinds.entry(k).or_insert(0) += n;
        }
    }
    let unreached: BTreeSet<&str> =
        h.vm.table
            .entries
            .iter()
            .map(|e| kind(&e.program.name))
            .filter(|k| !kinds.contains_key(*k))
            .collect();
    println!(
        "{}: compared, by kind: {kinds:?}; no run reaches: {unreached:?}",
        h.vm.table.class.name()
    );
}

/// **A lie in any call's advice is refused in RX where it is refused
/// natively** (§6.6 item 2): each program variant's first call in the runs,
/// a variant once, its last lane moved by one; the native run refuses at a
/// call and RX at that call's slot, or both accept with the same values.
#[test]
#[ignore = "proves guests/public-io's block, a 2^20 statement, then a native run and an RX run a program kind; run with --include-ignored --test-threads=1"]
fn a_lie_in_any_calls_advice_is_refused_in_rx_where_it_is_refused_natively() {
    let h = heavy();
    let input = node_input();
    let mut done = BTreeSet::new();
    for (items, plan) in h.runs.iter().zip(&h.plans) {
        // A variant once, at its first run.
        let fresh: Vec<Call> = plan
            .run
            .calls
            .iter()
            .map(|c| match done.contains(&variant(&c.program)) {
                true => Call {
                    data: Vec::new(),
                    ..c.clone()
                },
                false => c.clone(),
            })
            .collect();
        for (k, lane, verdict) in lies(&h.vm, &input, items, &fresh, 0, |len| vec![len - 1]) {
            println!("{k}, lane {lane}: {verdict:?}");
            done.insert(k);
        }
    }
}

/// **A node's execution passes the circuit check** (§6.6 item 2): the
/// block's node over its plan's advice, every shard of the node's statement
/// held to its circuit by `host::check`, committing nothing; its journal
/// the native one. A frame-list twin has no execution to check.
#[test]
#[ignore = "proves guests/public-io's block, a 2^20 statement, and commits a node image's setup; run with --include-ignored --test-threads=1"]
fn a_nodes_execution_passes_the_circuit_check() {
    let h = heavy();
    let input = node_input();
    let plan = &h.plans[0];
    let class = h.vm.table.class;
    let setup = host::setup(&image::image(&h.vm.table), &class.params())
        .unwrap_or_else(|e| panic!("{}'s image registers: {e}", class.name()));
    let max_cycles = 4 * u64::from(class.slots());
    let report = host::check(
        &setup,
        &io(&input, &plan.advice),
        host::DEFAULT_MAX_IN_FLIGHT,
        max_cycles,
    )
    .unwrap_or_else(|e| panic!("the node's execution: {e}"));
    assert_eq!(report.journal, plan.run.journal.to_bytes(), "the journal");
    println!(
        "{}: {} cycles, {} shards checked",
        class.name(),
        report.cycles,
        report.shards
    );

    // The first phase call's FLIP run empty: no execution.
    let s = phase_slots(&plan.frames)[0];
    let mut frames = plan.frames.clone();
    frames[s as usize].count = 0;
    let twin = with_frames(&plan.advice, &frames);
    let refused = host::check(
        &setup,
        &io(&input, &twin),
        host::DEFAULT_MAX_IN_FLIGHT,
        max_cycles,
    );
    assert!(
        matches!(refused, Err(host::CheckFailure::Execution(_))),
        "a FLIP run empty: {refused:?}"
    );
}

/// **The ledger's twins of a proved block's node** (§6.6 item 5): the block
/// whole, `FINISH` running; each twin at a middle phase call and at the
/// last, whose next ledger check is `FINISH`'s, refused at that call or the
/// next check, each harmless repeat the honest run, its journal the honest
/// one.
#[test]
#[ignore = "proves guests/public-io's block, a 2^20 statement, then runs its node in RX once a twin; run with --include-ignored --test-threads=1"]
fn the_frame_list_twins_of_a_proved_blocks_node_are_refused_by_the_ledger() {
    let h = heavy();
    let input = node_input();
    let plan = &h.plans[0];
    let p = phase_slots(&plan.frames);
    let victims = [p[p.len() / 2], p[p.len() - 1]];
    refuse_twins(&h.vm, &input, plan, &victims, true);
}
