//! The harness that holds a node's RX run to its native run
//! (`docs/spec/recursion.md` §6.6 item 2), shared by [`leaf`] and [`join`]:
//! a node's image as the tracer takes it, each slot's pc, an RX run's calls
//! and stores, the native run watched — a leaf's over its batches, a join's
//! over its children and closings — and the differential between them. It
//! is the crate's own, `#[cfg(test)]`: a watched run is [`Runner`]'s, which
//! nothing outside the crate reaches.
#![allow(dead_code, unused_imports)]

#[path = "../../../../prover/tests/common/mod.rs"]
mod common;
mod join;
mod leaf;

pub use std::cell::RefCell;
pub use std::collections::{BTreeMap, BTreeSet};
pub use std::rc::Rc;

use super::{Runner, Watch};
pub use crate::class;
pub use crate::classes::standard_pairs;
pub use crate::image::{self, FINISH_DATA, FRAME_BYTES, START_DATA};
pub use crate::native::{self, Call, Item, LeafBatch, Refusal, Run};
pub use crate::node::run::{Child, Closing};
pub use crate::node::{CLAIM_LANES, JOURNAL_LANES};
pub use crate::plan::{lay, Plan};
pub use crate::programs::frame::{initial_node, initial_record, Record, NODE_LANES};
pub use crate::table::{self, names, Leaf, Table};
pub use constants::delegation::rx::COUNT;
pub use constants::family;
pub use constants::guest_memory::{PUBLIC_OUTPUT_ORIGIN, RAM_ORIGIN};
pub use constants::recursion::seal;
pub use emulator::{trace_run, EmuError, Execution, GuestIo};
pub use field::{Fp, Fp2};
pub use loader::{load_elf, ProgramImage};
pub use pcs_verify::SetupClaim;
pub use program::{decode_program, DecodedTables};
pub use trace::FamilyTraces;
pub use verifier_core::{
    public_io_words, seal as seal_of, NodeInput, NodeJournal, NodeLists, ProgramIdentity, VmConfig,
    ZERO_DIGEST,
};

// ---------------------------------------------------------------------------
// The harness: a node's image, a slot's pc, an RX run's calls
// ---------------------------------------------------------------------------

/// `FINISH`'s data: `R`, the node blob, the running claim.
pub const FINISH_LANES: usize = Record::<Fp>::LANES + NODE_LANES + CLAIM_LANES;

/// A leaf's table, its image as the loader reads it, and that image decoded
/// at the class's heights, as the tracer takes it.
pub struct Vm {
    pub table: Table,
    pub loaded: ProgramImage,
    pub tables: DecodedTables,
    pub config: VmConfig,
}

impl Vm {
    pub fn of(table: Table) -> Vm {
        let loaded =
            load_elf(&image::image(&table)).unwrap_or_else(|e| panic!("the image loads: {e:?}"));
        let (tables, config) = decode_program(&loaded, &class::params())
            .unwrap_or_else(|e| panic!("the image derives: {e}"));
        Vm {
            table,
            loaded,
            tables,
            config,
        }
    }

    /// `T`, the class's slots.
    pub fn slots(&self) -> u32 {
        class::SLOTS
    }

    /// The image, slot `T − 1` running `FINISH` where `finish` holds and
    /// nothing otherwise: its frame's `COUNT` 0, so that the calls of a run
    /// `FINISH` refuses, or that stops before it, run to the driver's exit.
    pub fn image(&self, finish: bool) -> ProgramImage {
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
    pub fn execute(
        &self,
        input: &NodeInput,
        advice: &[u8],
        finish: bool,
    ) -> Result<Execution, EmuError> {
        emulator::run(&self.image(finish), &io(input, advice))
    }

    /// The node of `input` over `advice`, traced: each slot's call, and the
    /// execution, which must exit 0.
    pub fn trace(
        &self,
        input: &NodeInput,
        advice: &[u8],
        finish: bool,
    ) -> (Vec<RxCall>, Execution) {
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
pub fn io(input: &NodeInput, advice: &[u8]) -> GuestIo {
    GuestIo {
        input: input.to_bytes(),
        advice: advice.to_vec(),
    }
}

/// A leaf's input: layer 1, admitting one identity no key here has.
pub fn leaf_input() -> NodeInput {
    NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity([Fp::from_u64(7); 8])],
    }
}

/// The slot whose call is the `ecall` at `pc`: the driver's word `2s + 3`
/// for slot `s` (`docs/spec/recursion.md` §2.2). `None` for any other pc.
pub fn slot_of(pc: u32) -> Option<u32> {
    let i = pc.checked_sub(RAM_ORIGIN)? / 4;
    (i >= 3 && i % 2 == 1).then(|| (i - 3) / 2)
}

/// The slot a refused run stopped at: where its `RX_RUN` call faulted.
pub fn refused_at(e: &EmuError) -> Option<u32> {
    match *e {
        EmuError::DelegationFrame { pc, .. }
        | EmuError::OutOfBounds { pc, .. }
        | EmuError::Misaligned { pc, .. }
        | EmuError::DelegationCallTooLong { pc, .. } => slot_of(pc),
        _ => None,
    }
}

/// A program's kind: its name before its parameters.
pub fn kind(name: &str) -> &str {
    name.split('(').next().unwrap_or(name)
}

/// A program's variant: its name but its numbers, so that one program a
/// position, a piece, a successor size or a first merge stands for those
/// its counts and positions tell apart.
pub fn variant(name: &str) -> String {
    name.chars().filter(|c| !c.is_ascii_digit()).collect()
}

/// One `RX_RUN` call as the tracer recorded it: its frame's address and
/// words, and each RAM word its ops accessed, `(before, after)`.
#[derive(Debug)]
pub struct RxCall {
    pub at: u32,
    pub frame: [u32; 4],
    pub words: BTreeMap<u32, (u32, u32)>,
}

/// Every `RX_RUN` call of `traces`, in order: its `RX_IO` entries, the
/// frame's first, then one an op, each word an op accesses at its address,
/// read and written (`docs/spec/rx.md` §7), every other word `ABSENT`, at
/// address 0, which no lane has.
pub fn rx_calls(traces: &FamilyTraces) -> Vec<RxCall> {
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
pub fn sigma(r: &Record<Fp>) -> [Fp; 8] {
    seal_of(seal::LEDGER, &r.lanes())
}

/// `lanes` as RAM words from `at`, each lane its low word, then its high.
pub fn put_lanes(out: &mut BTreeMap<u32, u32>, at: u32, lanes: &[Fp]) {
    for (j, x) in lanes.iter().enumerate() {
        let v = x.to_u64();
        let a = at + 8 * j as u32;
        out.insert(a, v as u32);
        out.insert(a + 4, (v >> 32) as u32);
    }
}

/// The frame slot `s` reads: `START`'s and `FINISH`'s the image's, `FINISH`
/// run empty where `finish` does not hold; every other the plan's.
pub fn frame_of(vm: &Vm, plan: &Plan, s: usize, finish: bool) -> [u32; 4] {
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
            [e.rpc as u32, count, FINISH_DATA, 0]
        }
        s => plan.frames[s - 1].words(),
    }
}

/// What slot `s`'s program stores natively in the laid-out run of `plan`,
/// word by word, and its name: `START` the prover's frames, then `Σ_0`; a
/// phase call `Σ′` at `LEDGER_OUT`; a `FLIP` the `Σ′` it found at
/// `LEDGER_IN`; `FINISH`, where it runs, the journal behind its length
/// word; a slot past the last call nothing.
pub fn native_stores(vm: &Vm, plan: &Plan, s: usize, finish: bool) -> (String, BTreeMap<u32, u32>) {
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
            let words = public_io_words(&plan.run.journal.as_ref().unwrap().to_bytes());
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
pub fn hold(vm: &Vm, plan: &Plan, rx: &[RxCall], finish: bool) -> BTreeMap<String, usize> {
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
pub fn blank() -> Record<Fp> {
    Record::from_lanes(&[Fp::ZERO; Record::<Fp>::LANES])
}

/// A native run watched: every call the watcher was shown, `seen[j]` the
/// run's call `j + 1` (`START`, call 0, is the plan's), with the lanes it
/// ran on; and the run's verdict.
pub struct Watched {
    pub seen: Vec<Call>,
    pub result: Result<Run, Refusal>,
}

/// The leaf of `input` over `items` in `vm`'s class and layout, natively,
/// lane `lane` of call `at`'s data moved by one where `edit` is
/// `Some((at, lane))`: a prover's lie in that call's advice.
pub fn watched(
    vm: &Vm,
    input: &NodeInput,
    items: &[Item],
    closings: &[Closing],
    edit: Option<(usize, usize)>,
) -> Watched {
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
    let mut runner = Runner::new(t.layout, input, items);
    runner.watch = Some(watch);
    let result = runner.run(input, &t.leaf, items, closings);
    let seen = seen.take();
    Watched { seen, result }
}

/// `seen` with each call's record the `R` the next call with data begins
/// with: the record the call left, as the native run lays it out for the
/// next (`docs/spec/recursion.md` §2.4, §6.5). The last's stays blank.
pub fn with_records(seen: &[Call]) -> Vec<Call> {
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
pub fn placeholder() -> NodeJournal {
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
pub fn lay_calls(vm: &Vm, input: &NodeInput, calls: &[Call]) -> Plan {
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
        journal: Some(placeholder()),
        lists: NodeLists::default(),
        calls: run,
    };
    lay(&vm.table, run).unwrap_or_else(|e| panic!("the calls lay out: {e:?}"))
}

/// Where a run stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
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
pub fn differential(
    vm: &Vm,
    input: &NodeInput,
    items: &[Item],
    closings: &[Closing],
    edit: Option<(usize, usize)>,
    values: bool,
) -> (Verdict, BTreeMap<String, usize>, Option<Plan>) {
    let w = watched(vm, input, items, closings, edit);
    match w.result {
        Ok(run) => {
            let plan = lay(&vm.table, run).unwrap_or_else(|e| panic!("the run lays out: {e:?}"));
            let (rx, execution) = vm.trace(input, &plan.advice, true);
            assert_eq!(
                execution.io.output,
                plan.run.journal.as_ref().unwrap().to_bytes(),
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
pub fn firsts(calls: &[Call]) -> Vec<(String, usize)> {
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
