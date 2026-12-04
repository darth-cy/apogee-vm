//! Whole calls (`docs/spec/rx.md` §7): a call's `RX_ARITH` and `RX_CHAL`
//! entries fill one shard of each. A call of exactly `h` entries fits and one
//! more is refused under a tracer; a streaming recorder hands its buffer over
//! short where a call would not fit, the profile keeps the calls and the plan
//! replays the flushes; and a streamed guest's shards are the plan's and the
//! archived buffer's cut, the archive keeping the calls across its file.

use super::*;
use crate::{Keep, ShardChunk, StreamingRun};
use program::{DecodedTables, VmConfig};
use trace::{plan_shards, FrameSlice, MemoryState};

/// The height of every RX family here: the menu's least for them, and
/// `RX_ARITH`'s default.
const H: u32 = 1 << 16;

/// `RX_RUN`'s four families at [`H`]. No derivation gives it for the programs
/// the first two tests run, whose `RX_ARITH` tables hold `H` ops or more: a
/// call reaches `H` entries only under a config built by hand.
fn rx_config() -> VmConfig {
    VmConfig {
        families: [
            family::RX_IO,
            family::RX_ARITH,
            family::RX_CHAL,
            family::RX_ROUNDS,
        ]
        .map(|f| (f, H))
        .to_vec(),
        bytecode_size_words: family::DEFAULT_BYTECODE_SIZE_WORDS,
    }
}

/// No decoded tables: nothing here routes a cycle, the calls running through
/// `delegate` and their entries pushed by hand.
fn no_tables() -> DecodedTables {
    DecodedTables {
        code_version: family::CODE_VERSION,
        families: Vec::new(),
    }
}

/// Install a recorder over `config`, keeping `memory`, in `machine`.
fn record<'a>(
    machine: &mut Machine<'a>,
    tables: &'a DecodedTables,
    config: &VmConfig,
    memory: Keep,
) {
    machine.recorder = Some(Recorder::new(tables, config, memory));
}

/// The call running ops `prog … prog + count − 1` over [`DATA`], as
/// `delegate` answers it: its invocation, entries and all.
fn invoke(machine: &mut Machine, prog: u32, count: u32) -> Invocation {
    for (w, word) in (0..).zip([prog, count, DATA, 0]) {
        machine.set_word(FRAMES + 4 * w, word);
    }
    machine
        .delegate(ecall::RX_RUN, family::RX_IO, 0, FRAMES as u64)
        .expect("a call within a shard runs")
}

/// Where `RX_ARITH`'s buffer is among `recorder`'s.
fn arith_at(recorder: &Recorder) -> usize {
    recorder
        .traces
        .delegations
        .iter()
        .position(|t| t.family == family::RX_ARITH)
        .expect("RX_ARITH's buffer")
}

/// A chunk's entries.
fn held(chunk: &ShardChunk) -> &trace::DelegationTrace {
    chunk.calls.as_ref().expect("a delegation chunk")
}

/// A call of exactly `h` `RX_ARITH` entries fits a shard; one of `h + 1` is
/// refused under a tracer, by name, before anything of it is recorded, and
/// runs untraced: the refusal is the tracer's. `RX_CHAL`'s entries are held
/// to the same rule.
#[test]
fn a_call_of_exactly_h_fits_and_one_more_is_refused() {
    let image = image(vec![vec![konst(1, 0); H as usize + 1]]);
    assert_eq!(program::rx_check(&image), Ok(()), "derivation admits it");
    let io = no_io();
    let (tables, config) = (no_tables(), rx_config());
    let mut machine = Machine::new(&image, &io);
    record(
        &mut machine,
        &tables,
        &config,
        Keep::Streaming(MemoryState::new()),
    );
    let fits = call(&mut machine, 0, H).expect("a call of exactly h entries fits");
    assert_eq!(fits.arith.len(), H as usize);
    assert_eq!(
        call(&mut machine, 0, H + 1),
        Err(EmuError::DelegationCallTooLong {
            pc: 0,
            family: family::RX_ARITH,
            rows: H as u64 + 1,
            height: H,
        })
    );
    let mut untraced = Machine::new(&image, &io);
    let runs = call(&mut untraced, 0, H + 1).expect("untraced, the call runs");
    assert_eq!(runs.arith.len(), H as usize + 1);

    let recorder = machine.recorder.as_ref().expect("a recorder");
    assert!(
        recorder.ready.is_empty() && recorder.traces.delegations.iter().all(|t| t.is_empty()),
        "rx_run answers a call; nothing records it but the recorder's push"
    );
    let chal = |n: usize| RxEntries {
        chal: vec![ChalCarry::default(); n],
        ..RxEntries::default()
    };
    assert_eq!(recorder.rx_whole(0, &chal(H as usize)), Ok(()));
    assert_eq!(
        recorder.rx_whole(0, &chal(H as usize + 1)),
        Err(EmuError::DelegationCallTooLong {
            pc: 0,
            family: family::RX_CHAL,
            rows: H as u64 + 1,
            height: H,
        })
    );
}

/// A streaming recorder pushes each call's `RX_ARITH` entries whole: a call
/// that would not fit what is left of a shard hands the buffer over short
/// first, so a call of exactly `h` after one fills a shard of its own, two
/// chunks in one call — the second kept full, the call suspended, until the
/// first is taken — and a call filling what is left hands over a full
/// one. The indices count the flushes, the profile keeps the calls, and the
/// plan replays the flushes over them: four shards, where `⌈rows/h⌉` is
/// three. A whole run's recorder hands nothing over, keeps the same profile,
/// and its buffer cut by the plan's rule is each chunk, entry for entry.
#[test]
fn a_whole_call_flushes_its_buffer_first_and_the_plan_replays_the_flushes() {
    let image = image(vec![vec![konst(1, 0); H as usize]]);
    let io = no_io();
    let (tables, config) = (no_tables(), rx_config());
    let mut streamed = Machine::new(&image, &io);
    record(
        &mut streamed,
        &tables,
        &config,
        Keep::Streaming(MemoryState::new()),
    );
    let mut whole = Machine::new(&image, &io);
    record(
        &mut whole,
        &tables,
        &config,
        Keep::Whole(MemoryEventLog::new()),
    );
    let h = H as usize;
    let counts = [3, H, 5, H - 5, 1];
    // Each call's chunks, as (index, entries), in the order handed over, and
    // how many times the call was suspended at a flush onto the shard it had
    // handed over already, which the caller then took
    // (`docs/spec/streaming.md` §4).
    let mut steps: Vec<Vec<(u32, usize)>> = Vec::new();
    let mut suspended: Vec<usize> = Vec::new();
    let mut chunks: Vec<ShardChunk> = Vec::new();
    for (k, n) in counts.into_iter().enumerate() {
        let cycle = 10 + k as u64;
        let mut handed: Vec<ShardChunk> = Vec::new();
        let mut stops = 0;
        for machine in [&mut streamed, &mut whole] {
            let invocation = invoke(machine, 0, n);
            let recorder = machine.recorder.as_mut().expect("a recorder");
            let at = arith_at(recorder);
            for unit in 0..recorder.rx_units(family::RX_ARITH, &invocation) {
                let flush =
                    recorder.push_rx_unit(at, family::RX_ARITH, cycle, &invocation, &[], &[], unit);
                if let Some(flush) = flush {
                    let taken = std::mem::take(&mut recorder.ready);
                    assert_eq!(taken.len(), 1, "one shard of the family waits");
                    handed.extend(taken);
                    stops += 1;
                    recorder.perform(flush);
                }
            }
        }
        let recorder = streamed.recorder.as_mut().expect("a recorder");
        handed.extend(std::mem::take(&mut recorder.ready));
        steps.push(handed.iter().map(|c| (c.index, held(c).len())).collect());
        suspended.push(stops);
        chunks.extend(handed);
    }
    assert_eq!(
        steps,
        [vec![], vec![(0, 3), (1, h)], vec![], vec![(2, h)], vec![]]
    );
    assert_eq!(
        suspended,
        [0, 1, 0, 0, 0],
        "the call of exactly a shard after a short one fills a second shard of the family, \
         which waits for the first to be taken"
    );
    let recorder = streamed.recorder.as_mut().expect("a recorder");
    let tail = recorder.flush_partial();
    assert_eq!(
        tail.iter()
            .map(|c| (c.family, c.index, held(c).len()))
            .collect::<Vec<_>>(),
        [(family::RX_ARITH, 3, 1)]
    );
    chunks.extend(tail);
    assert!(chunks
        .iter()
        .all(|c| c.family == family::RX_ARITH && c.rows.is_empty()));

    let profile = recorder.profile();
    let calls: Vec<u64> = counts.iter().map(|&n| n as u64).collect();
    assert_eq!(calls.iter().sum::<u64>().div_ceil(H as u64), 3);
    assert_eq!(
        profile.whole_calls,
        [(family::RX_ARITH, calls), (family::RX_CHAL, Vec::new())]
    );
    assert_eq!(
        plan_shards(&profile, &config).shards,
        [
            (family::RX_IO, 0),
            (family::RX_ARITH, 4),
            (family::RX_CHAL, 0),
            (family::RX_ROUNDS, 0)
        ]
    );

    let kept = whole.recorder.as_ref().expect("a recorder");
    assert!(kept.ready.is_empty(), "a whole run hands nothing over");
    assert_eq!(kept.profile(), profile);
    let buffer = kept
        .traces
        .delegation(family::RX_ARITH)
        .expect("RX_ARITH's buffer");
    for chunk in &chunks {
        let (entries, index) = (held(chunk), chunk.index);
        let cut = FrameSlice::shard(buffer, index, h);
        assert_eq!(cut.cycles(), &entries.cycle[..], "shard {index}");
        for k in 0..ArithCarry::LEN {
            assert_eq!(cut.carry(k), &entries.carry[k][..], "shard {index}");
        }
        // The streaming prover's fill reads a chunk as its own shard 0.
        assert_eq!(FrameSlice::shard(entries, 0, h).len(), entries.len());
    }
    assert!(FrameSlice::shard(buffer, 4, h).is_empty());
}

/// A guest calling `RX_RUN` once for each entry of `calls`, running program
/// `calls[k]` of `programs` whole from that program's frame, then exiting 0:
/// `li a7, RX_RUN`, then `lui a0, frame` and `ecall` a call.
fn guest(programs: Vec<Vec<RxRecord>>, calls: &[usize]) -> ProgramImage {
    let (a0, a7) = (10, 17);
    let addi = |rd: u32, rs1: u32, imm: u32| imm << 20 | rs1 << 15 | rd << 7 | 0x13;
    let frame = |p: usize| FRAMES + 0x1000 * p as u32;
    let mut code = vec![addi(a7, 0, ecall::RX_RUN)];
    for &p in calls {
        code.extend([frame(p) | a0 << 7 | 0x37, 0x73]);
    }
    code.extend([addi(a7, 0, ecall::EXIT), addi(a0, 0, 0), 0x73]);
    let segment = |vaddr: u32, words: &[u32]| Segment {
        vaddr,
        mem_len: 4 * words.len() as u32,
        bytes: words.iter().flat_map(|w| w.to_le_bytes()).collect(),
    };
    let mut segments = vec![segment(guest_memory::RAM_ORIGIN, &code)];
    let mut rpc = 0;
    for (p, program) in programs.iter().enumerate() {
        let len = program.len() as u32;
        segments.push(segment(frame(p), &[rpc, len, DATA, 0]));
        rpc += len;
    }
    ProgramImage {
        entry: guest_memory::RAM_ORIGIN,
        segments,
        slot_base: guest_memory::RAM_ORIGIN,
        slots: code
            .iter()
            .flat_map(|&word| {
                let first = Slot::Instruction {
                    word,
                    compressed: false,
                };
                [first, Slot::MidInstruction]
            })
            .collect(),
        delegations: vec![ecall::RX_RUN],
        rx: programs,
    }
}

/// A streamed guest's `RX_ARITH` shards are its calls' flushes: programs of
/// 30,000 and 10,000 ops, called A, A, B, A, A at the default `2^16`, fill
/// shards of 60,000, 40,000 and 30,000 entries, three where `⌈rows/h⌉` is
/// two, the first two handed over mid-run at the calls that would not fit.
/// The chunks are the plan's, family by family, and the archived buffer's
/// cut, entry for entry, no call in two; the two runs' profiles agree, and
/// the archive keeps the calls across its file, rebuilding them from the
/// buffer.
#[test]
fn a_streamed_guests_whole_call_shards_are_the_plans_and_the_archives() {
    let (a, b) = (30_000usize, 10_000usize);
    let image = guest(
        vec![vec![konst(1, 0); a], vec![konst(2, 0); b]],
        &[0, 0, 1, 0, 0],
    );
    let io = no_io();
    let (tables, config) = program::decode_program(&image, &program::ProgramParams::defaults())
        .expect("derivation admits the guest");
    assert!(config.families.contains(&(family::RX_ARITH, H)));

    let mut run = StreamingRun::new(&image, &io, &tables, &config).expect("a run");
    let (mut chunks, mut stops) = (Vec::new(), 0);
    loop {
        let ready = run.next_shards().expect("the guest streams");
        if ready.is_empty() {
            break;
        }
        stops += 1;
        chunks.extend(ready);
    }
    let (tail, done) = run.finish().expect("the guest exits");
    chunks.extend(tail);
    let (traces, log, profile, execution) =
        trace_run(&image, &io, &tables, &config).expect("the guest traces");
    assert_eq!(execution.exit_code, 0);
    assert_eq!(done.profile, profile, "the two runs' profiles");
    assert_eq!(done.execution, execution);
    let calls = [a, a, b, a, a].map(|n| n as u64).to_vec();
    assert_eq!(
        profile.whole_calls,
        [(family::RX_ARITH, calls), (family::RX_CHAL, Vec::new())]
    );

    for (f, n) in plan_shards(&profile, &config).shards {
        let filled = chunks.iter().filter(|c| c.family == f).count();
        assert_eq!(filled, n as usize, "{}", program::family_name(f));
    }
    let arith: Vec<&ShardChunk> = chunks
        .iter()
        .filter(|c| c.family == family::RX_ARITH)
        .collect();
    assert_eq!(
        arith
            .iter()
            .map(|c| (c.index, held(c).len()))
            .collect::<Vec<_>>(),
        [(0, 60_000), (1, 40_000), (2, 30_000)]
    );
    assert_eq!(((4 * a + b) as u64).div_ceil(H as u64), 2);
    assert!(stops >= 2, "the executor stopped {stops} times");

    let buffer = traces
        .delegation(family::RX_ARITH)
        .expect("RX_ARITH's buffer");
    for chunk in &arith {
        let (entries, index) = (held(chunk), chunk.index);
        let cut = FrameSlice::shard(buffer, index, H as usize);
        assert_eq!(cut.cycles(), &entries.cycle[..], "shard {index}");
        for k in 0..ArithCarry::LEN {
            assert_eq!(cut.carry(k), &entries.carry[k][..], "shard {index}");
        }
    }
    for pair in arith.windows(2) {
        let (before, after) = (held(pair[0]), held(pair[1]));
        assert_ne!(
            before.cycle.last(),
            after.cycle.first(),
            "a call in two shards"
        );
    }

    let archive = TraceArchive::from_execution(
        traces,
        log,
        profile.clone(),
        execution.io,
        io.advice.clone(),
        PhaseTiming { wall_nanos: 0 },
    );
    let mut bytes = Vec::new();
    archive.export(&mut bytes).expect("exporting into memory");
    let back = TraceArchive::import(&bytes[..]).expect("the archive reads back");
    assert_eq!(back.cycle_profile(), &profile);
}
