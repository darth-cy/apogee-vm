//! The committed guests, executed by the emulator, against what the host
//! computes: each guest's journal recomputed here from its inputs, so every
//! check runs everywhere with no second executor to install.
//!
//! The check that a misaligned access is a named fatal error in both paths is
//! here, and so is the check that `opcodes` really executes every instruction
//! it claims to.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::{image, instr_at, io, preprocess, traced, TRACED};
use emulator::{run, run_bounded, trace_run, EmuError, StreamingRun};
use loader::Slot;
use test_support::{to_hex, Rng};

/// `fib` reads its `n` out of the public input window and leaves its term in
/// the journal, so the committed record is both of its public values and a
/// proof binds the pair (`docs/spec/public-values.md` §1).
#[test]
fn fib_commits_the_recorded_value() {
    let (input, output) = common::fib_record();
    let execution = run(&image("fib"), &io(&input)).unwrap();
    assert_eq!(execution.exit_code, 0);
    assert_eq!(to_hex(&execution.io.output), to_hex(&output));
    assert_eq!(
        to_hex(&execution.io.input),
        to_hex(&input),
        "the window's contents are the statement's public input"
    );
}

// ---------------------------------------------------------------------------
// The public values and the advice region, executed
// ---------------------------------------------------------------------------

/// The public input `guests/public-io` reads for `advice`: the advice's length
/// and the checksum it must have (`guests/public-io/src/main.rs`).
fn public_io_input(advice: &[u8]) -> Vec<u8> {
    let mut sum = 0u32;
    for (i, byte) in advice.iter().enumerate() {
        sum = sum.wrapping_add((*byte as u32).wrapping_mul(i as u32 + 1));
    }
    let mut input = (advice.len() as u32).to_le_bytes().to_vec();
    input.extend_from_slice(&sum.to_le_bytes());
    input
}

fn sample_advice() -> Vec<u8> {
    (0..20u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// The whole mechanism, executed: the guest reads its public input with
/// ordinary loads, checks its advice against it, and leaves its result in the
/// journal — which the executor reads back out of the window at exit
/// (`docs/spec/public-values.md`).
#[test]
fn public_io_reads_its_windows_and_commits_a_journal() {
    let advice = sample_advice();
    let guest = common::with_advice(&public_io_input(&advice), &advice);
    let execution = run(&image("public-io"), &guest).unwrap();
    assert_eq!(execution.exit_code, 0, "the guest accepted its advice");

    // The journal is the checksum, then the first eight advice bytes; its
    // byte length is what word 0 of the window carries, so a journal of 12
    // bytes reads back as 12 bytes and not as three zero-padded words.
    let mut want = public_io_input(&advice)[4..].to_vec();
    want.extend_from_slice(&advice[..8]);
    assert_eq!(to_hex(&execution.io.output), to_hex(&want));
    assert_eq!(execution.io.output.len(), 12);

    // The statement's public input is the window's payload, whether or not the
    // guest looked — here it did.
    assert_eq!(execution.io.input, public_io_input(&advice));
}

/// Advice is unbound, so the guest is what stands in for the binding: a run
/// whose advice does not check against its public input publishes nothing.
#[test]
fn public_io_refuses_advice_its_public_input_does_not_commit_to() {
    let advice = sample_advice();
    let input = public_io_input(&advice);

    let mut swapped = advice.clone();
    swapped[0] ^= 0xFF;
    let execution = run(&image("public-io"), &common::with_advice(&input, &swapped)).unwrap();
    assert_eq!(execution.exit_code, 62, "the checksum did not match");
    assert!(
        execution.io.output.is_empty(),
        "a refused run published a journal"
    );

    // A permutation is refused too: the checksum is position-dependent.
    let mut rotated = advice.clone();
    rotated.swap(0, 1);
    let execution = run(&image("public-io"), &common::with_advice(&input, &rotated)).unwrap();
    assert_eq!(execution.exit_code, 62);

    // And a different length is refused before the checksum is even taken.
    let short = &advice[..advice.len() - 1];
    let execution = run(&image("public-io"), &common::with_advice(&input, short)).unwrap();
    assert_eq!(execution.exit_code, 61);
}

/// **No advice means no advice region**, so a guest that asks for advice it
/// was not given takes the fatal `OutOfBounds` rather than reading zeros
/// (`docs/spec/public-values.md` §6). A prover that supplies nothing loses its
/// own trace, which is the right cost.
#[test]
fn asking_for_advice_that_was_not_supplied_is_fatal() {
    let guest = common::with_advice(&public_io_input(&[]), &[]);
    match run(&image("public-io"), &guest) {
        Err(EmuError::OutOfBounds { addr, .. }) => assert_eq!(
            addr,
            constants::guest_memory::ADVICE_ORIGIN as u64,
            "the fatal read is the region's length word"
        ),
        other => panic!("a run with no advice gave {other:?}"),
    }
}

/// A public input longer than the window that would carry it is refused before
/// the first cycle, by name: no statement could hold it
/// (`docs/spec/public-values.md` §3).
#[test]
fn a_public_input_too_long_for_its_window_is_refused_by_name() {
    let payload = constants::guest_memory::PUBLIC_PAYLOAD_BYTES as usize;
    // The ceiling itself runs; one byte more does not.
    let guest = common::with_advice(&vec![7u8; payload], &[]);
    assert!(matches!(
        run(&image("public-io"), &guest),
        Ok(_) | Err(EmuError::OutOfBounds { .. })
    ));
    let guest = common::with_advice(&vec![7u8; payload + 1], &[]);
    assert_eq!(
        run(&image("public-io"), &guest),
        Err(EmuError::PublicInputTooLong { len: payload + 1 })
    );
}

/// One core: the tracing path is the plain path plus a recorder, so both
/// report the same execution, bit for bit.
/// The cap counts cycles exactly: a run of `n` cycles finishes under a cap of
/// `n` as it does unbounded, and under `n − 1` stops with the cap's error, the
/// streaming tracer at the same cycle as the untraced run.
#[test]
fn a_run_finishes_under_a_cap_of_its_cycles_and_stops_under_one_less() {
    let image = image("fib");
    let io = io(&common::input_of("fib"));
    let whole = run(&image, &io).unwrap();
    let n = whole.cycle_count;
    assert_eq!(run_bounded(&image, &io, n), Ok(whole));
    let stopped = Err(EmuError::CycleLimit { limit: n - 1 });
    assert_eq!(run_bounded(&image, &io, n - 1), stopped);
    let (tables, config) = preprocess(&image);
    let mut stream = StreamingRun::new_bounded(&image, &io, &tables, &config, n - 1).unwrap();
    let streamed = loop {
        match stream.next_shards() {
            Ok(chunks) if chunks.is_empty() => panic!("the capped stream reached exit"),
            Ok(_) => {}
            Err(e) => break Err(e),
        }
    };
    assert_eq!(streamed, stopped);
}

#[test]
fn run_and_trace_run_are_one_execution() {
    for name in TRACED {
        let t = traced(name);
        let plain = run(&t.image, &io(&common::input_of(name))).unwrap();
        assert_eq!(plain, t.execution, "{name}");
    }
}

#[test]
fn heap_churns_the_allocator_and_commits_the_host_values() {
    let n = 40u32;
    let squares: Vec<u32> = (0..n).map(|i| i.wrapping_mul(i)).collect();
    let rows: Vec<Vec<u8>> = (0..n)
        .map(|i| (0..(i % 13) as u8).collect::<Vec<u8>>())
        .filter(|r| r.len().is_multiple_of(2))
        .collect();
    let want: Vec<u8> = [
        squares.iter().fold(0u32, |a, s| a.wrapping_add(*s)),
        squares.iter().fold(0u32, |a, s| a.wrapping_add(s ^ 0x5555)),
        rows.iter().map(|r| r.len() as u32).sum(),
        rows.iter()
            .flatten()
            .fold(0u32, |a, b| a.wrapping_mul(31).wrapping_add(*b as u32)),
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();

    let execution = run(&image("heap"), &io(&n.to_le_bytes())).unwrap();
    assert_eq!(execution.exit_code, 0);
    assert_eq!(to_hex(&execution.io.output), to_hex(&want));
}

/// The host's own recomputation of `atomics`' cells, against the emulator's:
/// every AMO's write and every value it returns, in the journal's order.
#[test]
fn atomics_computes_its_cells() {
    let n: u32 = 37;
    let fold = |acc: u32, value: u32| acc.wrapping_mul(31).wrapping_add(value);
    let (mut sum, mut last, mut mixed, mut masked, mut flags) = (0u32, 0u32, 0u32, u32::MAX, 0u32);
    let (mut low, mut high, mut steps) = (i32::MAX, 0u32, 1u32);
    let (mut signed_high, mut unsigned_low) = (i32::MIN, u32::MAX);
    let mut old = 0u32;
    let fold64 = |acc: u64, value: u64| acc.wrapping_mul(31).wrapping_add(value);
    let mut wide = [0u64, 0, 0, u64::MAX, 0, 1];
    let (mut wide_low, mut wide_high) = (i64::MAX, i64::MIN);
    let (mut wide_ulow, mut wide_uhigh) = (u64::MAX, 0u64);
    let mut wide_old = 0u64;
    for i in 0..n {
        let x = i.wrapping_mul(0x9e37_79b9);
        old = fold(old, sum);
        sum = sum.wrapping_add(x);
        old = fold(old, last);
        last = x;
        old = fold(old, mixed);
        mixed ^= x;
        old = fold(old, masked);
        masked &= !(1 << (i % 32));
        old = fold(old, flags);
        flags |= 1 << (x >> 27);
        old = fold(old, low as u32);
        low = low.min(x as i32);
        old = fold(old, signed_high as u32);
        signed_high = signed_high.max(x as i32);
        old = fold(old, high);
        high = high.max(x);
        old = fold(old, unsigned_low);
        unsigned_low = unsigned_low.min(x ^ 0x5555_5555);
        steps = steps.wrapping_mul(3).wrapping_add(1);
        let y = (x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ i as u64;
        let returned = [
            wide[0],
            wide[1],
            wide[2],
            wide[3],
            wide[4],
            wide_low as u64,
            wide_high as u64,
            wide_ulow,
            wide_uhigh,
        ];
        for v in returned {
            wide_old = fold64(wide_old, v);
        }
        wide[0] = wide[0].wrapping_add(y);
        wide[1] = y;
        wide[2] ^= y;
        wide[3] &= !(1 << (i % 64));
        wide[4] |= 1 << (y >> 58);
        wide_low = wide_low.min(y as i64);
        wide_high = wide_high.max(y as i64);
        wide_ulow = wide_ulow.min(y);
        wide_uhigh = wide_uhigh.max(y);
        wide[5] = wide[5].wrapping_mul(3).wrapping_add(1);
    }
    high ^= signed_high as u32;
    sum = sum.wrapping_add(unsigned_low);
    let mut want: Vec<u8> = [
        sum, last, mixed, masked, flags, low as u32, high, steps, old,
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();
    let cells =
        wide.iter()
            .copied()
            .chain([wide_low as u64, wide_high as u64, wide_ulow, wide_uhigh]);
    want.extend(cells.fold(0, fold64).to_le_bytes());
    want.extend(wide_old.to_le_bytes());

    let execution = run(&image("atomics"), &io(&n.to_le_bytes())).unwrap();
    assert_eq!(execution.exit_code, 0);
    assert_eq!(to_hex(&execution.io.output), to_hex(&want));
}

#[test]
fn the_rvc_fixture_runs() {
    let execution = run(&image("rvc-dense"), &io(&7u32.to_le_bytes())).unwrap();
    assert_eq!(execution.exit_code, 0);
    let word =
        |i: usize| u32::from_le_bytes(execution.io.output[4 * i..4 * i + 4].try_into().unwrap());
    assert_eq!(word(0), 46, "rvc_exec(7) and norvc_exec(7) agree on 46");
    assert_eq!(word(2), 2 * word(1));
}

/// `echo` is the bump allocator's fixture, and this is the allocator running:
/// the advice region reaches the journal 64 bytes at a time through a
/// heap-allocated buffer, so a real allocation and a real copy stand between
/// the two regions.
///
/// Nothing binds advice, so this journal is a byte string the prover chose —
/// the one shape `docs/spec/public-values.md` §6 tells a real program not to
/// have, and exactly why this guest is a fixture and not a program.
///
/// Exit 0 carries the guest's own assertions besides, the four-byte-aligned
/// allocation among them: a panicking guest exits 101 and keeps whatever it
/// had already committed, so the pair — the status and the journal — is what
/// says the run finished.
#[test]
fn echo_copies_its_advice_into_the_journal_through_the_heap() {
    let advice: Vec<u8> = (0..100u8)
        .map(|i| i.wrapping_mul(7).wrapping_add(3))
        .collect();
    let execution = run(&image("echo"), &common::with_advice(&[], &advice)).unwrap();
    assert_eq!(execution.exit_code, 0);
    assert_eq!(to_hex(&execution.io.output), to_hex(&advice));
}

/// The 87 RV64IMA mnemonics, from the ISA manual's tables rather than from
/// `crates/isa`.
const MNEMONICS: [&str; 87] = [
    "lui",
    "auipc",
    "jal",
    "jalr",
    "beq",
    "bne",
    "blt",
    "bge",
    "bltu",
    "bgeu",
    "lb",
    "lh",
    "lw",
    "lbu",
    "lhu",
    "sb",
    "sh",
    "sw",
    "addi",
    "slti",
    "sltiu",
    "xori",
    "ori",
    "andi",
    "slli",
    "srli",
    "srai",
    "add",
    "sub",
    "sll",
    "slt",
    "sltu",
    "xor",
    "srl",
    "sra",
    "or",
    "and",
    "fence",
    "ecall",
    "ebreak",
    "mul",
    "mulh",
    "mulhsu",
    "mulhu",
    "div",
    "divu",
    "rem",
    "remu",
    "lr.w",
    "sc.w",
    "amoswap.w",
    "amoadd.w",
    "amoxor.w",
    "amoand.w",
    "amoor.w",
    "amomin.w",
    "amomax.w",
    "amominu.w",
    "amomaxu.w",
    "ld",
    "lwu",
    "sd",
    "addiw",
    "slliw",
    "srliw",
    "sraiw",
    "addw",
    "subw",
    "sllw",
    "srlw",
    "sraw",
    "mulw",
    "divw",
    "divuw",
    "remw",
    "remuw",
    "lr.d",
    "sc.d",
    "amoswap.d",
    "amoadd.d",
    "amoxor.d",
    "amoand.d",
    "amoor.d",
    "amomin.d",
    "amomax.d",
    "amominu.d",
    "amomaxu.d",
];

/// `opcodes` executes every instruction but `ebreak` in mode 0 — and
/// `ebreak` in mode 1 — and every instruction of its compressed block, all
/// of them compressed.
#[test]
fn opcodes_executes_every_instruction() {
    let t = traced("opcodes");
    let mut executed = BTreeSet::new();
    let mut pcs = BTreeSet::new();
    for trace in &t.traces.families {
        for pc in &trace.pc {
            executed.insert(instr_at(&t.image, *pc).mnemonic());
            pcs.insert(*pc);
        }
    }
    let missing: Vec<&str> = MNEMONICS
        .iter()
        .filter(|m| **m != "ebreak" && !executed.contains(*m))
        .copied()
        .collect();
    assert!(missing.is_empty(), "opcodes never executes {missing:?}");
    assert_eq!(executed.len(), 86, "{executed:?}");

    let out = &t.execution.io.output;
    assert_eq!(
        out.len(),
        32,
        "the journal is the six blocks' folds and the compressed block's bounds"
    );
    let word = |i: usize| u32::from_le_bytes(out[4 * i..4 * i + 4].try_into().unwrap());
    let (begin, end) = (word(6), word(7));
    assert!(
        end > begin + 60,
        "the compressed block is {} bytes",
        end - begin
    );
    let mut pc = begin;
    let mut count = 0;
    while pc < end {
        match t.image.slot_at(pc) {
            Some(Slot::Instruction {
                compressed: true, ..
            }) => {}
            other => panic!("{pc:#x} in the compressed block is {other:?}"),
        }
        assert!(
            pcs.contains(&pc),
            "the compressed instruction at {pc:#x} never ran"
        );
        pc += 2;
        count += 1;
    }
    assert!(count >= 40, "only {count} compressed instructions");

    let e = run(&t.image, &io(&1u32.to_le_bytes())).unwrap_err();
    let EmuError::Ebreak { pc } = e else {
        panic!("mode 1 stopped with {e:?}")
    };
    assert_eq!(instr_at(&t.image, pc).mnemonic(), "ebreak");
}

/// Each misaligned access — `lw`, `sw`, `lh`, `sh`, `lr.w`,
/// `sc.w`, `amoadd.w`, `ld`, `amoadd.d` — is the named fatal error in `run` and in
/// `trace_run`, at the instruction that made it, and `trace_run` hands back
/// no trace.
#[test]
fn a_misaligned_access_is_a_named_fatal_error_in_both_paths() {
    let image = image("opcodes");
    let (tables, config) = preprocess(&image);
    for (mode, mnemonic, width) in [
        (2u32, "lw", 4),
        (3, "sw", 4),
        (4, "lh", 2),
        (5, "sh", 2),
        (6, "lr.w", 4),
        (7, "sc.w", 4),
        (8, "amoadd.w", 4),
        (9, "ld", 8),
        (10, "amoadd.d", 8),
    ] {
        let guest = io(&mode.to_le_bytes());
        let plain = run(&image, &guest).unwrap_err();
        let traced = trace_run(&image, &guest, &tables, &config).unwrap_err();
        assert_eq!(plain, traced, "{mnemonic}: the two paths disagree");
        let EmuError::Misaligned { pc, addr, width: w } = plain else {
            panic!("{mnemonic}: stopped with {plain:?}, not a misaligned access")
        };
        assert_eq!(instr_at(&image, pc).mnemonic(), mnemonic);
        assert_eq!(w, width, "{mnemonic}");
        assert_ne!(addr % width as u64, 0, "{mnemonic}: {addr:#x} is aligned");
        assert!(plain.to_string().contains("misaligned"), "{plain}");
    }
}

/// **The recorded public input is what the host supplied, not what the guest
/// read.**
///
/// `heap` takes its four-byte `n` out of the window and never the four after
/// it, and both runs record all eight. The statement's public input is the
/// *window's* contents: the binding is that the window held those bytes, not
/// that anybody read them (`docs/spec/public-values.md` §9). A window is not a
/// cursor, and how far a guest got is guest state the statement has no room
/// for.
#[test]
fn the_recorded_public_input_is_what_the_host_supplied() {
    let mut window = 40u32.to_le_bytes().to_vec();
    window.extend_from_slice(&[0xde, 0xad, 0xbe, 0xef]);
    let guest = io(&window);
    let image = image("heap");
    let plain = run(&image, &guest).unwrap();
    assert_eq!(plain.io.input, window);
    let (tables, config) = preprocess(&image);
    let (.., traced) = trace_run(&image, &guest, &tables, &config).unwrap();
    assert_eq!(traced.io.input, window);
}

// ---------------------------------------------------------------------------
// Falcon-512 verification, executed
// ---------------------------------------------------------------------------

/// A Falcon-512 case in the SDK's advised forms: a key, a message, a context
/// and a signature.
type Case = (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>);

/// The case of v1.2's encodings `pk` and `sig`, converted as a host converts
/// them, or the conversion's refusal of a key's or a signature's length or
/// header.
fn advised(pk: &[u8], msg: &[u8], context: &[u8], sig: &[u8]) -> Result<Case, &'static str> {
    let key = apogee_falcon512::key_advice(pk)?.to_vec();
    let signature = apogee_falcon512::signature_advice(sig)?;
    Ok((key, msg.to_vec(), context.to_vec(), signature))
}

/// The bit after the last one in `stream`, its bytes MSB first: where a
/// stream of codewords, each ending in a one, ends.
fn stream_end(stream: &[u8]) -> usize {
    let i = stream.iter().rposition(|&b| b != 0).expect("a one");
    8 * i + 8 - stream[i].trailing_zeros() as usize
}

/// `guests/precompiles` over `cases` and the trie scenarios `tries`, after its
/// other calls at their fewest: a zero leaf, the zero arrays' norm once, and a
/// long trie program of one step. Each case's key and signature, then each
/// one's message and context. Eight cases of short messages and contexts fill
/// the public input window.
fn precompiles_run(cases: &[Case], tries: &[Vec<u8>]) -> Result<emulator::Execution, EmuError> {
    let mut input = [
        1u32.to_le_bytes().as_slice(),
        &[0u8; 64],
        &[0u8; 3 * 1024],
        &0u32.to_le_bytes(),
    ]
    .concat();
    input.extend((cases.len() as u32).to_le_bytes());
    for (key, _, _, signature) in cases {
        input.extend(key);
        input.extend((signature.len() as u32).to_le_bytes());
        input.extend(signature);
    }
    for (_, message, context, _) in cases {
        for field in [message, context] {
            input.extend((field.len() as u32).to_le_bytes());
            input.extend(field);
        }
    }
    let advice = common::precompiles_advice(1, tries);
    run(&image("precompiles"), &common::with_advice(&input, &advice))
}

/// Every one of `cases` verifies: the guest exits 0, a 1 journaled a case.
fn falcon_verifies(cases: &[Case]) {
    let execution = precompiles_run(cases, &[]).unwrap();
    assert_eq!(execution.exit_code, 0);
    let journal = execution.io.output;
    assert_eq!(journal[journal.len() - cases.len()..], vec![1; cases.len()]);
}

/// How a Falcon-512 case ends its execution: a panic, exit 101, or the
/// decode call's refusal of a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Failure {
    Panic,
    Refused,
}

/// How `case`, run alone, ends the execution; a panic if it does not.
fn falcon_failure(case: Case) -> Failure {
    match precompiles_run(&[case], &[]) {
        Ok(e) if e.exit_code == 101 => Failure::Panic,
        Err(EmuError::DelegationFrame { detail, .. }) if detail.starts_with("falcon512_decode") => {
            Failure::Refused
        }
        other => panic!("the case does not end the execution: {other:?}"),
    }
}

/// The host library's signatures, under keys from two fixed seeds, over
/// messages of 0, 64 and 200 bytes under contexts of 0, 25 and 255 bytes,
/// verify: new ones each run, its signing randomized.
#[test]
fn falcon512_verifies_apogee_falcon512_signatures() {
    let mut cases = Vec::new();
    for seed in [[0x5a; 32], [0xc3; 32]] {
        let (sk, pk) = apogee_falcon512::keygen(seed);
        for (len, context) in [(0, 0), (64, 25), (200, 255)] {
            let bytes = |len: usize, k: u8| -> Vec<u8> {
                (0..len)
                    .map(|i| (i as u8).wrapping_mul(k) ^ seed[0])
                    .collect()
            };
            let (msg, context) = (bytes(len, 29), bytes(context, 53));
            let sig = apogee_falcon512::sign(&sk, &msg, &context);
            cases.push(advised(&pk, &msg, &context, &sig).unwrap());
        }
    }
    falcon_verifies(&cases);
}

/// A host library signature of a 64-byte message under a 25-byte context,
/// drawn until its stream ends inside a word, altered one way a case, each
/// ending its own execution: a bit of the message, of the salt and of the
/// context flipped, the key another seed's, which K and so HashToPoint hash
/// too, and the signature a word longer, its last byte 1, which verifies but
/// is not the length the input gives, all panics; the key's first
/// coefficient `2^14 − 1`, at least `q`, `s2`'s stream all zeros, no
/// coefficient ending within 16 zeros, a one just after the stream's end, in
/// its last word, and 512 coefficients of size 2047, 24 bits each, past 5,000
/// bits, the decode call's refusals; and a bit of the stream flipped, or the
/// signature a word short, either, as the stream can decode to other
/// coefficients or to none, or end elsewhere. The header of a key or a
/// signature changed, or either a byte short, the host's conversion refuses.
#[test]
fn falcon512_refuses_each_alteration() {
    use apogee_falcon512::{key_advice, signature_advice};
    use Failure::{Panic, Refused};
    let (sk, pk) = apogee_falcon512::keygen([0x5a; 32]);
    let (_, other) = apogee_falcon512::keygen([0xc3; 32]);
    let msg: Vec<u8> = (0..64).map(|i| (i as u8).wrapping_mul(29)).collect();
    let context = b"apogee/tests/falcon512/v1".to_vec();
    let (sig, end) = loop {
        let sig = apogee_falcon512::sign(&sk, &msg, &context);
        let end = stream_end(&sig[41..]);
        if !end.is_multiple_of(32) {
            break (sig, end);
        }
    };
    let flip = |bytes: &[u8], at: usize, bit: u32| {
        let mut bytes = bytes.to_vec();
        bytes[at] ^= 1 << bit;
        bytes
    };
    assert_eq!(
        key_advice(&flip(&pk, 0, 1)),
        Err("a public key's header is 0x09")
    );
    assert_eq!(key_advice(&pk[..896]), Err("a public key is 897 bytes"));
    assert_eq!(
        signature_advice(&flip(&sig, 0, 4)),
        Err("a signature's header is 0x39")
    );
    assert_eq!(
        signature_advice(&sig[..665]),
        Err("a signature is 666 bytes")
    );

    let case = advised(&pk, &msg, &context, &sig).unwrap();
    let altered = |alter: &dyn Fn(&mut Case)| {
        let mut case = case.clone();
        alter(&mut case);
        case
    };
    let cases = [
        (altered(&|c| c.1[16] ^= 1), Some(Panic)),
        (altered(&|c| c.3[17] ^= 1 << 3), Some(Panic)),
        (altered(&|c| c.2[24] ^= 1), Some(Panic)),
        (
            altered(&|c| c.0 = key_advice(&other).unwrap().to_vec()),
            Some(Panic),
        ),
        (altered(&|c| c.3.extend([0, 0, 0, 1])), Some(Panic)),
        (
            altered(&|c| {
                c.0[0] = 0xff;
                c.0[1] |= 0xfc;
            }),
            Some(Refused),
        ),
        (altered(&|c| c.3[40..].fill(0)), Some(Refused)),
        (
            altered(&|c| c.3[40 + end / 8] |= 0x80 >> (end % 8)),
            Some(Refused),
        ),
        (
            altered(&|c| {
                c.3.truncate(40);
                c.3.extend([0x7f, 0, 1].repeat(512));
            }),
            Some(Refused),
        ),
        (altered(&|c| c.3[140] ^= 1 << 5), None),
        (altered(&|c| c.3.truncate(c.3.len() - 4)), None),
    ];
    for (k, (case, want)) in cases.into_iter().enumerate() {
        let failure = falcon_failure(case);
        assert!(
            want.is_none_or(|want| failure == want),
            "case {k}: {failure:?}"
        );
    }
}

/// The SDK's verifier agrees with the other implementations on
/// `tools/falcon512/vectors.json`, each key and signature converted as a host
/// converts them. Every signature there verifies under its context: two each
/// from the Rust, JavaScript and Python libraries. The conversion refuses the
/// malformed signature under `0x29` and the one a byte short; every other
/// malformed case ends its own execution, including the two a lenient
/// decoder would pass: negative zero, and a one bit after the last
/// coefficient, inside its byte. The decode call refuses those and the key's
/// coefficient `2^14 − 1`. The guest panics at `padding_byte_bit`, whose one
/// is in the stream's byte 620, the first of the word after the one holding
/// its last bit, 4,954: the signature verifies, but is a word shorter than
/// the advice. The SDK panics at the rest.
#[test]
fn falcon512_agrees_with_every_implementation() {
    let vectors: serde_json::Value =
        serde_json::from_str(include_str!("../../../tools/falcon512/vectors.json"))
            .expect("the vectors are JSON");
    let section = |name: &str| vectors[name].as_array().expect("a section").clone();
    let case = |v: &serde_json::Value| {
        let field = |k: &str| test_support::hex_to_bytes(v[k].as_str().expect("hex")).expect("hex");
        advised(
            &field("pk"),
            &field("msg"),
            &field("context"),
            &field("sig"),
        )
    };
    let signatures = section("signatures");
    assert_eq!(signatures.len(), 6);
    let cases: Vec<Case> = signatures.iter().map(|v| case(v).unwrap()).collect();
    falcon_verifies(&cases);
    let malformed = section("malformed");
    assert_eq!(malformed.len(), 8);
    for v in &malformed {
        let name = v["case"].as_str().expect("a name");
        let want = match name {
            "header_0x29" | "one_byte_short" => {
                assert!(case(v).is_err(), "{name}");
                continue;
            }
            "negative_zero" | "last_byte_bit" | "key_coefficient_16383" => Failure::Refused,
            _ => Failure::Panic,
        };
        assert_eq!(falcon_failure(case(v).unwrap()), want, "{name}");
    }
}

// ---------------------------------------------------------------------------
// The SDK's trie, executed
// ---------------------------------------------------------------------------

/// A table of `k`-byte keys and `v`-byte values, and a batch over it.
struct Batch {
    k: usize,
    v: usize,
    table: Vec<(Vec<u8>, Vec<u8>)>,
    inserts: Vec<(Vec<u8>, Vec<u8>)>,
    sets: Vec<(Vec<u8>, Vec<u8>)>,
    removes: Vec<Vec<u8>>,
}

impl Batch {
    /// `table` of `k`-byte keys, each with a value of `v` random bytes, and a
    /// batch inserting `inserts`, setting the next `sets` keys of `table` to
    /// new values and removing the `removes` after them.
    fn new(
        rng: &mut Rng,
        (k, v): (usize, usize),
        table: &[Vec<u8>],
        inserts: &[Vec<u8>],
        (sets, removes): (usize, usize),
    ) -> Batch {
        let mut valued = |keys: &[Vec<u8>]| -> Vec<(Vec<u8>, Vec<u8>)> {
            keys.iter()
                .map(|key| (key.clone(), rng.next_bytes(v)))
                .collect()
        };
        Batch {
            k,
            v,
            table: valued(table),
            inserts: valued(inserts),
            sets: valued(&table[..sets]),
            removes: table[sets..sets + removes].to_vec(),
        }
    }

    /// The batch as `guests/precompiles` reads a trie scenario, where its
    /// proof begins, and the root `tools/mpt` gives the table after it. The
    /// guest opens every key the batch sets or removes and each insert's
    /// witness, all on the table before the batch.
    fn scenario(&self) -> (Vec<u8>, usize, apogee_mpt::Digest) {
        let mut trie = apogee_mpt::Trie::new(self.k);
        for (key, value) in &self.table {
            trie.insert(key, apogee_mpt::leaf(key, value));
        }
        let mut opened: BTreeSet<Vec<u8>> = self.removes.iter().cloned().collect();
        opened.extend(self.sets.iter().map(|(key, _)| key.clone()));
        if !trie.is_empty() {
            opened.extend(self.inserts.iter().map(|(key, _)| trie.witness(key)));
        }
        let opened: Vec<Vec<u8>> = opened.into_iter().collect();
        let values: BTreeMap<&Vec<u8>, &Vec<u8>> =
            self.table.iter().map(|(key, value)| (key, value)).collect();
        let word = |n: usize| (n as u32).to_le_bytes();
        let mut out = [word(self.k), word(self.v), word(opened.len())].concat();
        for key in &opened {
            out.extend(key);
            out.extend(values[key]);
        }
        let proof = out.len();
        out.extend(trie.proof(&opened));
        out.extend(trie.root().iter().flat_map(|lane| lane.to_le_bytes()));
        for edits in [&self.inserts, &self.sets] {
            out.extend(word(edits.len()));
            for (key, value) in edits {
                out.extend(key);
                out.extend(value);
                trie.insert(key, apogee_mpt::leaf(key, value));
            }
        }
        out.extend(word(self.removes.len()));
        for key in &self.removes {
            out.extend(key);
            trie.remove(key);
        }
        (out, proof, trie.root())
    }
}

/// `n` distinct keys by `draw`.
fn keys(rng: &mut Rng, n: usize, draw: impl Fn(&mut Rng) -> Vec<u8>) -> Vec<Vec<u8>> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    while out.len() < n {
        let key = draw(rng);
        if seen.insert(key.clone()) {
            out.push(key);
        }
    }
    out
}

/// A table of 40 four-byte keys, 36 with the top bit set and `0x10` to
/// `0x13`, and a batch inserting four keys, setting five and removing three
/// and then `0x10`: the one key it touches under the branch over `0x10` to
/// `0x13`, which the remove leaves with two opaque children.
fn four_byte_batch(rng: &mut Rng) -> Batch {
    let drawn = keys(rng, 40, |rng| {
        let mut key = rng.next_bytes(4);
        key[0] |= 0x80;
        key
    });
    let mut table = drawn[..36].to_vec();
    table.splice(8..8, (0x10..0x14).map(|b| vec![0, 0, 0, b]));
    Batch::new(rng, (4, 8), &table, &drawn[36..], (5, 4))
}

/// `guests/precompiles` streamed on `input`, its public input, and the trie
/// scenarios `tries`, each shard dropped as it fills: the execution, and its
/// `MPT_ROOT` calls, its profile's `MPT` rows, one a call.
fn trie_calls(input: &[u8], tries: &[Vec<u8>]) -> (emulator::Execution, u64) {
    let image = image("precompiles");
    let (tables, config) = preprocess(&image);
    let io = common::with_advice(input, &common::precompiles_advice(1, tries));
    let mut run = emulator::StreamingRun::new(&image, &io, &tables, &config).unwrap();
    while !run.next_shards().unwrap().is_empty() {}
    let (_, streamed) = run.finish().unwrap();
    let (_, calls) = streamed
        .profile
        .counts
        .into_iter()
        .find(|&(family, _)| family == constants::family::MPT)
        .expect("the profile counts every family");
    (streamed.execution, calls)
}

/// Each trie scenario's root in `guests/precompiles`' journal is the root
/// `tools/mpt` gives its table after its batch: an empty table taking
/// inserts; a table the batch does not touch, its proof the root alone; four-
/// and forty-byte keys, the longer ones sharing their first 32 bytes in three
/// groups so their crit bits pass 256, each table a few dozen keys under
/// inserts, sets and removes; every key of a table removed, its proof no
/// sibling; one key of two removed, the other an opaque root; and 2,100
/// four-byte keys, each opened and set, whose program of 4,199 ops is over
/// the 4,096 a call may have. `Trie::root` splits that one at its root branch,
/// its halves some 2,100 ops each, so each of its two roots is three calls:
/// its halves' and one hashing the two.
#[test]
fn the_sdk_trie_opens_and_edits_tables_as_tools_mpt_does() {
    let mut rng = Rng::new(0x0517);
    let prefixes: Vec<Vec<u8>> = (0..3).map(|_| rng.next_bytes(32)).collect();
    let forty = keys(&mut rng, 34, |rng| {
        let prefix = &prefixes[rng.next_u64() as usize % 3];
        [prefix.as_slice(), &rng.next_bytes(8)].concat()
    });
    let small = keys(&mut rng, 10, |rng| rng.next_bytes(4));
    let wide = keys(&mut rng, 2_100, |rng| rng.next_bytes(4));
    let batches = [
        Batch::new(&mut rng, (4, 8), &[], &small[..5], (0, 0)),
        Batch::new(&mut rng, (4, 4), &small[..6], &[], (0, 0)),
        four_byte_batch(&mut rng),
        Batch::new(&mut rng, (40, 24), &forty[..30], &forty[30..], (4, 4)),
        Batch::new(&mut rng, (4, 4), &small[..6], &[], (0, 6)),
        Batch::new(&mut rng, (4, 8), &small[6..8], &[], (0, 1)),
        Batch::new(&mut rng, (4, 4), &wide, &[], (wide.len(), 0)),
    ];
    let (tries, roots): (Vec<Vec<u8>>, Vec<apogee_mpt::Digest>) = batches
        .iter()
        .map(|batch| {
            let (bytes, _, root) = batch.scenario();
            (bytes, root)
        })
        .unzip();
    // The public input `precompiles_run` lays out, with no Falcon-512 case.
    let input = precompiles_run(&[], &[]).unwrap().io.input;
    let (e, calls) = trie_calls(&input, &tries);
    assert_eq!(e.exit_code, 0);
    let (_, others) = trie_calls(&input, &tries[..tries.len() - 1]);
    assert_eq!(calls - others, 2 * 3, "the 2,100 keys' two roots");
    let journaled = &e.io.output[e.io.output.len() - 64 * roots.len()..];
    for (i, root) in roots.iter().enumerate() {
        let want: Vec<u8> = root.iter().flat_map(|lane| lane.to_le_bytes()).collect();
        assert_eq!(
            to_hex(&journaled[64 * i..64 * i + 64]),
            to_hex(&want),
            "scenario {i}"
        );
    }
}

/// A proof altered is refused, the guest panicking where the proof as made
/// opens: a sibling's digest a bit off opens to another root, and the first
/// sibling's word owned past the last key is never taken.
#[test]
fn a_trie_proof_altered_does_not_open() {
    let mut rng = Rng::new(0x0517);
    let batch = four_byte_batch(&mut rng);
    let (bytes, proof, _) = batch.scenario();
    let s = u32::from_le_bytes(bytes[proof..proof + 4].try_into().unwrap()) as usize;
    let m = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
    assert!(s > 1, "the batch has siblings");
    let mut digest = bytes.clone();
    digest[proof + 4 + 4 * s + 64 + 9] ^= 0x10;
    let mut word = bytes.clone();
    let at = proof + 4;
    let w = u32::from_le_bytes(word[at..at + 4].try_into().unwrap());
    word[at..at + 4].copy_from_slice(&(w % 512 + 512 * m).to_le_bytes());
    for (scenario, exit, what) in [
        (bytes, 0, "the proof as made"),
        (digest, 101, "a sibling's digest"),
        (word, 101, "a sibling's word"),
    ] {
        let e = precompiles_run(&[], &[scenario]).unwrap();
        assert_eq!(e.exit_code, exit, "{what}");
    }
}
