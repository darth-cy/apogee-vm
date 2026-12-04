//! The statements the proving suites prove. Test-only.
//!
//! - `guests/addsub`, built from source, decoded with its execution family at
//!   `2^20` rows — the timestamp channel's floor — and everything else at
//!   `2^16`, traced into an archive.
//! - `guests/control`'s, the same way, with its three execution families —
//!   add/sub, jump/branch/slt and mul/div — at `2^20`.
//! - `guests/alu`'s, with all four of its execution families — those three
//!   and bitwise — at `2^20`.
//! - `guests/mem`'s, with six — add/sub, jump/branch/slt, mul/div and the
//!   three memory-op families — at `2^20`. Its rows touch RAM, so it has a
//!   `ZERO_WINDOWS` shard.
//! - `guests/shards`', with add/sub and jump/branch/slt at `2^20`. Its add/sub
//!   family runs past `2^20` cycles, so it has **two shards of one family** —
//!   and it touches no RAM, so it has a family the config carries and no shard
//!   proves.
//! - `guests/fib`'s, with the six execution families its dev build runs —
//!   add/sub, jump/branch/slt, bitwise, mul/div and the two memory-op
//!   families of its stack traffic — at `2^20`, on a step count of the
//!   caller's (`fib_io`): a run as long as asked, its add/sub, jump/branch
//!   and word-access families filling one `2^20` shard about every 44,000,
//!   62,000 and 31,000 steps.
//! - **the driver**, a recursion node's driver (`docs/spec/recursion.md` §2.2)
//!   with `POSEIDON2` in `RX_RUN`'s place: `lui`, `addi` and `ecall` alone,
//!   with every family at `2^16`, `ADD_SUB_LUI_AUIPC` in its compact form
//!   (`docs/spec/add-sub.md` §6), so every shard of its statement is `2^16`
//!   rows or fewer.
//! - `guests/rx-chain` and `guests/rx-ops`, which call `RX_RUN`
//!   (`docs/spec/rx.md`), each cycle-owning family at `2^20` and the rest,
//!   RX's four among them, at `2^16`, each on its one input (`rx_io`).
//!
//! Every guest here but the driver is built from `guests/` by
//! `test_support::guest_elf`. The driver is written here word by word, with
//! its declaration record: compiled code holds the word forms that derivation
//! refuses at the compact height (`docs/spec/program.md` §5).
//! `crates/checker`'s and `crates/verifier`'s suites include this module too,
//! and depend on `test-support` for it.

#![allow(dead_code)]

use constants::{delegation, ecall, family, guest_memory};
use emulator::{trace_run, GuestIo};
use loader::load_elf;
use program::{decode_program, ProgramParams};
use prover::{Program, ProverSetup, StreamingReport};
use trace::{IoStreams, PhaseTiming, TraceArchive};
use verifier_core::{runs_of, BlockProof, Kind, Opening, PublicInputs, ShardProof};

/// The execution family's height: `2^20`, the smallest a family carrying a
/// timestamp obligation can have (`docs/spec/lookup.md` §3).
pub const ADD_VARS: u32 = 20;

/// Every other family's, and the RAM windows': `2^16`. The image of `addsub`
/// ends far below `4·2^16`.
pub const WINDOW_VARS: u32 = 16;

/// `guests/addsub`'s exit status: its result less the 42 it must be, so 0,
/// the only status with a proof (`docs/spec/proof.md` §6).
pub const RESULT: u32 = 0;

/// `guests/alu`'s exit status: its checks counted less the 144 there are.
pub const ALU_RESULT: u32 = 0;

/// `guests/control`'s exit status: its checks counted less the 17 there are.
pub const CONTROL_RESULT: u32 = 0;

/// `guests/mem`'s exit status: its checks counted less the 66 there are.
pub const MEM_RESULT: u32 = 0;

/// `guests/shards`' exit status: its checks counted less the 2 there are.
pub const SHARDS_RESULT: u32 = 0;

/// Guest `name`'s ELF, built from `guests/`.
pub fn fixture(name: &str) -> Vec<u8> {
    test_support::guest_elf(name)
}

pub fn elf() -> Vec<u8> {
    fixture("addsub")
}

/// Every family at `2^16` but `executed`, at `2^20`.
fn heights(executed: &[u32]) -> ProgramParams {
    let mut heights = [1 << WINDOW_VARS; family::COUNT as usize];
    for f in executed {
        heights[*f as usize] = 1 << ADD_VARS;
    }
    ProgramParams {
        heights,
        ..ProgramParams::defaults()
    }
}

pub fn params() -> ProgramParams {
    heights(&[family::ADD_SUB_LUI_AUIPC])
}

/// `control`'s heights: its three execution families at `2^20` — the
/// shifts that build its 64-bit constants are `MUL_DIV`'s.
pub fn control_params() -> ProgramParams {
    heights(&[
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::MUL_DIV,
    ])
}

/// `alu`'s heights: all four of its execution families at `2^20`.
pub fn alu_params() -> ProgramParams {
    heights(&[
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::BITWISE,
        family::MUL_DIV,
    ])
}

/// `mem`'s heights: all six of its execution families at `2^20`, `MUL_DIV`
/// for the shifts that build its 64-bit constants.
pub fn mem_params() -> ProgramParams {
    heights(&[
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::MUL_DIV,
        family::MEM_WORD,
        family::MEM_SUBWORD,
        family::ATOMICS,
    ])
}

/// `shards`' heights: both of its execution families at `2^20`.
pub fn shards_params() -> ProgramParams {
    heights(&[family::ADD_SUB_LUI_AUIPC, family::JUMP_BRANCH_SLT])
}

/// `fib`'s heights: the six execution families its dev build runs at `2^20`,
/// a step 24 add/sub rows, 17 jump/branch, 34 word accesses and one bitwise,
/// and mul/div and the subword accesses a few rows of its setup.
pub fn fib_params() -> ProgramParams {
    heights(&[
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::BITWISE,
        family::MUL_DIV,
        family::MEM_WORD,
        family::MEM_SUBWORD,
    ])
}

fn program_of(name: &str, params: &ProgramParams) -> Program {
    let image = load_elf(&fixture(name)).unwrap_or_else(|e| panic!("{name} loads: {e:?}"));
    let (tables, config) =
        decode_program(&image, params).unwrap_or_else(|e| panic!("{name} decodes: {e}"));
    Program {
        image,
        tables,
        config,
    }
}

pub fn program() -> Program {
    program_of("addsub", &params())
}

pub fn control_program() -> Program {
    program_of("control", &control_params())
}

pub fn alu_program() -> Program {
    program_of("alu", &alu_params())
}

pub fn mem_program() -> Program {
    program_of("mem", &mem_params())
}

pub fn shards_program() -> Program {
    program_of("shards", &shards_params())
}

pub fn fib_program() -> Program {
    program_of("fib", &fib_params())
}

/// `guests/public-io`, which reads its public input and its
/// advice with ordinary loads and writes its journal with ordinary stores
/// (`docs/spec/public-values.md`). Its execution families at `2^20`, the rest
/// at `2^16`.
pub fn public_io_program() -> Program {
    program_of(
        "public-io",
        &heights(&[
            family::ADD_SUB_LUI_AUIPC,
            family::JUMP_BRANCH_SLT,
            family::BITWISE,
            family::MUL_DIV,
            family::MEM_WORD,
            family::MEM_SUBWORD,
        ]),
    )
}

/// `guests/precompiles`, which calls the six precompiles: its execution
/// families at `2^20`, the rest — its eleven delegation families among them —
/// at `2^16`.
pub fn precompiles_program() -> Program {
    program_of(
        "precompiles",
        &heights(&[
            family::ADD_SUB_LUI_AUIPC,
            family::JUMP_BRANCH_SLT,
            family::BITWISE,
            family::MUL_DIV,
            family::MEM_WORD,
            family::MEM_SUBWORD,
        ]),
    )
}

pub fn public_io_setup() -> ProverSetup {
    ProverSetup::new(public_io_program()).expect("public-io registers")
}

/// The eight public input bytes `guests/public-io` reads: the advice's length
/// and the checksum it must have.
pub fn public_io_input(advice: &[u8]) -> Vec<u8> {
    let mut sum = 0u32;
    for (i, byte) in advice.iter().enumerate() {
        sum = sum.wrapping_add((*byte as u32).wrapping_mul(i as u32 + 1));
    }
    let mut input = (advice.len() as u32).to_le_bytes().to_vec();
    input.extend_from_slice(&sum.to_le_bytes());
    input
}

/// The journal `guests/public-io` commits for `advice`: the checksum, then the
/// first eight advice bytes.
pub fn public_io_journal(advice: &[u8]) -> Vec<u8> {
    let mut out = public_io_input(advice)[4..].to_vec();
    out.extend_from_slice(&advice[..8.min(advice.len())]);
    out
}

/// The post-execution archive of one `guests/public-io` run on `advice`, with
/// the public input that advice checks against.
pub fn public_io_archive(program: &Program, advice: &[u8]) -> TraceArchive {
    let io = GuestIo {
        input: public_io_input(advice),
        advice: advice.to_vec(),
    };
    let (traces, log, profile, execution) =
        trace_run(&program.image, &io, &program.tables, &program.config).expect("the guest traces");
    assert_eq!(execution.exit_code, 0, "the guest accepted its advice");
    assert_eq!(
        execution.io.output,
        public_io_journal(advice),
        "the journal is what the guest committed"
    );
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        IoStreams {
            input: execution.io.input,
            output: execution.io.output,
        },
        io.advice,
        PhaseTiming { wall_nanos: 0 },
    )
}

/// The post-execution archive of `addsub`'s one run.
pub fn archive(program: &Program) -> TraceArchive {
    trace(program, RESULT)
}

/// The post-execution archive of `control`'s one run.
pub fn control_archive(program: &Program) -> TraceArchive {
    trace(program, CONTROL_RESULT)
}

/// The post-execution archive of `alu`'s one run.
pub fn alu_archive(program: &Program) -> TraceArchive {
    trace(program, ALU_RESULT)
}

/// The post-execution archive of `mem`'s one run.
pub fn mem_archive(program: &Program) -> TraceArchive {
    trace(program, MEM_RESULT)
}

/// The post-execution archive of `shards`' one run.
pub fn shards_archive(program: &Program) -> TraceArchive {
    trace(program, SHARDS_RESULT)
}

/// A run with no input and no hint, which must exit with `status`.
pub fn trace(program: &Program, status: u32) -> TraceArchive {
    let io = GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    };
    let (traces, log, profile, execution) =
        trace_run(&program.image, &io, &program.tables, &program.config).expect("the guest traces");
    assert_eq!(execution.exit_code, status as i32);
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        IoStreams {
            input: execution.io.input,
            output: execution.io.output,
        },
        Vec::new(),
        PhaseTiming { wall_nanos: 0 },
    )
}

/// The post-execution archive of one run of `program` on `io`, whatever it
/// exits with: pass 1, which fixes the statement before its block is proved.
pub fn archive_of(program: &Program, io: &GuestIo) -> TraceArchive {
    let (traces, log, profile, execution) =
        trace_run(&program.image, io, &program.tables, &program.config).expect("the guest traces");
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        IoStreams {
            input: execution.io.input,
            output: execution.io.output,
        },
        io.advice.clone(),
        PhaseTiming { wall_nanos: 0 },
    )
}

/// The kinds of the statement `setup` proves on `io`, in statement order,
/// the order its execution fills its shards in (`docs/spec/proof.md` §1.2):
/// each position's family's circuit's kind.
pub fn statement_kinds(setup: &ProverSetup, io: &GuestIo) -> Vec<Kind> {
    let archive = archive_of(&setup.program, io);
    prover::statement_inputs(setup, &archive)
        .expect("the statement")
        .order
        .iter()
        .map(|&f| Kind::of_family(&setup.vk, f).expect("a config family"))
        .collect()
}

/// Each position's memory roots, its proof's first two outputs: the fixed
/// statement order's record chain and closing read them beside the
/// statement, which lists none (`docs/spec/proof.md` §1.1); K-shard stage 4
/// replaces both with the cursor's.
pub fn roots_of(block: &BlockProof) -> Vec<[field::Fp2; 2]> {
    block
        .shards
        .iter()
        .map(|p| [p.outputs[0], p.outputs[1]])
        .collect()
}

/// **The one proving path's backpressure, for the suites.**
///
/// `prover::prove_block_streaming` proves at most this many shards at once,
/// so it is what bounds a suite's peak (`docs/spec/streaming.md` §5): the
/// default, `prover::DEFAULT_MAX_IN_FLIGHT`, as for all proving. A suite's
/// ignore reason that quotes a peak at 4 in flight was measured before the
/// default moved. The block does not depend on it — `tests/streaming.rs`
/// proves the bytes equal at 1 and 8 — so no test's assertion rests on the
/// number.
pub const IN_FLIGHT: usize = prover::DEFAULT_MAX_IN_FLIGHT;

/// A run with nothing on any stream: what every committed guest but
/// `public-io` takes.
pub fn empty_io() -> GuestIo {
    GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    }
}

/// `guests/fib`'s run of `steps` steps: its public input, the count as a
/// `u32`, and no advice.
pub fn fib_io(steps: u32) -> GuestIo {
    GuestIo {
        input: steps.to_le_bytes().to_vec(),
        advice: Vec::new(),
    }
}

/// `guests/public-io`'s run over `advice`, with the public input that advice
/// checks against.
pub fn public_io_io(advice: &[u8]) -> GuestIo {
    GuestIo {
        input: public_io_input(advice),
        advice: advice.to_vec(),
    }
}

/// `K` where a suite's batches do not matter: the ceiling, so a small
/// statement is one batch (`docs/spec/proof.md` §5.1).
pub const WHOLE: u32 = verifier_core::MAX_BATCH_SHARDS;

/// `K` of one: every shard opened alone.
pub const ALONE: u32 = 1;

/// **Prove one execution as a block, the way this repository proves.**
///
/// `prover::prove_block_streaming` at [`IN_FLIGHT`], its shards opened in
/// runs of [`WHOLE`]; a test that asserts other batches takes [`streamed_k`].
/// The archived path, `prover::prove_block`, serves `checker`'s column-fill
/// suites and `checker::TamperHarness` through its per-shard component, and
/// `tests/block.rs` alone proves a whole block through it, to hold the two
/// paths' bytes equal (`docs/spec/streaming.md` §6).
pub fn streamed(setup: &ProverSetup, io: &GuestIo) -> BlockProof {
    streamed_k(setup, io, WHOLE)
}

/// [`streamed`], its shards opened in runs of `k`, on any machine: a test's
/// way to a block of several batches from a small statement
/// (`docs/spec/proof.md` §5.1).
pub fn streamed_k(setup: &ProverSetup, io: &GuestIo, k: u32) -> BlockProof {
    streamed_k_at(setup, io, k, 0)
}

/// [`streamed_k`] at `layer`. Every suite proves an app's block, at layer 0,
/// but the one that holds a block to the layer it was proved at
/// (`docs/spec/proof.md` §2).
pub fn streamed_k_at(setup: &ProverSetup, io: &GuestIo, k: u32, layer: u32) -> BlockProof {
    let mut batches = prover::Collect::default();
    let summary = prover::prove_block_streaming(setup, io, k, IN_FLIGHT, &mut batches, layer)
        .expect("the block proves");
    let report = summary.report.clone();
    let block = batches.into_block(&summary);
    assert_eq!(report.k, k, "the report's K is the one given");
    in_bounds(&block, &report);
    block
}

/// The report's bounds: the shards in flight, both passes at the bound
/// given, one batch counted per opening, and the batches the runs of its
/// `K`.
fn in_bounds(block: &BlockProof, report: &StreamingReport) {
    assert!(
        report.peak_in_flight <= IN_FLIGHT,
        "{} shards in flight above the bound {IN_FLIGHT}",
        report.peak_in_flight
    );
    assert_eq!(
        (report.pass1_max_in_flight, report.pass2_max_in_flight),
        (IN_FLIGHT, IN_FLIGHT),
        "both passes at the bound given"
    );
    assert_eq!(
        report.batches,
        block.openings.len(),
        "one batch per opening"
    );
    let ranges: Vec<[u32; 2]> = block.openings.iter().map(|o| [o.start, o.end]).collect();
    assert_eq!(
        ranges,
        runs_of(block.shards.len() as u32, report.k),
        "the batches are the runs of K"
    );
    assert!(
        report.held_shards <= 2 * report.k as usize,
        "{} proved shards held, past the pause rule's 2K",
        report.held_shards
    );
}

/// The statement, its shard proofs, and each shard's opening: the opening of
/// the batch of that shard alone, `[p, p + 1)` for its position `p`, which is
/// what `verifier::verify_shard` takes with it (`docs/spec/proof.md` §5.1).
///
/// A `BlockProof` carries all three, in statement order, so a suite that
/// verifies loose shards takes them from the block rather than from a second
/// proving run (`docs/spec/proof.md` §1.3). It is proved at one shard a batch
/// ([`ALONE`]), and this asserts the batches.
pub fn streamed_shards(
    setup: &ProverSetup,
    io: &GuestIo,
) -> (PublicInputs, Vec<ShardProof>, Vec<Opening>) {
    let block = streamed_k(setup, io, ALONE);
    let openings = block
        .openings
        .into_iter()
        .enumerate()
        .map(|(p, batch)| {
            assert_eq!(
                [batch.start, batch.end],
                [p as u32, p as u32 + 1],
                "batch {p} is not shard {p} alone"
            );
            batch.opening
        })
        .collect();
    (block.statement, block.shards, openings)
}

pub fn setup() -> ProverSetup {
    ProverSetup::new(program()).expect("addsub registers")
}

pub fn control_setup() -> ProverSetup {
    ProverSetup::new(control_program()).expect("control registers")
}

pub fn alu_setup() -> ProverSetup {
    ProverSetup::new(alu_program()).expect("alu registers")
}

pub fn mem_setup() -> ProverSetup {
    ProverSetup::new(mem_program()).expect("mem registers")
}

pub fn shards_setup() -> ProverSetup {
    ProverSetup::new(shards_program()).expect("shards registers")
}

pub fn fib_setup() -> ProverSetup {
    ProverSetup::new(fib_program()).expect("fib registers")
}

// ---------------------------------------------------------------------------
// The driver
// ---------------------------------------------------------------------------

/// The driver's calls, `K`: a node's slots (`docs/spec/recursion.md` §2.2),
/// here each a `POSEIDON2` permutation.
pub const DRIVER_CALLS: u32 = 64;

/// Call 0's frame. It is in RAM window 0, which reaches `0x4_0000` at the
/// window height `2^16`, and past the driver's last file-backed byte. So every
/// frame word is 0 until a call writes it, and the driver touches no zero
/// window. Its `%lo` is `−2048`, so the `addi` that forms it carries out of
/// both words.
pub const DRIVER_FRAMES: u32 = 0x2_0800;

/// The distance from one call's frame to the next one's: half a frame, 16 of
/// its 32 words. Call `i` permutes call `i − 1`'s lanes 8–15 and eight lanes
/// of 0, so every call reads what the one before it wrote.
pub const DRIVER_STRIDE: u32 = 64;

/// The driver's exit status.
pub const DRIVER_RESULT: u32 = 0;

const A0: u32 = 10;
const A7: u32 = 17;
const ECALL: u32 = 0x0000_0073;

/// `lui rd, imm20`.
fn lui(rd: u32, imm20: u32) -> u32 {
    (imm20 << 12) | (rd << 7) | 0x37
}

/// `addi rd, rs1, imm`.
fn addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x13
}

/// The driver's words from `RAM_ORIGIN`: a node's driver
/// (`docs/spec/recursion.md` §2.2) with `POSEIDON2` in `RX_RUN`'s place.
///
/// ```text
/// lui  a0, %hi(FRAMES);  addi a0, a0, %lo(FRAMES)
/// addi a7, x0, POSEIDON2;  ecall                 call 0
/// addi a0, a0, STRIDE;     ecall                 calls 1 … K − 1
/// addi a7, x0, 93;  addi a0, x0, 0;  ecall       exit 0
/// ```
///
/// `a0` and `a7` survive each call (`docs/spec/precompiles.md` §1). There is
/// no `crt0`, no stack and no word form. Every instruction is
/// `ADD_SUB_LUI_AUIPC`'s, `2K + 5` rows.
pub fn driver_words(calls: u32) -> Vec<u32> {
    let hi = (DRIVER_FRAMES + 0x800) >> 12;
    let lo = DRIVER_FRAMES.wrapping_sub(hi << 12) as i32;
    let mut words = vec![
        lui(A0, hi),
        addi(A0, A0, lo),
        addi(A7, 0, ecall::POSEIDON2 as i32),
        ECALL,
    ];
    for _ in 1..calls {
        words.extend([addi(A0, A0, DRIVER_STRIDE as i32), ECALL]);
    }
    words.extend([addi(A7, 0, ecall::EXIT as i32), addi(A0, 0, 0), ECALL]);
    words
}

/// A static RV64 executable with `words` at `RAM_ORIGIN` in its one segment,
/// readable and executable, and a section header table. The table has one
/// section, `constants::delegation::SECTION`, holding the records of
/// `declared`. A linked SDK shim leaves the same records
/// (`docs/spec/precompiles.md` §1), and `loader::load_elf` reads them into
/// `ProgramImage::delegations`.
pub fn elf_declaring(words: &[u32], declared: &[u32]) -> Vec<u8> {
    const SHT_PROGBITS: u32 = 1;
    const SHT_STRTAB: u32 = 3;
    const SHDR: u16 = 64;
    let origin = guest_memory::RAM_ORIGIN as u64;
    let text: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for half in [2u16, 243] {
        out.extend_from_slice(&half.to_le_bytes()); // e_type ET_EXEC, e_machine RISC-V
    }
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version
    for word in [origin, 64, 0] {
        out.extend_from_slice(&word.to_le_bytes()); // entry, phoff, shoff (set below)
    }
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags
    for half in [64u16, 56, 1, SHDR, 0, 0] {
        out.extend_from_slice(&half.to_le_bytes()); // ehsize, phentsize, phnum, shentsize, ...
    }
    let len = text.len() as u64;
    out.extend_from_slice(&1u32.to_le_bytes()); // one PT_LOAD
    out.extend_from_slice(&5u32.to_le_bytes()); // R|X
    for word in [120u64, origin, origin, len, len, 4] {
        out.extend_from_slice(&word.to_le_bytes()); // offset, vaddr, paddr, sizes, align
    }
    out.extend_from_slice(&text);

    // The sections' bodies: the records, then the section names, the
    // declarations' at 1 and the names' own after it.
    let records: Vec<u8> = declared.iter().flat_map(|n| n.to_le_bytes()).collect();
    let names: Vec<u8> = [
        b"\0".as_slice(),
        delegation::SECTION.as_bytes(),
        b"\0.shstrtab\0".as_slice(),
    ]
    .concat();
    let sections = [
        (1, SHT_PROGBITS, out.len(), records.len()),
        (
            delegation::SECTION.len() as u32 + 2,
            SHT_STRTAB,
            out.len() + records.len(),
            names.len(),
        ),
    ];
    out.extend_from_slice(&records);
    out.extend_from_slice(&names);
    while !out.len().is_multiple_of(8) {
        out.push(0);
    }
    let shoff = out.len() as u64;
    out.extend_from_slice(&[0u8; SHDR as usize]); // the null section
    for (name, kind, offset, size) in sections {
        out.extend_from_slice(&name.to_le_bytes()); // sh_name
        out.extend_from_slice(&kind.to_le_bytes()); // sh_type
        for word in [0u64, 0, offset as u64, size as u64] {
            out.extend_from_slice(&word.to_le_bytes()); // flags, addr, offset, size
        }
        out.extend_from_slice(&[0u8; 8]); // sh_link, sh_info
        for word in [1u64, 0] {
            out.extend_from_slice(&word.to_le_bytes()); // addralign, entsize
        }
    }
    out[0x28..0x30].copy_from_slice(&shoff.to_le_bytes()); // e_shoff
    out[0x3c..0x3e].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    out[0x3e..0x40].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx: the names
    out
}

/// The driver's ELF: [`driver_words`] at [`DRIVER_CALLS`], declaring
/// `POSEIDON2`.
pub fn driver_elf() -> Vec<u8> {
    elf_declaring(&driver_words(DRIVER_CALLS), &[ecall::POSEIDON2])
}

/// The driver's heights. `ADD_SUB_LUI_AUIPC` is at its compact height, `2^16`.
/// Every other family is at `2^16` too: the two `POSEIDON2` families at their
/// `RANGE16` floor, and the windows at the lowest height the public pair
/// admits (`docs/spec/memory.md` §3.5). The driver uses no other instruction
/// family, so no family is at `2^20`.
pub fn driver_params() -> ProgramParams {
    let mut params = heights(&[]);
    params.heights[family::ADD_SUB_LUI_AUIPC as usize] = family::ADD_SUB_COMPACT_HEIGHT;
    params
}

/// The driver, loaded and decoded at [`driver_params`].
pub fn driver_program() -> Program {
    let image = load_elf(&driver_elf()).unwrap_or_else(|e| panic!("the driver loads: {e:?}"));
    let (tables, config) = decode_program(&image, &driver_params())
        .unwrap_or_else(|e| panic!("the driver decodes: {e}"));
    Program {
        image,
        tables,
        config,
    }
}

pub fn driver_setup() -> ProverSetup {
    ProverSetup::new(driver_program()).expect("the driver registers")
}

/// The post-execution archive of the driver's one run.
pub fn driver_archive(program: &Program) -> TraceArchive {
    trace(program, DRIVER_RESULT)
}

// ---------------------------------------------------------------------------
// The RX guests
// ---------------------------------------------------------------------------

/// The RX guests' heights: every family at `2^16`, RX's four at their
/// `RANGE16` floor, but each cycle-owning family at `2^20`, where compiled
/// code's word forms have a circuit (`docs/spec/program.md` §5).
pub fn rx_params() -> ProgramParams {
    let executed: Vec<u32> = (0..family::COUNT)
        .filter(|&f| family::CYCLE_OWNING[f as usize])
        .collect();
    heights(&executed)
}

/// `guests/rx-chain`, `guests/rx-ops` or `guests/rx-data`, which call
/// `RX_RUN` (`docs/spec/rx.md`), at [`rx_params`].
pub fn rx_program(name: &str) -> Program {
    program_of(name, &rx_params())
}

pub fn rx_setup(name: &str) -> ProverSetup {
    ProverSetup::new(rx_program(name)).unwrap_or_else(|e| panic!("{name} registers: {e:?}"))
}

/// The RX guests' runs, their inputs those `crates/emulator/tests/common`
/// gives them, whose suite holds each journal to its native values:
/// `rx-chain`'s 40 calls of 100 links and one of 4,200 from a seed of eight
/// lanes, three `RX_ROUNDS` shards at `2^16`, the long call's one step
/// handing two of them over; `rx-ops`' thirteen lanes, one shard of each RX
/// family; `rx-data`'s six, `x = 2^40 + 7`, its data challenges' coordinates
/// computed from it.
pub fn rx_io(name: &str) -> GuestIo {
    let p = field::A64_C5;
    let lanes: Vec<u64> = match name {
        "rx-chain" => vec![0, 1, 1 << 32, p - 1, 0x1234_5678_9abc_def0, 7, 1 << 63, 42],
        "rx-ops" => vec![
            5,
            7,
            11,
            p - 3,
            1 << 40,
            9,
            0xabcd_1234_5678,
            2,
            3,
            1,
            0x1111,
            0x2222,
            77,
        ],
        "rx-data" => vec![0xabcd_1234_5678, 2, 0x1111, 0x2222, 77, (1 << 40) + 7],
        other => panic!("{other} is not an RX guest"),
    };
    let calls: &[u8] = match name {
        "rx-chain" => &[40, 0, 0, 0, 1, 0, 0, 0],
        _ => &[],
    };
    GuestIo {
        input: [
            calls,
            &lanes
                .iter()
                .flat_map(|l| l.to_le_bytes())
                .collect::<Vec<u8>>(),
        ]
        .concat(),
        advice: Vec::new(),
    }
}

/// The post-execution archive of RX guest `name`'s run on [`rx_io`]: what
/// `checker::TamperHarness` proves the RX families' twins over.
pub fn rx_archive(program: &Program, name: &str) -> TraceArchive {
    let io = rx_io(name);
    let (traces, log, profile, execution) =
        trace_run(&program.image, &io, &program.tables, &program.config)
            .unwrap_or_else(|e| panic!("{name} traces: {e:?}"));
    assert_eq!(execution.exit_code, 0, "{name} exits 0");
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        IoStreams {
            input: execution.io.input,
            output: execution.io.output,
        },
        io.advice,
        PhaseTiming { wall_nanos: 0 },
    )
}
