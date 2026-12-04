//! Shared plumbing for the emulator's suites.
//!
//! Every guest here is built from `guests/` (`test_support::guest_elf`); the
//! one committed file read is fib's public-I/O record.

#![allow(dead_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use constants::family;
use emulator::{trace_run, Execution, GuestIo};
use isa::{decode, Instr};
use loader::{load_elf, ProgramImage, Slot};
use program::{decode_program, DecodedTables, ProgramError, ProgramParams, VmConfig};
use trace::{CycleProfile, FamilyTraces, MemoryEventLog};

pub fn vectors() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../loader/tests/vectors")
}

pub fn elf(name: &str) -> Vec<u8> {
    test_support::guest_elf(name)
}

pub fn image(name: &str) -> ProgramImage {
    load_elf(&elf(name)).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

/// A run whose bytes are its **public input**, which is where every guest that
/// reads anything finds them (`docs/spec/public-values.md` §2).
pub fn io(input: &[u8]) -> GuestIo {
    GuestIo {
        input: input.to_vec(),
        advice: Vec::new(),
    }
}

/// A run with `input` in the **public input window** and `advice` in the
/// advice region — the provable path, and neither is an ecall.
pub fn with_advice(input: &[u8], advice: &[u8]) -> GuestIo {
    GuestIo {
        input: input.to_vec(),
        advice: advice.to_vec(),
    }
}

/// Every family at the smallest height: every committed guest's code fits, and
/// a table costs 2^16 rows rather than 2^22.
pub fn smallest() -> ProgramParams {
    uniform(1 << 16)
}

/// Every family at `height`.
pub fn uniform(height: u32) -> ProgramParams {
    ProgramParams {
        heights: [height; family::COUNT as usize],
        ..ProgramParams::defaults()
    }
}

/// Decoded tables at the smallest menu height the guest's code fits: a table's
/// rows are absolute pcs, one per halfword, so a family's height has to reach
/// past the last instruction.
pub fn preprocess(image: &ProgramImage) -> (DecodedTables, VmConfig) {
    let mut refused = None;
    for &height in &family::HEIGHT_MENU {
        match decode_program(image, &for_word_forms(image, uniform(height))) {
            Ok(decoded) => return decoded,
            Err(e) => refused = Some(e),
        }
    }
    panic!("{}", refused.expect("the height menu is not empty"))
}

/// `params`, but `ADD_SUB_LUI_AUIPC` at `2^18` where its height is its compact
/// one, `2^16`, and `image` has a word form, which derivation refuses there
/// (`docs/spec/program.md` §5).
pub fn for_word_forms(image: &ProgramImage, mut params: ProgramParams) -> ProgramParams {
    if let Err(ProgramError::CompactWordForm { .. }) = decode_program(image, &params) {
        params.heights[family::ADD_SUB_LUI_AUIPC as usize] = 1 << 18;
    }
    params
}

/// The instruction at `pc`.
pub fn instr_at(image: &ProgramImage, pc: u32) -> Instr {
    match image.slot_at(pc) {
        Some(Slot::Instruction { word, .. }) => decode(word).expect("a traced pc decodes"),
        other => panic!("{pc:#010x} is {other:?}"),
    }
}

/// fib's committed public-I/O record: `(input, output)`.
pub fn fib_record() -> (Vec<u8>, Vec<u8>) {
    let text = fs::read_to_string(vectors().join("fib_io.txt")).expect("reading fib_io.txt");
    let field = |key: &str| {
        let line = text
            .lines()
            .find(|l| l.split_whitespace().next() == Some(key))
            .unwrap_or_else(|| panic!("fib_io.txt has no {key}"));
        let value = line.split_whitespace().nth(1).expect("a key has a value");
        test_support::hex_to_bytes(value).expect("fib_io.txt values are hex")
    };
    (field("input"), field("output"))
}

/// `opcodes` in mode 0, with the six payload bytes `cover_ecall` reads.
pub fn opcodes_input() -> Vec<u8> {
    vec![0, 0, 0, 0, 0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6]
}

/// The input each traced guest runs on here.
pub fn input_of(name: &str) -> Vec<u8> {
    match name {
        "fib" => fib_record().0,
        "opcodes" => opcodes_input(),
        "heap" => 40u32.to_le_bytes().to_vec(),
        "atomics" => 37u32.to_le_bytes().to_vec(),
        "rvc-dense" => 7u32.to_le_bytes().to_vec(),
        // Reads nothing: each checks its own result and exits 0. `shards` is
        // the same shape — it counts its own checks — and `tests/streaming.rs`
        // streams it.
        "addsub" | "control" | "alu" | "mem" | "shards" => Vec::new(),
        // One leaf of zeros, the root over one leaf being the leaf. Then
        // Falcon-512's three arrays of zeros and 1,024 more calls, more than a
        // `FALCON_SPLIT` shard holds at `2^16`, and no verification
        // (`guests/precompiles`).
        "precompiles" => [
            1u32.to_le_bytes().as_slice(),
            &[0u8; 64],
            &[0u8; 3 * 1024],
            &1024u32.to_le_bytes(),
            &0u32.to_le_bytes(),
        ]
        .concat(),
        "rx-chain" => rx_chain_input(),
        "rx-ops" => rx_ops_input(),
        "rx-data" => rx_data_input(RX_DATA_X),
        other => panic!("no input chosen for {other}"),
    }
}

/// `guests/rx-chain`'s links a call: a short call's, its `SHORT`, and a long
/// call's, its `LONG`.
pub const RX_CHAIN_SHORT: u32 = 100;
pub const RX_CHAIN_LONG: u32 = 4_200;

/// `guests/rx-chain`'s calls here, short and long: 4,000 links then 4,200,
/// 8,200 `RX_ROUNDS` permutations, three shards at `2^16` of 4,096 each.
/// The long call holds the ends of the first two, so its one step fills two
/// shards of one family, handed over one at a time (`docs/spec/streaming.md`
/// §4).
pub const RX_CHAIN_CALLS: [u32; 2] = [40, 1];

/// `guests/rx-chain`'s public input: [`RX_CHAIN_CALLS`], and a seed of eight
/// lanes below `p`, `p − 1` and `2^63` among them.
pub fn rx_chain_input() -> Vec<u8> {
    let seed: [u64; 8] = [
        0,
        1,
        1 << 32,
        field::A64_C5 - 1,
        0x1234_5678_9abc_def0,
        7,
        1 << 63,
        42,
    ];
    let mut input: Vec<u8> = RX_CHAIN_CALLS
        .iter()
        .flat_map(|c| c.to_le_bytes())
        .collect();
    input.extend(seed.iter().flat_map(|l| l.to_le_bytes()));
    input
}

/// `guests/rx-ops`' public input, thirteen lanes below `p`: `a`, `b`, `c`,
/// `x`, `idx`, `α`, the root and the nonce. `a ≠ 0`, `x < 2^48` and
/// `idx < 4`, as the guest owes its call.
pub fn rx_ops_input() -> Vec<u8> {
    let p = field::A64_C5;
    let lanes: [u64; 13] = [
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
    ];
    lanes.iter().flat_map(|l| l.to_le_bytes()).collect()
}

/// `guests/rx-data`'s `x` here: `2^40 + 7`, so `x·x + 5`, a coordinate its
/// program computes, is a lane far above any constant one.
pub const RX_DATA_X: u64 = (1 << 40) + 7;

/// `guests/rx-data`'s public input, six lanes below `p`: `α`, the root, the
/// nonce and `x`, which its program computes its data coordinates from.
pub fn rx_data_input(x: u64) -> Vec<u8> {
    let lanes: [u64; 6] = [0xabcd_1234_5678, 2, 0x1111, 0x2222, 77, x];
    lanes.iter().flat_map(|l| l.to_le_bytes()).collect()
}

/// The advice each traced guest runs on here: `precompiles`' long program of
/// 4,100 steps, whose ops straddle an `MPT_NODES` shard at `2^12` and whose
/// hash ops an `MPT_ROUNDS` one at `2^16`, and none for any other guest.
pub fn advice_of(name: &str) -> Vec<u8> {
    match name {
        // No trie scenario: `tests/guests.rs` runs them.
        "precompiles" => precompiles_advice(4_100, &[]),
        _ => Vec::new(),
    }
}

/// `guests/precompiles`' advice for a long program of `steps` hash ops and
/// the trie scenarios `tries`: its blocks 0 and 1 arbitrary, block 0's top
/// lane `2^64 − 1` and block 1's lane 3 `p`, each read mod `p`, then each
/// block the last 8 lanes of the duplex's step before its own: the
/// permutation, the first 8 lanes it took added back to its first 8, and
/// `d + 1` added to lane 0 at step `s`, `d = s mod 512`, a branch at `d`;
/// then the scenarios' count and each one's bytes.
pub fn precompiles_advice(steps: u32, tries: &[Vec<u8>]) -> Vec<u8> {
    let start: [u64; 16] = std::array::from_fn(|k| match k {
        7 => u64::MAX,
        11 => field::A64_C5,
        _ => (k as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15),
    });
    let mut out = steps.to_le_bytes().to_vec();
    out.extend(start.iter().flat_map(|l| l.to_le_bytes()));
    let mut state = start.map(field::Fp::from_u64);
    for s in 1..steps {
        let x: [field::Fp; 8] = std::array::from_fn(|k| state[k]);
        transcript::poseidon2_permute(&mut state);
        for (lane, x) in state.iter_mut().zip(x) {
            *lane += x;
        }
        state[0] += field::Fp::from_u64(s as u64 % 512 + 1);
        out.extend(state[8..].iter().flat_map(|x| x.to_u64().to_le_bytes()));
    }
    out.extend((tries.len() as u32).to_le_bytes());
    tries.iter().for_each(|t| out.extend(t));
    out
}

/// One guest, preprocessed and traced.
pub struct Traced {
    pub image: ProgramImage,
    pub tables: DecodedTables,
    pub config: VmConfig,
    pub traces: FamilyTraces,
    pub log: MemoryEventLog,
    pub profile: CycleProfile,
    pub execution: Execution,
    pub advice: Vec<u8>,
}

impl Traced {
    /// What every address held before this run started: what the log's
    /// self-check reconstructs each address's first write from.
    pub fn initial(&self) -> trace::InitialMemory<'_> {
        trace::InitialMemory {
            image: &self.image,
            public_input: &self.execution.io.input,
            advice: &self.advice,
        }
    }
}

/// Guest `name`, traced on [`input_of`]'s input and [`advice_of`]'s advice,
/// on which every guest checks its own result and exits 0.
pub fn traced(name: &str) -> Traced {
    traced_on(name, &with_advice(&input_of(name), &advice_of(name)), 0)
}

/// Guest `name`, traced on `io`, on which it must exit with `status`.
pub fn traced_on(name: &str, io: &GuestIo, status: i32) -> Traced {
    let image = image(name);
    let (tables, config) = preprocess(&image);
    let (traces, log, profile, execution) =
        trace_run(&image, io, &tables, &config).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(
        execution.exit_code, status,
        "{name} exited {}",
        execution.exit_code
    );
    Traced {
        image,
        tables,
        config,
        traces,
        log,
        profile,
        execution,
        advice: io.advice.clone(),
    }
}

/// The guests the trace suites run.
pub const TRACED: [&str; 9] = [
    "fib",
    "heap",
    "atomics",
    "opcodes",
    "rvc-dense",
    "addsub",
    "control",
    "alu",
    "mem",
];

/// The profile a from-source guest is built at: `debug`, unless
/// `APOGEE_GUEST_PROFILE` names another — the variable
/// the behaviour suites read.
pub fn guest_profile() -> String {
    std::env::var("APOGEE_GUEST_PROFILE").unwrap_or_else(|_| "debug".into())
}

/// Build `guests/<name>` from source at `profile`, into a fresh target
/// directory, and return the ELF bytes.
///
/// The command is the manual's: `cargo build --target
/// riscv64imac-unknown-none-elf` from the guest's own directory, with the
/// target and the linker flags coming from
/// `guests/.cargo/config.toml`, and nothing from the ambient environment that
/// could reach rustc.
pub fn build_guest(name: &str, profile: &str) -> Vec<u8> {
    assert!(
        matches!(profile, "debug" | "release"),
        "unknown guest profile {profile:?}: expected \"debug\" or \"release\""
    );
    let guest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../guests")
        .join(name);
    let target_dir = std::env::temp_dir().join(format!(
        "apogee-emulator-{name}-{profile}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&target_dir);

    let mut command = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    command
        .current_dir(&guest_dir)
        .args(["build", "--target", "riscv64imac-unknown-none-elf"])
        .env("CARGO_TARGET_DIR", &target_dir);
    if profile == "release" {
        command.arg("--release");
    }
    for key in [
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_BUILD_RUSTFLAGS",
        "CARGO_BUILD_TARGET",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
    ] {
        command.env_remove(key);
    }
    let out = command.output().expect("running cargo for a guest");
    assert!(
        out.status.success(),
        "{name}: guest build failed\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let elf = target_dir
        .join("riscv64imac-unknown-none-elf")
        .join(profile)
        .join(name);
    let bytes = fs::read(&elf).unwrap_or_else(|e| panic!("reading {}: {e}", elf.display()));
    let _ = fs::remove_dir_all(&target_dir);
    bytes
}
