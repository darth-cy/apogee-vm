//! `ADD_SUB_LUI_AUIPC`'s compact form end to end (`docs/spec/add-sub.md` §6).
//! The statement is `tests/common`'s driver: a recursion node's driver with
//! `POSEIDON2` in `RX_RUN`'s place (`docs/spec/recursion.md` §2.2), decoded
//! with the family at its compact height `2^16`, then run, proved and
//! verified. Every shard of its statement is `2^16` rows or fewer.
//!
//! Three tests prove nothing and run in ordinary CI:
//!
//! - the driver is `lui`, `addi` and `ecall` within 64 KiB of code, and its
//!   table has no `W` kind;
//! - it registers the compact form, with every family at `2^16` or below;
//! - its calls chain through RAM, each permuting what the one before it left.
//!
//! The fourth proves the block twice, streamed and archived, and is
//! `#[ignore]`d. Run it with
//!
//! ```text
//! cargo test --release -p prover --test compact -- --include-ignored
//! ```
//!
//! `crates/checker/tests/tamper.rs` proves the same statement again with the
//! compact form's own cells changed, and `crates/checker/tests/compact.rs`
//! holds its fill to its circuit row by row.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::{DRIVER_CALLS, DRIVER_FRAMES, DRIVER_STRIDE};
use constants::extra_mask::add_sub_lui_auipc as kind;
use constants::{ecall, family, lookup_channel};
use constraints::add_sub::{compact_artifact, compact_channels, COMPACT_TRACE_VARS};
use field::Fp;
use loader::Slot;
use prover::{prove_block, BatchCut, Resume};
use trace::plan_shards;

const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
const K: usize = DRIVER_CALLS as usize;
/// A `POSEIDON2` frame's words, two a lane (`docs/spec/precompiles.md` §3).
const WORDS: usize = 32;

/// The highest pc the compact table holds: its row `pc/2` is below `2^16 − 1`
/// (`docs/spec/program.md` §5).
const LAST_PC: u32 = 0x1_fffc;

/// The driver holds only what the compact form serves. Its instructions are
/// `lui`, `addi` and `ecall`, with no compressed one, no word form and no
/// pc past `0x1_fffc`, the compact table's last row. They are the driver's
/// words in order, `2K + 5` of them. The decoded table's kinds are the system
/// kind, `addi` and `lui` alone.
#[test]
fn the_driver_is_lui_addi_and_ecall_within_64_kib() {
    let program = common::driver_program();
    let image = &program.image;
    let mut seen = Vec::new();
    for (i, slot) in image.slots.iter().enumerate() {
        let Slot::Instruction { word, compressed } = *slot else {
            continue;
        };
        let pc = image.slot_base + 2 * i as u32;
        assert!(!compressed, "{pc:#x}: a compressed instruction");
        assert!(pc <= LAST_PC, "{pc:#x} is past the compact table's 64 KiB");
        let (opcode, funct3) = (word & 0x7f, (word >> 12) & 7);
        assert!(
            opcode == 0x37 || (opcode == 0x13 && funct3 == 0) || word == 0x73,
            "{pc:#x}: {word:#010x} is not lui, addi or ecall"
        );
        seen.push(word);
    }
    assert_eq!(seen, common::driver_words(DRIVER_CALLS));
    assert_eq!(seen.len(), 2 * K + 5);

    // pc next_pc rs1 rs2 rd imm extra_mask: the mask is column 6, the
    // immediate's sign its bit 31.
    let table = program.tables.family(ADD).expect("the family's table");
    let kinds: BTreeSet<u32> = (0..table.height as usize)
        .filter_map(|row| table.get(6, row))
        .map(|mask| (mask & 0x7fff_ffff).trailing_zeros())
        .collect();
    assert_eq!(
        kinds,
        BTreeSet::from([kind::SYSTEM, kind::ADDI, kind::LUI]),
        "no W kind"
    );
}

/// The driver decodes at the compact height. Its config is
/// `ADD_SUB_LUI_AUIPC` at `2^16`, the five window families, and the two
/// `POSEIDON2` families its one record declares, every one at `2^16` or
/// below. The circuit its setup registers for the family is the compact form,
/// whose channels are `RANGE16` and `DECODER`, neither `TIMESTAMP` nor
/// `GENERIC`.
#[test]
fn the_driver_registers_the_compact_form_with_every_family_at_2_16_or_below() {
    let setup = common::driver_setup();
    assert_eq!(setup.program.image.delegations, [ecall::POSEIDON2]);
    let config = &setup.program.config;
    let families: Vec<u32> = config.families.iter().map(|(f, _)| *f).collect();
    assert_eq!(
        families,
        [
            ADD,
            family::INIT_TEARDOWN,
            family::ZERO_WINDOWS,
            family::PUBLIC_INPUT,
            family::PUBLIC_OUTPUT,
            family::ADVICE_WINDOWS,
            family::POSEIDON2,
            family::POSEIDON2_ROUNDS,
        ]
    );
    assert_eq!(config.height(ADD), Some(family::ADD_SUB_COMPACT_HEIGHT));
    for &(f, height) in &config.families {
        assert!(height <= 1 << 16, "family {f} at {height}");
    }

    let add = setup
        .families
        .iter()
        .find(|r| r.family == ADD)
        .expect("the family registers");
    assert_eq!(add.height, 1 << COMPACT_TRACE_VARS);
    assert_eq!(add.circuit.artifact, compact_artifact(COMPACT_TRACE_VARS));
    assert_eq!(add.circuit.channels, compact_channels());
    let channels: Vec<u32> = add.circuit.channels.iter().map(|c| c.channel).collect();
    assert_eq!(channels, [lookup_channel::RANGE16, lookup_channel::DECODER]);
}

/// The driver runs its `K` calls as a chain and exits 0 after `2K + 5`
/// add/sub cycles. Both `POSEIDON2` families record the `K` calls, at the
/// same cycles. Call `i`'s frame is at `FRAMES + i·STRIDE`. It reads what the
/// calls before it wrote there, 0 where none did, and writes the native
/// permutation of what it read. So each call after the first reads the upper
/// eight lanes of the call before it, and no two calls write the same state.
#[test]
fn each_call_permutes_what_the_one_before_it_left() {
    let program = common::driver_program();
    let archive = common::driver_archive(&program);
    let traces = archive.family_traces();
    let adds = traces.family(ADD).expect("the add/sub buffer");
    assert_eq!(adds.len(), 2 * K + 5);
    let calls = traces
        .delegation(family::POSEIDON2)
        .expect("the frame family's buffer");
    let rounds = traces
        .delegation(family::POSEIDON2_ROUNDS)
        .expect("the rounds' buffer");
    assert_eq!((calls.len(), rounds.len()), (K, K));
    assert_eq!(calls.cycle, rounds.cycle, "one entry a call in each");
    assert_eq!(calls.words.len(), WORDS);

    let mut ram: BTreeMap<u32, u32> = BTreeMap::new();
    let mut states = BTreeSet::new();
    for i in 0..K {
        let base = DRIVER_FRAMES + DRIVER_STRIDE * i as u32;
        assert_eq!(calls.base[i], base, "call {i}'s frame");
        let mut read = Vec::with_capacity(WORDS);
        for (j, word) in calls.words.iter().enumerate() {
            let addr = base + 4 * j as u32;
            assert_eq!(word.addr[i], addr, "call {i} word {j}");
            let left = ram.get(&addr).copied().unwrap_or(0);
            assert_eq!(
                word.read_value[i],
                u64::from(left),
                "call {i} reads word {j}"
            );
            read.push(left);
        }
        let written: Vec<u32> = calls
            .words
            .iter()
            .map(|w| w.write_value[i] as u32)
            .collect();
        assert_eq!(written, permuted(&read), "call {i} writes");
        for (j, v) in written.iter().enumerate() {
            ram.insert(base + 4 * j as u32, *v);
        }
        assert!(states.insert(written), "call {i} repeats a state");
    }
}

/// Poseidon2 over a frame's sixteen lanes, each two words little-endian, read
/// mod `p` and written canonical (`docs/spec/precompiles.md` §3).
fn permuted(words: &[u32]) -> Vec<u32> {
    let mut state: [Fp; 16] = std::array::from_fn(|i| {
        Fp::from_u64(u64::from(words[2 * i]) | u64::from(words[2 * i + 1]) << 32)
    });
    transcript::poseidon2_permute(&mut state);
    state
        .iter()
        .flat_map(|x| [x.to_u64() as u32, (x.to_u64() >> 32) as u32])
        .collect()
}

/// The driver's statement proves and verifies. It has one shard each of
/// `ADD_SUB_LUI_AUIPC`, `INIT_TEARDOWN`, the public pair and the two
/// `POSEIDON2` families, and none of `ZERO_WINDOWS` or `ADVICE_WINDOWS`. Each
/// shard is `2^16` rows or fewer. The run exits 0 with an empty journal.
/// Under the same cut, the archived path's block is the streamed one byte for
/// byte (`docs/spec/streaming.md` §6).
#[test]
#[ignore = "proves the driver's statement twice: six shards of 2^16 rows or fewer"]
fn the_driver_proves_at_the_compact_height_and_verifies() {
    let setup = common::driver_setup();
    let block = common::streamed_cut(&setup, &common::empty_io(), BatchCut::DEFAULT);
    verifier::verify_block(&setup.vk, &block, block.statement(), 0).expect("the block verifies");
    let statement = block.statement();
    assert_eq!(statement.exit_status, common::DRIVER_RESULT);
    assert!(statement.output.is_empty(), "the driver writes no journal");
    let counts: Vec<(u32, u32)> = setup
        .program
        .config
        .families
        .iter()
        .map(|(f, _)| *f)
        .zip(statement.shard_counts.iter().copied())
        .collect();
    assert_eq!(
        counts,
        [
            (ADD, 1),
            (family::INIT_TEARDOWN, 1),
            (family::ZERO_WINDOWS, 0),
            (family::PUBLIC_INPUT, 1),
            (family::PUBLIC_OUTPUT, 1),
            (family::ADVICE_WINDOWS, 0),
            (family::POSEIDON2, 1),
            (family::POSEIDON2_ROUNDS, 1),
        ]
    );

    let mut archive = common::driver_archive(&setup.program);
    let plan = plan_shards(archive.cycle_profile(), &setup.program.config);
    let archived = prove_block(
        &setup,
        &mut archive,
        &plan,
        BatchCut::DEFAULT,
        Resume::Refuse,
        0,
    )
    .expect("the archived block proves");
    assert!(
        archived.to_bytes() == block.to_bytes(),
        "the archived block is not the streamed one"
    );
}
