//! The RX guests in the executor (`docs/spec/rx.md`), each one statement a
//! host knows the answer to without the coprocessor:
//!
//! - `guests/rx-chain`'s journal is the chain the native permutation makes,
//!   and its calls record one `RX_IO` entry an op, its frame's beside, and
//!   one `RX_ROUNDS` entry a link, nothing of `RX_ARITH` or `RX_CHAL`;
//!   streamed, its long call, one step of the executor, fills two
//!   `RX_ROUNDS` shards, handed over one at a time (`docs/spec/streaming.md`
//!   §4);
//! - `guests/rx-ops`' journal is every value its ops define over `Fp2` and
//!   both challenges' `c(α)` as `pcs_verify`'s sampler draws them, and its
//!   one call's entries are its ops', family by family;
//! - `guests/rx-data`'s journal is `c(α)` of three challenges as the
//!   sampler draws them: two in the data mode, at coordinates its program
//!   computes from its input, `x + 3` and `x·x + 5`, and one at the constant
//!   coordinate 3; each data `CHECK`'s entry carries its coordinate `ic`,
//!   and at `x = 0` the data and constant draws at 3 agree;
//! - each image carries its programs in `.apogee.rx`, which derivation
//!   admits, and in no segment, as the SDK wrote them.
//!
//! `crates/emulator/tests/streaming.rs` streams both guests against
//! `trace_run`; `crates/verifier/tests/rx.rs` proves them.

mod common;

use common::{
    for_word_forms, image, io, rx_chain_input, rx_data_input, rx_ops_input, uniform,
    RX_CHAIN_CALLS, RX_CHAIN_LONG, RX_CHAIN_SHORT, RX_DATA_X,
};
use constants::{ecall, family};
use emulator::{trace_run, Execution, StreamingRun};
use field::{Fp, Fp2};
use loader::ProgramImage;
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::ring::powers;
use pcs_verify::sample::{Shell, Stream, CHALLENGE_DOMAIN, U192};
use program::rx::ChalCarry;
use program::{decode_program, rx_check};
use trace::FamilyTraces;

/// `rx-ops`' program: its ops, and those of each family. Two `RX_IO` loads,
/// the duplex's three and four stores; the `TABLE`s of 128 powers and of a
/// root and a nonce, a `FAMILY_128` challenge's five `PICK`s and `CHECK` and
/// a `FAMILY_64` one's six and `CHECK`; the rest `RX_ARITH`'s.
const OPS: usize = 456;
const OPS_IO: usize = 2 + 3 + 4;
/// The duplex's constants, `ka` and `kb`, as `guests/rx-ops` fixes them.
const KA: u64 = 0x5a;
const KB: u64 = 13;
const OPS_CHAL: usize = 128 + 2 + 6 + 7;
const OPS_ARITH: usize = OPS - OPS_IO - OPS_CHAL;

/// `name` traced on `input`, at [`decoded`]'s heights; it exits 0.
fn run(name: &str, input: &[u8]) -> (FamilyTraces, Execution) {
    let image = image(name);
    let (tables, config) = decoded(&image, name);
    let (traces, _, _, execution) = trace_run(&image, &io(input), &tables, &config)
        .unwrap_or_else(|e| panic!("{name} traces: {e:?}"));
    assert_eq!(execution.exit_code, 0, "{name} exits 0");
    (traces, execution)
}

/// `image` derived with every family at `2^16`, `ADD_SUB_LUI_AUIPC` at `2^18`
/// for the word forms compiled code holds: a trace needs no circuit.
fn decoded(image: &ProgramImage, name: &str) -> (program::DecodedTables, program::VmConfig) {
    decode_program(image, &for_word_forms(image, uniform(1 << 16)))
        .unwrap_or_else(|e| panic!("{name} decodes: {e}"))
}

/// Lane `i` of `bytes`, `u64` LE.
fn lane(bytes: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8 bytes"))
}

/// The entries of `family`'s buffer.
fn entries(traces: &FamilyTraces, family: u32) -> usize {
    traces
        .delegation(family)
        .unwrap_or_else(|| panic!("no buffer for family {family}"))
        .len()
}

// ---------------------------------------------------------------------------
// rx-chain
// ---------------------------------------------------------------------------

/// The links of each call `rx-chain` makes on `input`: its short calls',
/// then its long ones'.
fn chain_calls(input: &[u8]) -> Vec<u32> {
    let word = |at: usize| u32::from_le_bytes(input[at..at + 4].try_into().expect("4 bytes"));
    let (calls, long) = (word(0) as usize, word(4) as usize);
    [vec![RX_CHAIN_SHORT; calls], vec![RX_CHAIN_LONG; long]].concat()
}

/// The chain natively: from the seed, each call's links' permutations of
/// the transcript's initial state with its rate the chain's last 8 lanes
/// (`guests/rx-chain`), and the journal's links and last lanes.
fn chain_journal(input: &[u8]) -> Vec<u8> {
    let mut d: [Fp; 8] = std::array::from_fn(|j| Fp::from_u64(lane(&input[8..], j)));
    let calls = chain_calls(input);
    for &links in &calls {
        let mut state = transcript::initial_state();
        state[..8].copy_from_slice(&d);
        for _ in 0..links {
            transcript::poseidon2_permute(&mut state);
        }
        d.copy_from_slice(&state[..8]);
    }
    let mut journal = calls.iter().sum::<u32>().to_le_bytes().to_vec();
    journal.extend(d.iter().flat_map(|x| x.to_u64().to_le_bytes()));
    journal
}

/// `rx-chain` journals the native chain. Each call is its frame's `RX_IO`
/// entry, one an op, its links and the storing op, and one `RX_ROUNDS`
/// entry a link, each an `RX_IO` op's permutation, read whole by the next op
/// (`narrow` 0), numbered by its op from 0; no `RX_ARITH` or `RX_CHAL`
/// entry. Every entry's cycle is its call's, the calls' cycles increasing.
#[test]
fn rx_chain_journals_the_native_chain_one_op_and_one_permutation_a_link() {
    let input = rx_chain_input();
    let (traces, execution) = run("rx-chain", &input);
    assert_eq!(execution.io.output, chain_journal(&input), "the chain");

    let calls = chain_calls(&input);
    assert_eq!(calls.len(), RX_CHAIN_CALLS.iter().sum::<u32>() as usize);
    let links: usize = calls.iter().map(|&l| l as usize).sum();
    assert_eq!(entries(&traces, family::RX_IO), links + 2 * calls.len());
    assert_eq!(entries(&traces, family::RX_ROUNDS), links);
    assert_eq!(entries(&traces, family::RX_ARITH), 0);
    assert_eq!(entries(&traces, family::RX_CHAL), 0);

    let rounds = traces.delegation(family::RX_ROUNDS).expect("a buffer");
    // `RoundsCarry`: `i narrow u_0 … u_15`.
    assert!(rounds.carry[1].iter().all(|&n| n == 0), "narrow is 0");
    let io = traces.delegation(family::RX_IO).expect("a buffer");
    let (mut at_io, mut at_rounds, mut before) = (0, 0, 0);
    for (c, &n) in calls.iter().enumerate() {
        let n = n as usize;
        let cycle = io.cycle[at_io];
        assert!(cycle > before, "call {c}: the calls in order");
        assert!(
            io.cycle[at_io..at_io + n + 2].iter().all(|&e| e == cycle),
            "call {c}'s RX_IO entries are at its cycle"
        );
        assert!(
            rounds.cycle[at_rounds..at_rounds + n]
                .iter()
                .all(|&e| e == cycle),
            "call {c}'s permutations are at its cycle"
        );
        let ops = &rounds.carry[0][at_rounds..at_rounds + n];
        assert!(
            ops.iter().copied().eq(0..n as u64),
            "call {c}: a permutation a link, ops 0 to {}",
            n - 1
        );
        (at_io, at_rounds, before) = (at_io + n + 2, at_rounds + n, cycle);
    }
}

/// Streamed at `2^16`, `rx-chain`'s 8,200 permutations are three
/// `RX_ROUNDS` shards, the first two ending inside its long call: that one
/// step fills two shards of one family, and emission being incremental, the
/// call is suspended at the second's flush until the first is taken, so they
/// are handed over one a return (`docs/spec/streaming.md` §4).
#[test]
fn rx_chains_long_call_hands_its_two_rx_rounds_shards_over_one_at_a_time() {
    let image = image("rx-chain");
    let (tables, config) = decoded(&image, "rx-chain");
    let guest_io = io(&rx_chain_input());
    let mut run = StreamingRun::new(&image, &guest_io, &tables, &config).expect("rx-chain starts");
    let mut steps = Vec::new();
    loop {
        let ready = run.next_shards().expect("rx-chain streams");
        if ready.is_empty() {
            break;
        }
        steps.push(
            ready
                .iter()
                .filter(|c| c.family == family::RX_ROUNDS)
                .map(|c| c.index)
                .collect::<Vec<u32>>(),
        );
    }
    let (tail, done) = run.finish().expect("rx-chain finishes");
    assert_eq!(done.execution.exit_code, 0);
    let rounds: Vec<&Vec<u32>> = steps.iter().filter(|s| !s.is_empty()).collect();
    assert_eq!(
        rounds,
        [&vec![0], &vec![1]],
        "one step's two shards, one a return"
    );
    let last: Vec<u32> = tail
        .iter()
        .filter(|c| c.family == family::RX_ROUNDS)
        .map(|c| c.index)
        .collect();
    assert_eq!(last, [2], "the third at exit");
}

// ---------------------------------------------------------------------------
// rx-ops
// ---------------------------------------------------------------------------

/// `c(α)` of coordinate `i`'s member of a fold at `root` and `nonce`, as a
/// native verifier draws it (`pcs_verify::sample`): lanes 0–2 of block 0 of
/// its stream unranked in the family's shell, evaluated at `α`.
fn native_challenge(fam64: bool, root: Fp2, nonce: Fp, i: u64, alpha: Fp2) -> Fp2 {
    let block = Stream::block(
        [root.c0, root.c1, nonce, Fp::from_u64(i)],
        CHALLENGE_DOMAIN,
        0,
    );
    let (family, dim) = match fam64 {
        true => (FAMILY_64, 64),
        false => (FAMILY_128, 128),
    };
    let shell = Shell::new(family);
    let (_, index) = shell
        .split(U192::from_lanes([block[0], block[1], block[2]]))
        .expect("the coordinate accepts its nonce, as all but 2^-62.9 do");
    shell.unrank(index).sparse().eval(&powers(alpha, dim))
}

/// `rx-ops`' journal natively (`guests/rx-ops`): eleven values over `Fp2`,
/// two lanes each, then three base values, then the duplex's rate: its
/// state kept from `IV` with lane 0 `ka` and lane 9 `kb`, squeezed at lanes 0
/// and 1, then lane 10 over lane 2 and permuted.
fn ops_journal(input: &[u8]) -> Vec<u8> {
    let fp = |i| Fp::from_u64(lane(input, i));
    let fp2 = |i| Fp2 {
        c0: fp(i),
        c1: fp(i + 1),
    };
    let (a, b, c) = (fp2(0), fp2(2), fp2(4));
    let (x, idx) = (lane(input, 6), lane(input, 7));
    let (alpha, root, nonce) = (fp2(8), fp2(10), fp(12));
    let mut kept = transcript::initial_state();
    (kept[0], kept[9]) = (Fp::from_u64(KA), Fp::from_u64(KB));
    let mut rate = kept;
    rate[2] = kept[10];
    transcript::poseidon2_permute(&mut rate);
    let pairs = [
        Fp2 {
            c0: Fp::from_u64(3),
            c1: Fp::from_u64(5),
        },
        a + b,
        a - b,
        a * b,
        a * b + c,
        a.inverse().expect("a is not 0"),
        Fp2::ONE,
        Fp2 {
            c0: Fp::from_u64(100 * (idx + 1)),
            c1: Fp::from_u64(idx + 1),
        },
        native_challenge(false, root, nonce, 3, alpha),
        native_challenge(true, root, nonce, 5, alpha),
        Fp2 {
            c0: kept[0],
            c1: kept[1],
        },
    ];
    let bases = [0, x >> 16, x & 0xffff];
    pairs
        .iter()
        .flat_map(|v| [v.c0.to_u64(), v.c1.to_u64()])
        .chain(bases)
        .chain(rate[..8].iter().map(|x| x.to_u64()))
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// `rx-ops` journals every value natively: `CONST`, `ADD`, `SUB`, `MUL`,
/// `MULADD`, `INV`, `ASSERT_EQ`'s, `READ`'s, both challenges' `c(α)` and the
/// duplex's squeezed pair, `ASSERT_ZERO`'s 0, `SPLIT`'s parts, each
/// `RANGE`d, and the duplex's rate. Its one call records the frame and an
/// entry an op: nine of `RX_IO`, the `RX_ARITH` ones, 143 of `RX_CHAL`, and
/// three permutations, each `CHECK`'s, of which it reads pairs 0 and 1
/// (`narrow` 1), then the duplex's, read whole (`narrow` 0).
#[test]
fn rx_ops_journals_every_value_and_both_challenges_as_the_native_verifier_draws_them() {
    let input = rx_ops_input();
    let (traces, execution) = run("rx-ops", &input);
    let want = ops_journal(&input);
    assert_eq!(execution.io.output.len(), want.len(), "33 lanes");
    for (i, (got, want)) in execution
        .io
        .output
        .chunks(8)
        .zip(want.chunks(8))
        .enumerate()
    {
        assert_eq!(got, want, "journal lane {i}");
    }

    assert_eq!(entries(&traces, family::RX_IO), 1 + OPS_IO);
    assert_eq!(entries(&traces, family::RX_ARITH), OPS_ARITH);
    assert_eq!(entries(&traces, family::RX_CHAL), OPS_CHAL);
    assert_eq!(entries(&traces, family::RX_ROUNDS), 3);
    let rounds = traces.delegation(family::RX_ROUNDS).expect("a buffer");
    assert_eq!(
        rounds.carry[1],
        [1, 1, 0],
        "a CHECK's permutation is narrow"
    );
    let cycle = traces.delegation(family::RX_IO).expect("a buffer").cycle[0];
    for f in [
        family::RX_IO,
        family::RX_ARITH,
        family::RX_CHAL,
        family::RX_ROUNDS,
    ] {
        let buffer = traces.delegation(f).expect("a buffer");
        assert!(
            buffer.cycle.iter().all(|&e| e == cycle),
            "family {f}: one call's entries"
        );
    }
}

// ---------------------------------------------------------------------------
// rx-data
// ---------------------------------------------------------------------------

/// `rx-data`'s program: one op, 426: a load and a store, the `TABLE`s of 128
/// powers and of a root and a nonce, two `FAMILY_128` challenges of five
/// `PICK`s and a `CHECK` and a `FAMILY_64` one of six and a `CHECK`; the rest
/// `RX_ARITH`'s, the data challenges' two `OUT1`s among them.
const DATA_OPS: usize = 426;
const DATA_CHAL: usize = 128 + 2 + 6 + 7 + 6;
/// The `CHECK`s' entries among `RX_CHAL`'s: the data `FAMILY_128` one's, the
/// data `FAMILY_64` one's and the constant one's.
const DATA_CHECKS: [usize; 3] = [130 + 5, 130 + 6 + 6, 130 + 6 + 7 + 5];

/// `rx-data`'s coordinates for input `x`: `x + 3`, `x·x + 5` and the
/// constant 3, in `Fp`.
fn data_coordinates(x: u64) -> [u64; 3] {
    let x = Fp::from_u64(x);
    [
        (x + Fp::from_u64(3)).to_u64(),
        (x * x + Fp::from_u64(5)).to_u64(),
        3,
    ]
}

/// `rx-data`'s journal natively: `c(α)` of each challenge at its coordinate,
/// two lanes each.
fn data_journal(input: &[u8]) -> Vec<u8> {
    let fp = |i| Fp::from_u64(lane(input, i));
    let fp2 = |i| Fp2 {
        c0: fp(i),
        c1: fp(i + 1),
    };
    let (alpha, root, nonce) = (fp2(0), fp2(2), fp(4));
    data_coordinates(lane(input, 5))
        .into_iter()
        .zip([false, true, false])
        .map(|(i, fam64)| native_challenge(fam64, root, nonce, i, alpha))
        .flat_map(|v| [v.c0.to_u64(), v.c1.to_u64()])
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// `rx-data` journals `c(α)` of its two data challenges at the coordinates
/// its program computes and of its constant one, as the sampler draws them,
/// for `x` 0, `2^40 + 7` and `p − 1`. Each data `CHECK`'s entry carries its
/// coordinate as `ic`, and every other entry 0; its one call records an
/// entry an op and a narrow permutation a `CHECK`. At `x = 0` the data
/// `FAMILY_128` challenge is at 3, the constant one's coordinate: one value.
#[test]
fn rx_data_draws_at_the_coordinates_its_program_computes() {
    for x in [0, RX_DATA_X, field::A64_C5 - 1] {
        let input = rx_data_input(x);
        let (traces, execution) = run("rx-data", &input);
        assert_eq!(execution.io.output, data_journal(&input), "x = {x}");

        let chal = traces.delegation(family::RX_CHAL).expect("a buffer");
        assert_eq!(chal.len(), DATA_CHAL, "x = {x}");
        let [a128, a64, _] = data_coordinates(x);
        for (e, ic) in chal.carry[ChalCarry::IC].iter().enumerate() {
            let want = match DATA_CHECKS.iter().position(|c| *c == e) {
                Some(0) => a128,
                Some(1) => a64,
                _ => 0,
            };
            assert_eq!(*ic, want, "x = {x}: entry {e}'s ic");
        }
        assert_eq!(entries(&traces, family::RX_IO), 1 + 2, "x = {x}");
        assert_eq!(
            entries(&traces, family::RX_ARITH),
            DATA_OPS - 2 - DATA_CHAL,
            "x = {x}"
        );
        let rounds = traces.delegation(family::RX_ROUNDS).expect("a buffer");
        assert_eq!(rounds.len(), 3, "x = {x}: a permutation a CHECK");
        assert!(rounds.carry[1].iter().all(|n| *n == 1), "x = {x}: narrow");
    }
    let journal = data_journal(&rx_data_input(0));
    assert_eq!(
        journal[..16],
        journal[32..],
        "x = 0: one challenge, each mode"
    );
}

// ---------------------------------------------------------------------------
// The images
// ---------------------------------------------------------------------------

/// `image`'s programs as its section holds them: `u32 m`, then each
/// program's `u32 n` and its records, little-endian (`docs/spec/rx.md`
/// §3.1).
fn section_of(image: &ProgramImage) -> Vec<u8> {
    let mut out = (image.rx.len() as u32).to_le_bytes().to_vec();
    for program in &image.rx {
        out.extend((program.len() as u32).to_le_bytes());
        out.extend(program.iter().flatten().flat_map(|v| v.to_le_bytes()));
    }
    out
}

/// Each guest declares `RX_RUN` alone and carries its programs, `rx-chain`
/// two of 101 and 4,201 ops, `rx-ops` one of 456 and `rx-data` one of 426,
/// which derivation admits. Its section is in the ELF once, the bytes the loader read, and in
/// no segment: no op word is in RAM.
#[test]
fn each_image_carries_its_program_in_its_section_and_in_no_segment() {
    let short = RX_CHAIN_SHORT as usize + 1;
    let long = RX_CHAIN_LONG as usize + 1;
    for (name, programs) in [
        ("rx-chain", vec![short, long]),
        ("rx-ops", vec![OPS]),
        ("rx-data", vec![DATA_OPS]),
    ] {
        let elf = common::elf(name);
        let image = image(name);
        assert_eq!(image.delegations, [ecall::RX_RUN], "{name}");
        let lengths: Vec<usize> = image.rx.iter().map(Vec::len).collect();
        assert_eq!(lengths, programs, "{name}: its programs' ops");
        rx_check(&image).unwrap_or_else(|e| panic!("{name}: {e}"));

        let section = section_of(&image);
        let found = elf
            .windows(section.len())
            .filter(|w| *w == section.as_slice())
            .count();
        assert_eq!(found, 1, "{name}: the section, once");
        // Its first record in no segment's bytes: `m`, `n`, then it.
        for segment in &image.segments {
            assert!(
                !segment.bytes.windows(56).any(|w| w == &section[8..64]),
                "{name}: an op word in the segment at {:#x}",
                segment.vaddr
            );
        }
    }
}
