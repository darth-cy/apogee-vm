//! The RX guests in the executor (`docs/spec/rx.md`), each one statement a
//! host knows the answer to without the coprocessor:
//!
//! - `guests/rx-chain`'s journal is the chain the native permutation makes,
//!   and its calls record one `RX_IO` entry an op, its frame's beside, and
//!   one `RX_ROUNDS` entry a link, nothing of `RX_ARITH` or `RX_CHAL`;
//! - `guests/rx-ops`' journal is every value its ops define over `Fp2` and
//!   both challenges' `c(α)` as `pcs_verify`'s sampler draws them, and its
//!   one call's entries are its ops', family by family;
//! - each image carries its program in `.apogee.rx`, which derivation
//!   admits, and in no segment, as the SDK wrote it.
//!
//! `crates/emulator/tests/streaming.rs` streams both guests against
//! `trace_run`; `crates/verifier/tests/rx.rs` proves them.

mod common;

use common::{
    for_word_forms, image, io, rx_chain_input, rx_ops_input, uniform, RX_CHAIN_CALLS,
    RX_CHAIN_LINKS,
};
use constants::{ecall, family};
use emulator::{trace_run, Execution};
use field::{Fp, Fp2};
use loader::ProgramImage;
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::ring::powers;
use pcs_verify::sample::{Shell, Stream, CHALLENGE_DOMAIN, U192};
use program::{decode_program, rx_check};
use trace::FamilyTraces;

/// `rx-ops`' program: its ops, and those of each family. Two `RX_IO` loads
/// and three stores; the `TABLE`s of 128 powers and of a root and a nonce, a
/// `FAMILY_128` challenge's five `PICK`s and `CHECK` and a `FAMILY_64` one's
/// six and `CHECK`; the rest `RX_ARITH`'s.
const OPS: usize = 450;
const OPS_IO: usize = 5;
const OPS_CHAL: usize = 128 + 2 + 6 + 7;
const OPS_ARITH: usize = OPS - OPS_IO - OPS_CHAL;

/// Every family at `2^16`, `ADD_SUB_LUI_AUIPC` at `2^18` for the word forms
/// compiled code holds: a trace needs no circuit.
fn run(name: &str, input: &[u8]) -> (FamilyTraces, Execution) {
    let image = image(name);
    let (tables, config) = decode_program(&image, &for_word_forms(&image, uniform(1 << 16)))
        .unwrap_or_else(|e| panic!("{name} decodes: {e}"));
    let (traces, _, _, execution) = trace_run(&image, &io(input), &tables, &config)
        .unwrap_or_else(|e| panic!("{name} traces: {e:?}"));
    assert_eq!(execution.exit_code, 0, "{name} exits 0");
    (traces, execution)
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

/// The chain natively: from the seed, each call's `LINKS` permutations of
/// the transcript's initial state with its rate the chain's last 8 lanes
/// (`guests/rx-chain`), and the journal's links and last lanes.
fn chain_journal(input: &[u8]) -> Vec<u8> {
    let calls = u32::from_le_bytes(input[..4].try_into().expect("4 bytes"));
    let mut d: [Fp; 8] = std::array::from_fn(|j| Fp::from_u64(lane(&input[4..], j)));
    for _ in 0..calls {
        let mut state = transcript::initial_state();
        state[..8].copy_from_slice(&d);
        for _ in 0..RX_CHAIN_LINKS {
            transcript::poseidon2_permute(&mut state);
        }
        d.copy_from_slice(&state[..8]);
    }
    let mut journal = (calls * RX_CHAIN_LINKS).to_le_bytes().to_vec();
    journal.extend(d.iter().flat_map(|x| x.to_u64().to_le_bytes()));
    journal
}

/// `rx-chain` journals the native chain. Each call is its frame's `RX_IO`
/// entry, one an op, `LINKS + 1`, and one `RX_ROUNDS` entry a link, each an
/// `RX_IO` op's permutation, read whole by the next op (`narrow` 0); no
/// `RX_ARITH` or `RX_CHAL` entry. Every entry's cycle is its call's, the
/// calls' cycles increasing.
#[test]
fn rx_chain_journals_the_native_chain_one_op_and_one_permutation_a_link() {
    let input = rx_chain_input();
    let (traces, execution) = run("rx-chain", &input);
    assert_eq!(execution.io.output, chain_journal(&input), "the chain");

    let (calls, links) = (RX_CHAIN_CALLS as usize, RX_CHAIN_LINKS as usize);
    assert_eq!(entries(&traces, family::RX_IO), calls * (links + 2));
    assert_eq!(entries(&traces, family::RX_ROUNDS), calls * links);
    assert_eq!(entries(&traces, family::RX_ARITH), 0);
    assert_eq!(entries(&traces, family::RX_CHAL), 0);

    let rounds = traces.delegation(family::RX_ROUNDS).expect("a buffer");
    // `RoundsCarry`: `i narrow u_0 … u_15`.
    assert!(rounds.carry[1].iter().all(|&n| n == 0), "narrow is 0");
    let io = traces.delegation(family::RX_IO).expect("a buffer");
    for c in 0..calls {
        let cycle = io.cycle[c * (links + 2)];
        assert!(
            io.cycle[c * (links + 2)..(c + 1) * (links + 2)]
                .iter()
                .all(|&e| e == cycle),
            "call {c}'s RX_IO entries are at its cycle"
        );
        assert!(
            rounds.cycle[c * links..(c + 1) * links]
                .iter()
                .all(|&e| e == cycle),
            "call {c}'s permutations are at its cycle"
        );
        // Each permutation's op: links 0 … LINKS − 1.
        let ops: Vec<u64> = rounds.carry[0][c * links..(c + 1) * links].to_vec();
        assert_eq!(ops, (0..links as u64).collect::<Vec<_>>(), "call {c}");
        if c > 0 {
            assert!(
                cycle > io.cycle[(c - 1) * (links + 2)],
                "the calls in order"
            );
        }
    }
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

/// `rx-ops`' journal natively (`guests/rx-ops`): ten values over `Fp2`, two
/// lanes each, then three base values.
fn ops_journal(input: &[u8]) -> Vec<u8> {
    let fp = |i| Fp::from_u64(lane(input, i));
    let fp2 = |i| Fp2 {
        c0: fp(i),
        c1: fp(i + 1),
    };
    let (a, b, c) = (fp2(0), fp2(2), fp2(4));
    let (x, idx) = (lane(input, 6), lane(input, 7));
    let (alpha, root, nonce) = (fp2(8), fp2(10), fp(12));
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
    ];
    let bases = [0, x >> 16, x & 0xffff];
    pairs
        .iter()
        .flat_map(|v| [v.c0.to_u64(), v.c1.to_u64()])
        .chain(bases)
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// `rx-ops` journals every value natively: `CONST`, `ADD`, `SUB`, `MUL`,
/// `MULADD`, `INV`, `ASSERT_EQ`'s, `READ`'s and both challenges' `c(α)`,
/// `ASSERT_ZERO`'s 0, and `SPLIT`'s parts, each `RANGE`d. Its one call
/// records the frame and an entry an op: five of `RX_IO`, the `RX_ARITH`
/// ones, 143 of `RX_CHAL`, and two permutations, each a `CHECK`'s, of which
/// it reads pairs 0 and 1 (`narrow` 1).
#[test]
fn rx_ops_journals_every_value_and_both_challenges_as_the_native_verifier_draws_them() {
    let input = rx_ops_input();
    let (traces, execution) = run("rx-ops", &input);
    let want = ops_journal(&input);
    assert_eq!(execution.io.output.len(), want.len(), "23 lanes");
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
    assert_eq!(entries(&traces, family::RX_ROUNDS), 2);
    let rounds = traces.delegation(family::RX_ROUNDS).expect("a buffer");
    assert_eq!(rounds.carry[1], [1, 1], "a CHECK's permutation is narrow");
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
// The images
// ---------------------------------------------------------------------------

/// `image`'s one program as its section holds it: `u32 m`, `u32 n`, then
/// the records, little-endian (`docs/spec/rx.md` §3.1).
fn section_of(image: &ProgramImage) -> Vec<u8> {
    let mut out = (image.rx.len() as u32).to_le_bytes().to_vec();
    for program in &image.rx {
        out.extend((program.len() as u32).to_le_bytes());
        out.extend(program.iter().flatten().flat_map(|v| v.to_le_bytes()));
    }
    out
}

/// Each guest declares `RX_RUN` alone and carries one program, of 101 and
/// 450 ops, which derivation admits. Its section is in the ELF once, the
/// bytes the loader read, and in no segment: no op word is in RAM.
#[test]
fn each_image_carries_its_program_in_its_section_and_in_no_segment() {
    for (name, ops) in [("rx-chain", RX_CHAIN_LINKS as usize + 1), ("rx-ops", OPS)] {
        let elf = common::elf(name);
        let image = image(name);
        assert_eq!(image.delegations, [ecall::RX_RUN], "{name}");
        assert_eq!(image.rx.len(), 1, "{name}: one program");
        assert_eq!(image.rx[0].len(), ops, "{name}");
        rx_check(&image).unwrap_or_else(|e| panic!("{name}: {e}"));

        let section = section_of(&image);
        let found = elf
            .windows(section.len())
            .filter(|w| *w == section.as_slice())
            .count();
        assert_eq!(found, 1, "{name}: the section, once");
        // Its first record in no segment's bytes.
        let record = &section[8..8 + 56];
        for segment in &image.segments {
            assert!(
                !segment.bytes.windows(56).any(|w| w == record),
                "{name}: an op word in the segment at {:#x}",
                segment.vaddr
            );
        }
    }
}
