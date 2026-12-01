//! The RX guests' images to derivation (`docs/spec/rx.md` §3,
//! `docs/spec/program.md` §8), `guests/rx-chain` and `guests/rx-ops` built
//! from source with the SDK's encoders:
//!
//! - each one's identity is deterministic, the two differ, and one field of
//!   one record, still a form derivation admits, moves it: the identity binds
//!   every op of every program through the program tables' commitments;
//! - a section corrupted in a record the loader still admits is refused by
//!   derivation, `RxProgram` naming the rule and the rpc; one the loader
//!   refuses is `MalformedRx`.

mod common;

use constants::delegation::rx::arith;
use constants::family;
use loader::{load_elf, LoaderError, ProgramImage, RxRecord};
use program::rx::RxRefusal;
use program::{decode_program, program_identity, ProgramError, ProgramIdentity, ProgramParams};

/// The heights the guests prove at: every family at `2^16`, the RX
/// families' floor, but the cycle-owning ones at `2^20`, which have a circuit
/// there for compiled code's word forms.
fn provable() -> ProgramParams {
    let mut params = common::smallest();
    for (f, h) in params.heights.iter_mut().enumerate() {
        if family::CYCLE_OWNING[f] {
            *h = 1 << 20;
        }
    }
    params
}

fn identity_of(image: &ProgramImage) -> ProgramIdentity {
    let (tables, config) = decode_program(image, &provable()).expect("the image derives");
    program_identity(image, &tables, &config).expect("the identity")
}

/// The rpc of `image`'s first `RX_ARITH` op of `kind`.
fn first_arith(image: &ProgramImage, kind: u32) -> usize {
    image
        .rx
        .iter()
        .flatten()
        .position(|r: &RxRecord| r[0] == family::RX_ARITH as u64 && r[1] == 1 << kind)
        .unwrap_or_else(|| panic!("no RX_ARITH op of kind {kind}"))
}

/// Each guest's identity, twice in one process, is itself, and the two
/// guests' differ. `rx-ops`' first `CONST` with its value moved, a form
/// derivation still admits, has another identity: its `RX_ARITH` program
/// table moved, and with it the family's setup commitment.
#[test]
fn each_rx_guests_identity_is_deterministic_and_bound_to_every_record() {
    let chain = common::guest("rx-chain");
    let ops = common::guest("rx-ops");
    let a = identity_of(&chain);
    assert_eq!(a, identity_of(&chain), "rx-chain, twice");
    let b = identity_of(&ops);
    assert_eq!(b, identity_of(&ops), "rx-ops, twice");
    assert_ne!(a, b, "two guests, two identities");

    let mut moved = ops.clone();
    let rpc = first_arith(&ops, arith::CONST);
    // `CONST`'s value is `(k0, k1)`, fields 5 and 6.
    moved.rx[0][rpc][5] += 1;
    assert_ne!(identity_of(&moved), b, "a CONST's value moved");
}

/// Where the section `image.rx` was read from lies in `elf`: its bytes, `u32
/// m`, `u32 n` and the records (`docs/spec/rx.md` §3.1), found once.
fn section_at(elf: &[u8], image: &ProgramImage) -> usize {
    let mut section = (image.rx.len() as u32).to_le_bytes().to_vec();
    for program in &image.rx {
        section.extend((program.len() as u32).to_le_bytes());
        section.extend(program.iter().flatten().flat_map(|v| v.to_le_bytes()));
    }
    let at: Vec<usize> = elf
        .windows(section.len())
        .enumerate()
        .filter(|(_, w)| *w == section.as_slice())
        .map(|(i, _)| i)
        .collect();
    assert_eq!(at.len(), 1, "the section, once");
    at[0]
}

/// `elf` with field `k` of the record at `rpc` of its one program set to
/// `value`, little-endian: the section is `u32 m`, `u32 n`, then 56 bytes a
/// record.
fn with_field(elf: &[u8], section: usize, rpc: usize, k: usize, value: u64) -> Vec<u8> {
    let mut out = elf.to_vec();
    let at = section + 8 + 56 * rpc + 8 * k;
    out[at..at + 8].copy_from_slice(&value.to_le_bytes());
    out
}

/// `rx-ops` with its first `ADD`'s `da` one past its op, a canonical field
/// naming no op's stamp, loads, and derivation refuses it by rule 2 at that
/// rpc, `Operand`; with the same `ADD` also a `MUL`, by rule 1, `ArithOneKind`,
/// which comes first. Its program count raised to 2, with no second program,
/// and a record's family 28 are each refused by the loader, `MalformedRx`.
#[test]
fn a_corrupted_section_is_refused_by_derivation_or_the_loader() {
    let elf = test_support::guest_elf("rx-ops");
    let image = load_elf(&elf).expect("rx-ops loads");
    let section = section_at(&elf, &image);
    let add = first_arith(&image, arith::ADD);
    let record = image.rx[0][add];
    let derived = |elf: &[u8]| {
        let image = load_elf(elf).expect("the loader admits the record");
        decode_program(&image, &provable())
    };

    // The honest section derives.
    derived(&elf).expect("rx-ops derives");

    // `da`, field 2, one past a multiple of `K`.
    let moved = with_field(&elf, section, add, 2, record[2] + 1);
    match derived(&moved).err() {
        Some(ProgramError::RxProgram { rpc, rule, refusal }) => {
            assert_eq!(
                (rpc, rule, refusal),
                (add as u64, 2, RxRefusal::Operand),
                "a distance naming no op"
            );
        }
        other => panic!("a moved distance derives: {other:?}"),
    }

    // Two kinds' bits in the mask, field 1.
    let two = with_field(&elf, section, add, 1, record[1] | 1 << arith::MUL);
    match derived(&two).err() {
        Some(ProgramError::RxProgram { rpc, rule, refusal }) => {
            assert_eq!(
                (rpc, rule, refusal),
                (add as u64, 1, RxRefusal::ArithOneKind),
                "a mask of two kinds"
            );
        }
        other => panic!("a mask of two kinds derives: {other:?}"),
    }

    // What the loader refuses: a second program the section does not hold,
    // and a family that is not RX's.
    let mut counted = elf.clone();
    counted[section..section + 4].copy_from_slice(&2u32.to_le_bytes());
    assert_eq!(load_elf(&counted).err(), Some(LoaderError::MalformedRx));
    let foreign = with_field(&elf, section, add, 0, 28);
    assert_eq!(load_elf(&foreign).err(), Some(LoaderError::MalformedRx));
}
