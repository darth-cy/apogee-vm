//! v2.0.0's circuits, held byte for byte: the SHA-256 of [`circuit_bytes`] for
//! every family v2.0.0 registers at every menu height it builds, against
//! `tests/vectors/circuit-digests.txt`.
//!
//! A program's identity digests `circuit_bytes` for every family of its
//! config (`docs/spec/program.md` §8). `tests/root_geometry.rs` holds the
//! shapes a key's commitments rest on, not these bytes, and `program`'s
//! identity pins hold only the families `fib` and `mul_free` derive, which
//! declare no delegation. Stage C extends `constraints::delegation`'s builder,
//! keys `poseidon2::rounds` for RX and builds `ADD_SUB_LUI_AUIPC` at `2^16`,
//! and must move no circuit v2.0.0 had: this is its gate. A difference is
//! reported, never re-recorded to pass.
//!
//! **Ignored until it is recorded**: every digest of the fixture reads
//! `unrecorded` until the first run on the dev server, at a commit where no
//! v2.0.0 circuit has moved; the fixture's header says how.

use constants::family;
use test_support::{sha256, to_hex};
use verifier_core::circuit_bytes;

/// Comment lines open with `#`; every other line is one shape and its digest.
const RECORDED: &str = include_str!("vectors/circuit-digests.txt");

/// What a digest reads before it is recorded.
const UNRECORDED: &str = "unrecorded";

/// v2.0.0's shapes, `tests/vectors/root-geometry.txt`'s lines: the seven
/// instruction families at `2^20` and `2^22`, the five window families and
/// `POSEIDON2_ROUNDS` at all five heights, every other delegation family at
/// the four from `2^16`.
const SHAPES: usize = 84;

fn name(f: u32) -> &'static str {
    use family as x;
    match f {
        x::ADD_SUB_LUI_AUIPC => "ADD_SUB_LUI_AUIPC",
        x::JUMP_BRANCH_SLT => "JUMP_BRANCH_SLT",
        x::BITWISE => "BITWISE",
        x::MUL_DIV => "MUL_DIV",
        x::MEM_WORD => "MEM_WORD",
        x::MEM_SUBWORD => "MEM_SUBWORD",
        x::ATOMICS => "ATOMICS",
        x::INIT_TEARDOWN => "INIT_TEARDOWN",
        x::ZERO_WINDOWS => "ZERO_WINDOWS",
        x::PUBLIC_INPUT => "PUBLIC_INPUT",
        x::PUBLIC_OUTPUT => "PUBLIC_OUTPUT",
        x::ADVICE_WINDOWS => "ADVICE_WINDOWS",
        x::POSEIDON2 => "POSEIDON2",
        x::POSEIDON2_ROUNDS => "POSEIDON2_ROUNDS",
        x::MUL_DIV_U256 => "MUL_DIV_U256",
        x::FALCON => "FALCON",
        x::FALCON_SPLIT => "FALCON_SPLIT",
        x::FALCON_PRODUCT => "FALCON_PRODUCT",
        x::FALCON_SAMPLE => "FALCON_SAMPLE",
        x::FALCON_DECODE => "FALCON_DECODE",
        x::MPT => "MPT",
        x::MPT_NODES => "MPT_NODES",
        x::MPT_ROUNDS => "MPT_ROUNDS",
        _ => panic!("family {f} is not v2.0.0's"),
    }
}

/// One shape's line as the registry builds it now: the family, its id, its
/// trace variables and its circuit's digest, `none` where it builds none.
fn line(f: u32, vars: u32) -> String {
    let digest = constraints::family_circuit(f, vars)
        .map_or("none".to_string(), |c| to_hex(&sha256(&circuit_bytes(&c))));
    format!("{:<17} {f:>2} {vars:>2}  {digest}", name(f))
}

/// Every v2.0.0 circuit is the registry's byte for byte: each recorded shape
/// still builds, to the bytes it was recorded with.
#[test]
#[ignore = "record at the first dev-server run"]
fn every_v2_circuit_keeps_its_bytes() {
    let recorded: Vec<&str> = RECORDED
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(recorded.len(), SHAPES, "v2.0.0's shapes, a line each");

    let mut now = Vec::new();
    let mut moved = Vec::new();
    for l in &recorded {
        let fields: Vec<&str> = l.split_whitespace().collect();
        let [_, id, vars, digest] = fields[..] else {
            panic!("a line is a family, its id, n and a digest: {l:?}");
        };
        let f: u32 = id.parse().expect("a family id");
        let vars: u32 = vars.parse().expect("trace variables");
        let current = line(f, vars);
        if digest != UNRECORDED && *l != current {
            moved.push(format!("{l}\n  is now\n{current}"));
        }
        now.push(current);
    }
    assert!(
        moved.is_empty(),
        "a v2.0.0 circuit moved (tests/vectors/circuit-digests.txt):\n{}",
        moved.join("\n")
    );
    let unrecorded = recorded.iter().filter(|l| l.ends_with(UNRECORDED)).count();
    assert!(
        unrecorded == 0,
        "{unrecorded} of {SHAPES} digests are not recorded. At a commit where no v2.0.0 \
         circuit has moved, these are the lines to record:\n{}",
        now.join("\n")
    );
}
