//! The core's wire forms, `docs/spec/proof.md` §9, and a key's load
//! rules, §7.2: every value round-trips byte for byte, and every refusal is an
//! `Err` naming what it refused — never a panic.

mod common;

use std::sync::Arc;

use common::{jbs_vk, shell, statement, vk, ADD, JBS};
use constants::family;
use field::{Fp, Fp2};
use gkr_verify::{GkrProof, SumcheckProof};
use pcs_verify::SETUP_LEN;
use verifier_core::{
    identity_digest, Commitment, PublicInputs, Setup, ShardProof, VerifyingKey, VmConfig,
};

/// A commitment's bytes: its count, then each payload's count and lanes.
fn commitment_bytes(c: &Commitment) -> usize {
    4 + c.0.iter().map(|p| 4 + 8 * p.len()).sum::<usize>()
}

/// An integer, embedded in `Fp2`.
fn x(v: u64) -> Fp2 {
    Fp::from_u64(v).into()
}

/// The largest `Fp2` value: both halves `p − 1`.
const TOP: Fp2 = Fp2 {
    c0: Fp::MINUS_ONE,
    c1: Fp::MINUS_ONE,
};

fn round_trip_proof() -> ShardProof {
    let mut p = shell(&vk(), &statement());
    p.gkr = GkrProof {
        layers: vec![
            SumcheckProof {
                rounds: vec![[x(1), x(2), x(3), TOP]],
                final_evals: vec![x(5), x(6)],
            },
            SumcheckProof {
                rounds: vec![],
                final_evals: vec![x(7)],
            },
        ],
    };
    p.outputs = vec![x(8), TOP];
    p
}

/// Every type round-trips byte for byte, and its encoding is its only one.
#[test]
fn every_value_round_trips_byte_for_byte() {
    let public = statement();
    let bytes = public.to_bytes();
    assert_eq!(PublicInputs::from_bytes(&bytes), Ok(public.clone()));
    assert_eq!(PublicInputs::from_bytes(&bytes).unwrap().to_bytes(), bytes);

    let proof = round_trip_proof();
    let bytes = proof.to_bytes();
    assert_eq!(ShardProof::from_bytes(&bytes), Ok(proof.clone()));
    assert_eq!(ShardProof::from_bytes(&bytes).unwrap().to_bytes(), bytes);

    let mut setups = Vec::new();
    for key in [vk(), jbs_vk()] {
        assert_eq!(key.check(), Ok(()));
        let bytes = key.to_bytes();
        // The setup is not on the wire: the loader attaches it, the setup's
        // first `SETUP_LEN` coefficients whatever the key.
        let back = VerifyingKey::from_bytes(&bytes).expect("the key loads");
        assert_eq!(back.pcs, Setup::expand(SETUP_LEN));
        assert_eq!(
            VerifyingKey {
                pcs: key.pcs.clone(),
                ..back.clone()
            },
            key
        );
        assert_eq!(back.to_bytes(), bytes);
        setups.push(back.pcs);
    }
    // Expanded once a process: every key holds the one expansion.
    assert!(Arc::ptr_eq(&setups[0].0, &setups[1].0));
}

/// The layouts are §9's, read back field by field from the bytes.
#[test]
fn the_layouts_are_the_specs() {
    let proof = round_trip_proof();
    let b = proof.to_bytes();
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    let u64_at = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
    assert_eq!(u32_at(0), ADD);
    assert_eq!(u32_at(4), 0);
    assert_eq!((u64_at(8), u64_at(16)), (0, 1 << 38));
    assert_eq!(&b[24..40], &proof.global_digest.to_bytes());
    // The witness commitment: its slice count, then each payload.
    let w = &proof.witness_commitment;
    assert_eq!(u32_at(40) as usize, w.0.len());
    assert_eq!(u32_at(44) as usize, w.0[0].len());
    let outputs = 40 + commitment_bytes(w);
    assert_eq!(u32_at(outputs), 2);
    let gkr = outputs + 4 + 2 * 16;
    assert_eq!(u32_at(gkr), 2, "two transitions");
    assert_eq!(u32_at(gkr + 4), 1, "transition 0's one round");
    // The opening, empty: no fold, then the terminal — its tensor's partials
    // and rounds, its partials, digest, nonce and response.
    let opening = gkr + 4 + (4 + 4 * 16 + 4 + 2 * 16) + (4 + 4 + 16);
    assert_eq!(u32_at(opening), 0, "no fold");
    assert_eq!(b.len(), opening + 4 + (2 * 16 + 4) + 4 + 8 * 8 + 4 + 4);

    // A status of its own, so that the bytes below are found by value: the
    // wire form carries any status, and step 0 is what refuses one but 0.
    let mut public = statement();
    public.exit_status = 42;
    public.boundary.reg_values[9] = 42;
    let b = public.to_bytes();
    // input (4 + 3), output (4), status, counts (4 + 24 — six families),
    // windows (4), then the 95 boundary scalars of 8 bytes: x10's low word is
    // scalar 33 + 9.
    let boundary = 7 + 4 + 4 + (4 + 4 * 6) + 4;
    assert_eq!(u32::from_le_bytes(b[11..15].try_into().unwrap()), 42);
    assert_eq!(
        &b[boundary + 8 * 42..boundary + 8 * 43],
        &Fp::from_u64(42).to_bytes()
    );
    // Four shards' memory commitments, then their root pairs of two 16-byte
    // `Fp2` values: the init window, add/sub, and the two public windows.
    let commitments = boundary + 95 * 8;
    assert_eq!(
        u32::from_le_bytes(b[commitments..commitments + 4].try_into().unwrap()),
        4
    );
    let roots = commitments
        + 4
        + public
            .memory_commitments
            .iter()
            .map(commitment_bytes)
            .sum::<usize>();
    assert_eq!(b.len(), roots + 4 + 4 * 32);

    // The key: the header up to the setup commitments, one per family, then
    // the circuits.
    let key = jbs_vk();
    let b = key.to_bytes();
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    assert_eq!(u32_at(0), family::CODE_VERSION);
    let config = key.config.to_bytes();
    assert_eq!(u32_at(4) as usize, config.len());
    assert_eq!(&b[8..8 + config.len()], &config);
    let mut at = 8 + config.len();
    assert_eq!(u32_at(at), 0x1_0000, "the entry pc");
    assert_eq!(&b[at + 4..at + 68], &key.identity.to_bytes());
    at += 68;
    assert_eq!(
        u32_at(at),
        key.config.families.len() as u32,
        "one setup commitment per family"
    );
    at += 4 + key
        .setup_commitments
        .iter()
        .map(commitment_bytes)
        .sum::<usize>();
    assert_eq!(
        u32_at(at),
        key.config.families.len() as u32,
        "one circuit per family"
    );
    assert_eq!(u32_at(at + 4), family::ADD_SUB_LUI_AUIPC);
    let artifact = key.circuits[0].artifact.to_bytes();
    assert_eq!(u32_at(at + 8) as usize, artifact.len());
    assert_eq!(&b[at + 12..at + 12 + artifact.len()], &artifact);
}

/// A fold's opening is one payload an opening slice, `list<list<Fp>>`: two
/// payloads, each after its own count, round-trip byte for byte.
#[test]
fn an_opening_of_two_slices_round_trips() {
    use pcs_verify::proof::{Fold, Proof};
    use verifier_core::wire::{Reader, Writer};
    let payload = |v: u64| vec![Fp::from_u64(v); 16];
    let mut proof = Proof::default();
    proof.folds.push(Fold {
        tensor: None,
        opening: vec![payload(1), payload(2)],
        nonce: 3,
        successor: vec![payload(4)],
        digest: None,
        norm: None,
        range: Vec::new(),
        fused: Vec::new(),
        value: x(5),
    });
    let mut w = Writer::new();
    verifier_core::write_opening(&mut w, &proof);
    let b = w.bytes;
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    // The fold count and the tensor's presence byte, then the opening: its
    // payload count, then each payload's count and lanes.
    assert_eq!(u32_at(0), 1);
    assert_eq!(u32_at(5), 2, "two opening payloads");
    for (at, lane) in [(9, 1), (9 + 4 + 16 * 8, 2)] {
        assert_eq!(u32_at(at), 16);
        assert_eq!(&b[at + 4..at + 12], &Fp::from_u64(lane).to_bytes());
    }
    let mut r = Reader::new(&b);
    assert_eq!(verifier_core::read_opening(&mut r), Ok(proof));
    assert_eq!(r.finish(), Ok(()));
}

/// Every refusal of the three readers is an `Err`: truncation — at every
/// length for the statement and the proof, and for the key at every length
/// before its circuits and one in 97 after — a trailing byte, a count the bytes
/// left cannot hold, a field element at the modulus, a boundary scalar out of
/// its range, and a key with a bit flipped.
#[test]
fn the_readers_refuse_rather_than_panic() {
    let public = statement().to_bytes();
    let proof = round_trip_proof().to_bytes();
    for cut in 0..public.len() {
        assert!(
            PublicInputs::from_bytes(&public[..cut]).is_err(),
            "public at {cut}"
        );
    }
    for cut in 0..proof.len() {
        assert!(
            ShardProof::from_bytes(&proof[..cut]).is_err(),
            "proof at {cut}"
        );
    }
    let mut long = public.clone();
    long.push(0);
    assert_eq!(
        PublicInputs::from_bytes(&long),
        Err("bytes follow the value")
    );
    let mut long = proof.clone();
    long.push(0);
    assert_eq!(ShardProof::from_bytes(&long), Err("bytes follow the value"));

    // A count far past the bytes: the witness commitment's.
    let mut huge = proof.clone();
    huge[40..44].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(
        ShardProof::from_bytes(&huge),
        Err("a count is longer than the bytes left")
    );
    // The digest at the modulus, in either half.
    for half in [24, 32] {
        let mut modulus = proof.clone();
        let mut p = Fp::MINUS_ONE.to_bytes();
        p[0] += 1;
        modulus[half..half + 8].copy_from_slice(&p);
        assert_eq!(
            ShardProof::from_bytes(&modulus),
            Err("a field element is not canonical")
        );
    }

    // A boundary timestamp of 2^38 and a boundary value of 2^32.
    let boundary = 7 + 4 + 4 + (4 + 4 * 6) + 4;
    let mut ts = public.clone();
    ts[boundary..boundary + 8].copy_from_slice(&Fp::from_u64(1 << 38).to_bytes());
    assert_eq!(
        PublicInputs::from_bytes(&ts),
        Err("a boundary timestamp is not below 2^38")
    );
    let mut ts = public.clone();
    ts[boundary..boundary + 8].copy_from_slice(&Fp::from_u64((1 << 38) - 1).to_bytes());
    assert!(
        PublicInputs::from_bytes(&ts).is_ok(),
        "2^38 − 1 is a timestamp"
    );
    // A timestamp and a value with their top byte set, whose low bytes are in
    // range: refused, not truncated to the honest statement.
    for (at, reason) in [
        (boundary + 10 * 8, "a boundary timestamp is not below 2^38"),
        (boundary + 42 * 8, "a boundary value word is not below 2^32"),
        (boundary + 73 * 8, "a boundary value word is not below 2^32"),
    ] {
        let mut wide = public.clone();
        wide[at + 7] ^= 1;
        assert_eq!(
            PublicInputs::from_bytes(&wide),
            Err(reason),
            "byte {}",
            at + 7
        );
    }
    // x1's low word, then its high word, at 2^32: each scalar is one word.
    for at in [33, 64] {
        let mut v = public.clone();
        let word = boundary + at * 8;
        v[word..word + 8].copy_from_slice(&Fp::from_u64(1 << 32).to_bytes());
        assert_eq!(
            PublicInputs::from_bytes(&v),
            Err("a boundary value word is not below 2^32"),
            "scalar {at}"
        );
    }

    // Both keys, `jbs_vk`'s with its family reading the generic table.
    for honest in [vk(), jbs_vk()] {
        // Every truncation of everything before the circuits, and one cut in
        // every 97 bytes of the circuits; a trailing byte.
        let key = honest.to_bytes();
        let header = {
            let mut bare = honest.clone();
            bare.circuits.clear();
            bare.to_bytes().len() - 4
        };
        let cuts = (0..header + 4).chain((header + 4..key.len()).step_by(97));
        for cut in cuts {
            assert!(
                VerifyingKey::from_bytes(&key[..cut]).is_err(),
                "key at {cut}"
            );
        }
        let mut long = key.clone();
        long.push(0);
        assert!(VerifyingKey::from_bytes(&long).is_err(), "a trailing byte");

        // A flipped bit is refused, never loaded and never a panic: one bit of
        // every byte before the circuits, the bit rotating with the byte, and
        // every bit of one byte in every 1009 of the circuits. A flip in the
        // counts and lengths up front is where a reader would over-read or
        // over-allocate; anywhere else the identity or the registry's bytes no
        // longer match.
        let header_flips = (0..header).map(|byte| (byte, byte % 8));
        let circuit_flips = (header..key.len())
            .step_by(1009)
            .flat_map(|byte| (0..8).map(move |bit| (byte, bit)));
        for (byte, bit) in header_flips.chain(circuit_flips) {
            let mut flipped = key.clone();
            flipped[byte] ^= 1 << bit;
            assert!(
                VerifyingKey::from_bytes(&flipped).is_err(),
                "byte {byte} bit {bit} flipped still loads"
            );
        }
    }
}

/// A key's load rules, §7.2: each edit to an honest key refused, naming it.
#[test]
fn a_key_that_breaks_a_load_rule_is_refused() {
    let honest = vk();
    let mut cases: Vec<(&str, VerifyingKey)> = Vec::new();

    let mut k = honest.clone();
    k.code_version = 2;
    cases.push(("code version 2", k));
    let mut k = honest.clone();
    k.identity.0[0] += Fp::ONE;
    cases.push(("the identity is not the digest", k));
    let mut k = honest.clone();
    k.entry_pc += 4;
    cases.push(("the identity is not the digest", k));
    let mut k = honest.clone();
    k.circuits.swap(1, 2);
    cases.push(("the key's circuits are not its config's families", k));
    let mut k = honest.clone();
    k.circuits.pop();
    cases.push(("not one circuit per config family", k));
    let mut k = honest.clone();
    k.circuits[0].channels.swap(0, 1);
    cases.push(("the circuit is not the protocol's", k));
    let mut k = honest.clone();
    k.circuits[0].artifact.layers[0].enforcing.pop();
    cases.push(("the circuit is not the protocol's", k));
    let mut k = honest.clone();
    k.circuits[1] = constraints::family_circuit(family::INIT_TEARDOWN, 18).unwrap();
    cases.push(("the circuit is not the protocol's", k));

    // A config the circuits still match, at another height: the add/sub
    // family has no circuit below 2^19.
    let mut k = honest.clone();
    k.config.families[0].1 = 1 << 18;
    k.identity = identity_digest(
        k.code_version,
        &k.config,
        k.entry_pc,
        &k.setup_commitments,
        &k.circuits,
    );
    cases.push(("no circuit proves it at height", k));
    let mut k = honest.clone();
    k.setup_commitments.pop();
    cases.push(("not one setup commitment per config family", k));
    let mut k = honest.clone();
    k.setup_commitments[0].0.pop();
    k.identity = identity_digest(
        k.code_version,
        &k.config,
        k.entry_pc,
        &k.setup_commitments,
        &k.circuits,
    );
    cases.push(("the setup commitment is not its setup columns' shape", k));
    let mut k = honest.clone();
    k.config.families[1].1 = 1 << 18;
    cases.push(("not one a program derives", k));
    let mut k = honest.clone();
    k.config.bytecode_size_words += 1;
    cases.push(("the identity is not the digest", k));

    for (want, k) in cases {
        let e = k.check().unwrap_err();
        assert!(e.contains(want), "expected `{want}`: {e}");
        assert!(VerifyingKey::from_bytes(&k.to_bytes()).is_err(), "{want}");
    }

    // A key whose config names a family its circuits do not: add/sub's
    // circuit under a config of `JUMP_BRANCH_SLT` alone, whose circuit exists.
    let mut k = honest.clone();
    k.config = VmConfig {
        families: {
            let mut f = vec![(JBS, 1 << 20), (7, 1 << 16), (8, 1 << 16)];
            f.extend(common::window_families(1 << 16));
            f
        },
        bytecode_size_words: 1 << 20,
    };
    k.identity = identity_digest(
        k.code_version,
        &k.config,
        k.entry_pc,
        &k.setup_commitments,
        &k.circuits,
    );
    let e = k.check().unwrap_err();
    assert!(
        e.contains("the key's circuits are not its config's families"),
        "{e}"
    );
    // An in-memory key the decoder could not produce: a channel spec naming
    // an inner column, which no key serializes. The registry refuses it
    // before the identity would hash it.
    let mut k = honest.clone();
    k.circuits[0].channels[0].multiplicity = constraints::PolyAddress::Inner {
        layer: 1,
        offset: 0,
    };
    let e = k.check().unwrap_err();
    assert!(e.contains("the circuit is not the protocol's"), "{e}");
}
