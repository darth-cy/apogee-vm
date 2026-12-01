//! The program identity over circuit digests (`docs/spec/program.md` §8), on
//! the core's synthetic key: a circuit digest is one `FAMILY_CIRCUIT` message
//! and `digest()`, the identity absorbs each family's under `CIRCUIT_DIGEST`,
//! and one artifact byte moves both. Light: no proof, and no commitment
//! computed. `program`'s `tests/identity.rs` holds the recipe on real
//! programs, and their pins.

mod common;

use common::vk;
use constants::transcript_tags as tags;
use field::Fp;
use transcript::{Digest, Transcript};
use verifier_core::{
    circuit_bytes, circuit_digest, identity_digest, FamilyCircuit, ProgramIdentity,
};

/// A circuit's digest by hand: a fresh sponge, one `FAMILY_CIRCUIT` message of
/// the circuit as a key carries it, then `digest()`.
fn by_hand(c: &FamilyCircuit) -> Digest {
    let mut t = Transcript::new();
    t.append_bytes(tags::FAMILY_CIRCUIT, &circuit_bytes(c));
    t.digest()
}

/// `circuit_digest` is that recipe for every circuit of the key, and the
/// key's circuits, each another family's, have distinct digests.
#[test]
fn a_circuit_digest_is_one_family_circuit_message() {
    let k = vk();
    let digests: Vec<Digest> = k.circuits.iter().map(circuit_digest).collect();
    for (c, d) in k.circuits.iter().zip(&digests) {
        assert_eq!(*d, by_hand(c), "family {}", c.family);
    }
    for (i, a) in digests.iter().enumerate() {
        for b in &digests[i + 1..] {
            assert_ne!(a, b);
        }
    }
}

/// The identity rebuilt by hand, both levels: `PROGRAM_IDENTITY`,
/// `VM_CONFIG`, `PROGRAM_ENTRY`, a `SETUP_COMMITMENT` per family, then a
/// `CIRCUIT_DIGEST` per family, its circuit digest's 8 lanes, and `digest()`.
/// v2.0.0's recipe, each circuit's bytes under `FAMILY_CIRCUIT` in place of
/// its digest, gives another identity: stage B's change moves every one.
#[test]
fn the_identity_absorbs_each_circuit_digest() {
    let k = vk();
    let fp = |x: u32| Fp::from_u64(x as u64);
    // Messages 1 to 4, which stage B left as they were.
    let head = || {
        let mut t = Transcript::new();
        t.append_scalars(tags::PROGRAM_IDENTITY, &[fp(k.code_version)]);
        let mut config: Vec<Fp> = k.config.families.iter().map(|(f, _)| fp(*f)).collect();
        config.extend(k.config.families.iter().map(|(_, h)| fp(*h)));
        config.push(fp(k.config.bytecode_size_words));
        t.append_scalars(tags::VM_CONFIG, &config);
        t.append_scalar(tags::PROGRAM_ENTRY, fp(k.entry_pc));
        for c in &k.setup_commitments {
            t.append_scalars(tags::SETUP_COMMITMENT, &c.0.concat());
        }
        t
    };

    let mut t = head();
    for c in &k.circuits {
        t.append_scalars(tags::CIRCUIT_DIGEST, &by_hand(c));
    }
    let identity = ProgramIdentity(t.digest());
    assert_eq!(identity, k.identity, "the recipe");

    let mut v2 = head();
    for c in &k.circuits {
        v2.append_bytes(tags::FAMILY_CIRCUIT, &circuit_bytes(c));
    }
    assert_ne!(ProgramIdentity(v2.digest()), identity, "v2.0.0's recipe");
}

/// One artifact byte, flipped, moves its circuit's digest and the identity:
/// in each circuit of the key in turn, the first byte of its first column
/// name, which the artifact's wire form carries.
#[test]
fn one_artifact_byte_moves_its_circuit_digest_and_the_identity() {
    let k = vk();
    let identity = |circuits: &[FamilyCircuit]| {
        identity_digest(
            k.code_version,
            &k.config,
            k.entry_pc,
            &k.setup_commitments,
            circuits,
        )
    };
    assert_eq!(identity(&k.circuits), k.identity);

    for (i, honest) in k.circuits.iter().enumerate() {
        let mut circuits = k.circuits.clone();
        let artifact = &mut circuits[i].artifact;
        let name = artifact
            .memory
            .iter_mut()
            .chain(artifact.witness.iter_mut())
            .chain(artifact.setup.iter_mut())
            .find(|n| !n.is_empty())
            .expect("a circuit names a committed column");
        // ASCII, so the low bit of its first byte flips it to another
        // character of one byte, and the name keeps its length.
        assert!(name.is_ascii(), "{name}");
        let mut bytes = std::mem::take(name).into_bytes();
        bytes[0] ^= 1;
        *name = String::from_utf8(bytes).expect("ASCII");

        let (was, is) = (honest.artifact.to_bytes(), circuits[i].artifact.to_bytes());
        assert_eq!(was.len(), is.len());
        let moved = was.iter().zip(&is).filter(|(a, b)| a != b).count();
        assert_eq!(moved, 1, "one artifact byte");

        let family = honest.family;
        assert_ne!(
            circuit_digest(&circuits[i]),
            circuit_digest(honest),
            "family {family}'s circuit digest"
        );
        assert_ne!(identity(&circuits), k.identity, "family {family}");
    }
}
