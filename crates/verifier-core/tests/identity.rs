//! The program identity over circuit digests (`docs/spec/program.md` §8), on
//! the core's synthetic key: a circuit digest is one `FAMILY_CIRCUIT` message
//! and `digest()`, the identity absorbs each family's under `CIRCUIT_DIGEST`,
//! and one artifact byte moves both. Each digest is bound into every
//! challenge, so a shard proof made under the key is refused under one whose
//! digest moved; and a key carrying an identity of another recipe — v2.0.0's,
//! or the digests out of order — is refused at load. Light: no proof, and no
//! commitment computed. `program`'s `tests/identity.rs` holds the recipe on
//! real programs, and their pins.

mod common;

use common::{shell, statement, vk};
use constants::transcript_tags as tags;
use field::Fp;
use transcript::{Digest, Transcript};
use verifier_core::{
    circuit_bytes, circuit_digest, global_commit, identity_digest, reduce_shard, FamilyCircuit,
    Opening, ProgramIdentity, VerifyError, VerifyingKey,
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

/// The identity's messages 1 to 4 under key `k`, which stage B left as they
/// were: `PROGRAM_IDENTITY`, `VM_CONFIG`, `PROGRAM_ENTRY`, a
/// `SETUP_COMMITMENT` per family.
fn head(k: &VerifyingKey) -> Transcript {
    let fp = |x: u32| Fp::from_u64(x as u64);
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
}

/// The identity `k`'s messages 1 to 4 and then `digests`, one
/// `CIRCUIT_DIGEST` each, in order, give.
fn identity_of(k: &VerifyingKey, digests: &[Digest]) -> ProgramIdentity {
    let mut t = head(k);
    for d in digests {
        t.append_scalars(tags::CIRCUIT_DIGEST, d);
    }
    ProgramIdentity(t.digest())
}

/// v2.0.0's identity of `k`'s parts: each circuit's bytes under
/// `FAMILY_CIRCUIT` in place of its digest.
fn v2_identity(k: &VerifyingKey) -> ProgramIdentity {
    let mut t = head(k);
    for c in &k.circuits {
        t.append_bytes(tags::FAMILY_CIRCUIT, &circuit_bytes(c));
    }
    ProgramIdentity(t.digest())
}

/// The identity rebuilt by hand, both levels: `PROGRAM_IDENTITY`,
/// `VM_CONFIG`, `PROGRAM_ENTRY`, a `SETUP_COMMITMENT` per family, then a
/// `CIRCUIT_DIGEST` per family, its circuit digest's 8 lanes, and `digest()`.
/// v2.0.0's recipe, each circuit's bytes under `FAMILY_CIRCUIT` in place of
/// its digest, gives another identity: stage B's change moves every one.
#[test]
fn the_identity_absorbs_each_circuit_digest() {
    let k = vk();
    let digests: Vec<Digest> = k.circuits.iter().map(by_hand).collect();
    let identity = identity_of(&k, &digests);
    assert_eq!(identity, k.identity, "the recipe");
    assert_ne!(v2_identity(&k), identity, "v2.0.0's recipe");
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

/// **Each circuit digest is bound into every challenge** (`docs/spec/
/// program.md` §8; `docs/spec/proof.md` §2, G3, and §6, step 5). The identity
/// a key would have with one family's circuit digest moved — its first lane,
/// each family in turn — is another identity; G3 absorbs it, so the global
/// phase draws other memory challenges and another digest; and a shard proof
/// made under the honest key, which passes step 5 there, is refused at step 5
/// under that one, `Statement`.
#[test]
fn each_circuit_digest_is_bound_into_every_challenge() {
    let (k, public) = (vk(), statement());
    let digests: Vec<Digest> = k.circuits.iter().map(circuit_digest).collect();
    assert_eq!(identity_of(&k, &digests), k.identity);
    let honest = global_commit(&k, &public, 0);
    let proof = shell(&k, &public);
    let seed = VerifyError::Statement("the proof was made for another statement");
    let past_step_5 = reduce_shard(&k, &proof, &Opening::default(), &public, 0);
    assert!(
        matches!(past_step_5, Err(VerifyError::Malformed(_))),
        "the shell passes step 5 under its own key: {past_step_5:?}"
    );
    for (i, c) in k.circuits.iter().enumerate() {
        let family = c.family;
        let mut moved = digests.clone();
        moved[i][0] += Fp::ONE;
        let key = VerifyingKey {
            identity: identity_of(&k, &moved),
            ..k.clone()
        };
        assert_ne!(key.identity, k.identity, "family {family}");
        let g = global_commit(&key, &public, 0);
        assert_ne!(g.digest, honest.digest, "family {family}");
        for (j, (x, y)) in g.memory.iter().zip(&honest.memory).enumerate() {
            assert_ne!(x, y, "family {family}: memory challenge {j}");
        }
        assert_eq!(
            reduce_shard(&key, &proof, &Opening::default(), &public, 0),
            Err(seed),
            "family {family}"
        );
    }
}

/// **A key carrying an identity of another recipe is refused at load**
/// (`docs/spec/program.md` §8; `docs/spec/proof.md` §7.2): v2.0.0's, each
/// circuit's bytes in place of its digest, and the digests absorbed with two
/// families' swapped name the key's own parts and are other identities, which
/// the load rule refuses — `check` in memory, and `from_bytes` on the wire.
#[test]
fn a_key_carrying_another_recipes_identity_is_refused() {
    let k = vk();
    let mut swapped: Vec<Digest> = k.circuits.iter().map(circuit_digest).collect();
    swapped.swap(0, 1);
    for (recipe, identity) in [
        ("v2.0.0's recipe", v2_identity(&k)),
        ("two digests swapped", identity_of(&k, &swapped)),
    ] {
        assert_ne!(identity, k.identity, "{recipe}");
        let key = VerifyingKey {
            identity,
            ..k.clone()
        };
        let e = key.check().unwrap_err();
        assert!(
            e.contains("the identity is not the digest"),
            "{recipe}: {e}"
        );
        assert!(
            VerifyingKey::from_bytes(&key.to_bytes()).is_err(),
            "{recipe}"
        );
    }
}
