//! Steps 11 and 12 (`docs/spec/proof.md` §6): the setup claim an opening
//! batch leaves, which `verify_opening_batch` returns unchecked, and
//! `check_setup_claim`, which holds it to the key's setup and is the one step
//! that reads the setup.
//!
//! The first test is a claim alone, over a short prefix: true at the cube's
//! vertices and at a random point by a direct sum, refused moved in any part.
//! The second is a real opening of the synthetic statement's public input
//! window, committed and opened by `pcs` over the prefix its batch reads: it
//! passes step 11 under any key, with one claim, and only step 12 tells the
//! key it was proved over from a key whose setup differs. The third is the
//! same opening under the global phase of another layer, which step 11
//! refuses: the layer G1 absorbs binds the opening too.

mod common;

use common::{statement, vk, PIN};
use field::{Fp, Fp2};
use pcs::sample::setup_prefix;
use pcs::{commit, open, setup_need, Schedule, ShardOpener, Source, GROUPING};
use poly::{MultilinearPoly, PolyBacking};
use transcript::Digest;
use verifier_core::{
    batch_transcript, check_setup_claim, committed_groups, derive_global_phase, opening_shape,
    verify_opening_batch, ColumnClaims, Commitment, GkrProof, GlobalChallenges, OpeningBatch,
    PublicInputs, Setup, SetupClaim, ShardProof, VerifyError, VerifyingKey, SETUP_VARS,
    TRIVIAL_TS_WINDOW,
};

/// Step 12's refusal.
const FALSE: VerifyError = VerifyError::Opening("the setup claim does not hold");

fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

/// The synthetic key with `prefix` as its setup.
fn keyed(prefix: &[Fp]) -> VerifyingKey {
    VerifyingKey {
        pcs: Setup(prefix.into()),
        ..vk()
    }
}

/// The cube's vertex at index `i`: variable `j` is bit `j` of `i`, as in
/// every scan and in `setup_eval`.
fn vertex(i: usize) -> [Fp2; SETUP_VARS] {
    core::array::from_fn(|j| {
        if ((i >> j) & 1) == 1 {
            Fp2::ONE
        } else {
            Fp2::ZERO
        }
    })
}

/// `S̃(ρ)` by its definition, `Σ_i S[i]·eq(ρ, i)`: each coefficient of
/// `prefix` times the product over the variables of `ρ_j` or `1 − ρ_j`, as
/// bit `j` of its index is 1 or 0. It shares nothing with `setup_eval`'s
/// half tables.
fn direct(prefix: &[Fp], rho: &[Fp2; SETUP_VARS]) -> Fp2 {
    let mut sum = Fp2::ZERO;
    for (i, &s) in prefix.iter().enumerate() {
        let mut eq = Fp2::ONE;
        for (j, &r) in rho.iter().enumerate() {
            eq *= if ((i >> j) & 1) == 1 { r } else { Fp2::ONE - r };
        }
        sum += Fp2::from(s) * eq;
    }
    sum
}

/// **Step 12 holds a true claim and refuses a false one as `Opening`**
/// (`docs/spec/proof.md` §6, `docs/spec/pcs.md` §7.3): `S̃(ρ) = s` over the
/// key's setup, its extension over 22 variables, zero past its end. Over a
/// prefix of 64 coefficients a claim is true at a vertex of the cube with
/// that vertex's coefficient — 0 past the prefix — and at a random point with
/// the direct sum. It is refused with `s + 1`, with one coordinate of `ρ`
/// moved, under a key whose setup has one coefficient moved, and under a key
/// with no setup. It reads the setup and the claim alone: a key of another
/// identity with the same setup answers the same.
#[test]
fn check_setup_claim_holds_a_true_claim_and_refuses_a_false_one_as_opening() {
    let mut rng = test_support::Rng::new(0x5e7c);
    let prefix: Vec<Fp> = (0..64).map(|_| Fp::from_u64(rng.next_u64())).collect();
    let key = keyed(&prefix);
    for i in [0, 1, 2, 37, 63] {
        let claim = SetupClaim {
            rho: vertex(i),
            s: Fp2::from(prefix[i]),
        };
        assert_eq!(check_setup_claim(&key, &claim), Ok(()), "vertex {i}");
        let s = claim.s + Fp2::ONE;
        assert_eq!(
            check_setup_claim(&key, &SetupClaim { s, ..claim }),
            Err(FALSE),
            "vertex {i}, s + 1"
        );
    }
    for i in [64, 1 << 21, (1 << SETUP_VARS) - 1] {
        let claim = SetupClaim {
            rho: vertex(i),
            s: Fp2::ZERO,
        };
        assert_eq!(
            check_setup_claim(&key, &claim),
            Ok(()),
            "vertex {i}, past the prefix"
        );
    }

    let rho: [Fp2; SETUP_VARS] = core::array::from_fn(|_| fp2(&mut rng));
    let claim = SetupClaim {
        rho,
        s: direct(&prefix, &rho),
    };
    assert_eq!(check_setup_claim(&key, &claim), Ok(()), "a random point");
    let s = claim.s + Fp2::ONE;
    assert_eq!(
        check_setup_claim(&key, &SetupClaim { s, ..claim }),
        Err(FALSE),
        "s + 1"
    );
    for j in [0, 5, SETUP_VARS - 1] {
        let mut moved = claim;
        moved.rho[j] += Fp2::ONE;
        assert_eq!(check_setup_claim(&key, &moved), Err(FALSE), "ρ_{j} moved");
    }
    let mut other = prefix.clone();
    other[5] += Fp::ONE;
    assert_eq!(
        check_setup_claim(&keyed(&other), &claim),
        Err(FALSE),
        "another setup"
    );
    assert_eq!(check_setup_claim(&vk(), &claim), Err(FALSE), "no setup");
    let mut renamed = keyed(&prefix);
    renamed.identity.0[0] += Fp::ONE;
    assert_eq!(
        check_setup_claim(&renamed, &claim),
        Ok(()),
        "the setup and the claim alone"
    );
}

/// A batch of one shard, opened as the prover opens it at layer 0: the
/// statement, its global phase, the shard's proof and claims, the batch, and
/// the setup prefix it was opened over.
struct Opened {
    prefix: Vec<Fp>,
    public: PublicInputs,
    global: GlobalChallenges,
    proof: ShardProof,
    claims: ColumnClaims,
    batch: OpeningBatch,
}

/// The synthetic statement's public input window, position 2, given three `M`
/// columns of `2^12` random entries, committed under its root level over the
/// setup prefix its batch reads, which moves the global phase with them; the
/// batch `[2, 3)` opened by `pcs` in the batch transcript, its claims the
/// columns' values at a random point under a stand-in digest.
fn opened() -> Opened {
    let mut rng = test_support::Rng::new(0x0b11);
    let position = 2;
    let (start, end) = (position as u32, position as u32 + 1);
    let artifact = vk()
        .circuit(PIN)
        .expect("the public input circuit")
        .artifact
        .clone();
    assert_eq!(
        committed_groups(&artifact),
        [3, 0, 0],
        "three M columns, no W or S"
    );
    let shape = opening_shape(&artifact);
    let root = shape.root().expect("a root level");
    let schedule =
        Schedule::new(core::slice::from_ref(&shape), GROUPING).expect("a batch of one plans");
    let prefix = setup_prefix(setup_need(&schedule));

    // The window's columns, committed into the statement, which moves the
    // global phase with them.
    let n = shape.num_vars;
    let columns: Vec<MultilinearPoly> = (0..shape.columns[0])
        .map(|_| {
            let entries = (0..1usize << n)
                .map(|_| Fp::from_u64(rng.next_u64()))
                .collect();
            MultilinearPoly::new(PolyBacking::Fp(entries))
        })
        .collect();
    let refs: Vec<&MultilinearPoly> = columns.iter().collect();
    let opener = commit(&prefix, &root, &Source::Columns(&refs));
    let mut public = statement();
    public.memory_commitments[position] = opener.commitment.clone();
    let global = derive_global_phase(&vk(), &public, 0).expect("the statement is the key's");

    // The shard's claims under a stand-in digest, and its proof, of which
    // step 11 reads the family and the `W` commitment, empty for this family.
    let point: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
    let values: Vec<Fp2> = columns.iter().map(|c| c.evaluate(&point)).collect();
    let digest: Digest = core::array::from_fn(|i| Fp::from_u64(0x0b11 + i as u64));
    let claims = ColumnClaims {
        position,
        digest,
        point: point.clone(),
        values: values.clone(),
    };
    let proof = ShardProof {
        family: PIN,
        shard_index: 0,
        ts_window: TRIVIAL_TS_WINDOW,
        global_digest: global.digest,
        witness_commitment: Commitment(vec![]),
        outputs: vec![],
        gkr: GkrProof { layers: vec![] },
    };

    // O1, O2, then the opening, as the prover makes it (`docs/spec/proof.md`
    // §5.2).
    let mut t = batch_transcript(global.digest, start, end, &[digest], None);
    let opening = open(
        &mut t,
        &prefix,
        &[ShardOpener {
            commitments: vec![(&opener, Source::Columns(&refs))],
            point: &point,
            values: &values,
        }],
    );
    let batch = OpeningBatch {
        start,
        end,
        shape: None,
        opening,
    };
    Opened {
        prefix,
        public,
        global,
        proof,
        claims,
        batch,
    }
}

/// **Step 11 returns a batch's setup claim unchecked, and step 12 alone
/// refuses a false one** (`docs/spec/proof.md` §6, steps 11 and 12), on
/// [`opened`]'s batch.
///
/// The opening passes step 11 under the key of that prefix and, with the same
/// claim, under keys whose setup differs — one coefficient moved, the stream
/// read 64 coefficients further, none at all — for the opening reads no
/// setup. Step 12 holds the claim under the first key and refuses it under
/// every other: a false claim, refused there and nowhere before. The opening
/// with its merge's `s*` moved is refused at step 11 under either kind of
/// key, before there is a claim for step 12 to check.
#[test]
fn step_11_returns_a_batch_s_claim_unchecked_and_step_12_alone_refuses_a_false_one() {
    let Opened {
        prefix,
        public,
        global,
        proof,
        claims,
        batch,
    } = opened();
    let step_11 = |key: &VerifyingKey, batch: &OpeningBatch| {
        verify_opening_batch(
            key,
            &global,
            &public,
            core::slice::from_ref(&proof),
            core::slice::from_ref(&claims),
            batch,
        )
    };

    let honest = keyed(&prefix);
    let claim = step_11(&honest, &batch).unwrap_or_else(|e| panic!("step 11: {e}"));
    assert_eq!(
        claim.s, batch.opening.terminal.merge.s,
        "the claim is the merge's"
    );
    assert_eq!(
        check_setup_claim(&honest, &claim),
        Ok(()),
        "true over the setup it was proved over"
    );

    let mut moved = prefix.clone();
    moved[0] += Fp::ONE;
    let further = setup_prefix(prefix.len() + 64);
    assert_eq!(further[..prefix.len()], prefix[..], "one stream");
    let others = [
        (keyed(&moved), "one coefficient moved"),
        (keyed(&further), "the stream read further"),
        (vk(), "no setup"),
    ];
    for (key, which) in &others {
        assert_eq!(
            step_11(key, &batch),
            Ok(claim),
            "{which}: step 11 reads no setup"
        );
        assert_eq!(check_setup_claim(key, &claim), Err(FALSE), "{which}");
    }

    let close = VerifyError::Opening("the merge does not close");
    let mut late = batch.clone();
    late.opening.terminal.merge.s += Fp2::ONE;
    assert_eq!(step_11(&honest, &late), Err(close), "s* moved");
    assert_eq!(step_11(&others[0].0, &late), Err(close), "s* moved");
}

/// **The layer binds the opening too** (`docs/spec/proof.md` §2, §5.2, §6
/// step 11): G1 absorbs the layer, so the global digest O1 absorbs is the
/// layer's, and an opening is made in a batch transcript of its layer alone.
/// [`opened`]'s batch, made at layer 0, passes step 11 there; under the
/// global phase of layer 1, 2, 255 or 256 — the same key, statement, proof
/// and claims, another digest — step 11 refuses it, `Opening`.
#[test]
fn an_opening_made_at_one_layer_is_refused_at_step_11_at_any_other() {
    let o = opened();
    let key = keyed(&o.prefix);
    let step_11 = |global: &GlobalChallenges| {
        verify_opening_batch(
            &key,
            global,
            &o.public,
            core::slice::from_ref(&o.proof),
            core::slice::from_ref(&o.claims),
            &o.batch,
        )
    };
    let claim = step_11(&o.global).unwrap_or_else(|e| panic!("step 11 at layer 0: {e}"));
    assert_eq!(check_setup_claim(&key, &claim), Ok(()));
    for layer in [1, 2, 255, constants::MAX_LAYER] {
        let global = derive_global_phase(&key, &o.public, layer).expect("a layer of at most 256");
        assert_ne!(global.digest, o.global.digest, "layer {layer}");
        let got = step_11(&global);
        assert!(
            matches!(got, Err(VerifyError::Opening(_))),
            "layer {layer}: {got:?}"
        );
    }
}
