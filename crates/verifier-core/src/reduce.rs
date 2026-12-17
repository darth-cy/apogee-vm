//! `reduce_shard`: a shard proof reduced to its column claims, the claims
//! opened and the opening's setup claim held, or the proof refused.
//! `docs/spec/proof.md` §6, steps 0 to 12, in order.
//!
//! The steps are split by what each reads, in five public parts, so a block
//! pays for everything that depends on the statement alone once instead of
//! once per shard, and for one opening a batch instead of one a shard:
//! [`derive_global_phase`] is steps 0 to 3 and the replay,
//! [`verify_shard_local`] is steps 4 to 9 and 10c, ending in the shard's
//! [`ColumnClaims`], [`verify_opening_batch`] is step 11 over an opening
//! batch's claims, ending in the batch's setup claim, unchecked,
//! [`verify_global_memory`] is step 10b, the boundary and the cross-shard
//! root product over every shard's proof, and [`check_setup_claim`] is step
//! 12, a setup claim held to the key's setup. `reduce_shard` is the first
//! three and the fifth over the batch of its one shard: one shard's checks
//! and its opening, with no memory argument, which needs every shard's proof.

use alloc::vec::Vec;

use constants::memory::{READ_ROOT, TS_BITS, WRITE_ROOT};
use constants::{family, guest_memory, MAX_LAYER};
use constraints::PolyAddress;
use field::Fp2;
use gkr_verify::{
    boundary_factors, channel_holds, reconciles, verify, BoundaryFinals, ExternalChallenges,
    GkrError,
};
use pcs_verify::{Prefix, SetupClaim, SETUP_VARS};
use poly::{MultilinearPoly, PolyBacking};
use transcript::{Digest, Suite};

use crate::block::OpeningBatch;
use crate::statement::{
    batch_transcript, check_memory_windows, check_order, check_statement_rows, global_commit,
    public_io_words, shard_challenges, shard_position, shard_transcript, statement_shards,
};
use crate::types::{
    committed_groups, opening_shape, Opening, PublicInputs, ShardProof, VerifyError, VerifyingKey,
};
use crate::wrap::Record;

/// `x10`'s position in `BoundaryFinals::reg_values`, which starts at `x1`.
const EXIT_STATUS_REGISTER: usize = 10 - 1;

/// What the global commit phase leaves every shard of a statement: the five
/// memory challenges `γ_M, α_addr, α_ts, α_val, α_hi`, the global state
/// digest, and the suite its layer fixes, which every shard and batch
/// transcript seeded from them runs under (`docs/spec/transcript.md`,
/// Suites).
///
/// One per statement, whatever the shard counts. [`derive_global_phase`] is
/// the only way to obtain one, and it never returns one for a statement whose
/// exit status is not 0 or that the key does not describe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GlobalChallenges {
    pub memory: [Fp2; crate::statement::MEMORY_CHALLENGES],
    pub digest: Fp2,
    pub suite: Suite,
}

/// The statement's checks and the global transcript, `docs/spec/proof.md`
/// §6 steps 0 to 3 and §2: the statement's exit status is 0, the layer is at
/// most `MAX_LAYER`, the statement is one `vk` describes, its window rules
/// hold, its per-shard lists line up, and then G1 to G9 are replayed at
/// `layer`.
///
/// `layer` is the caller's, never the proof's (`docs/spec/proof.md` §2): 0
/// for an app's block, and for a recursion node's proof the layer its journal
/// names. A proof made at another layer is refused further on, every
/// challenge moved from G1. The layer fixes the suite every transcript of
/// the proof runs under, A64 to 255 and P2BN254 at 256, which the answer
/// carries: so a proof made under A64 at 256 is refused, at step 5.
///
/// **Run once per statement**, by `verify_block`; `verify_shard` runs it for
/// its one shard. Every verification path passes through it, so step 0 here
/// is the one place a nonzero exit status is refused, and step 1 the one
/// place a layer above `MAX_LAYER` is. The prover runs the transcript alone,
/// `global_commit`.
pub fn derive_global_phase(
    vk: &VerifyingKey,
    public: &PublicInputs,
    layer: u32,
) -> Result<GlobalChallenges, VerifyError> {
    // 0. The statement is of an execution that exits 0, the only kind with a
    //    proof. Checked first, so that a failed execution is refused as what
    //    it is, whatever else about the statement or the proof is wrong:
    //    never as a binding check further on, step 10b's among them.
    if public.exit_status != 0 {
        return Err(VerifyError::NonzeroExit {
            status: public.exit_status,
        });
    }

    let statement = VerifyError::Statement;
    let config = &vk.config;

    // 1. The layer is one a proof is made at, and the statement is one the
    //    key describes.
    if layer > MAX_LAYER {
        return Err(statement("the layer is above 256"));
    }
    if public.shard_counts.len() != config.families.len() {
        return Err(statement(
            "the statement has not one shard count per config family",
        ));
    }
    if vk.circuits.len() != config.families.len()
        || vk
            .circuits
            .iter()
            .zip(&config.families)
            .any(|(c, (f, _))| c.family != *f)
    {
        return Err(statement(
            "the key's circuits are not its config's families",
        ));
    }

    // 2. The window rules, and the two public payloads' ceiling. A public
    //    window carries `guest_memory::PUBLIC_PAYLOAD_BYTES` payload bytes, so
    //    a longer `input` or `output` describes bytes no window could have
    //    held. Checked here, before `public_io_words` is asked to lay either
    //    out (`docs/spec/public-values.md` §3).
    check_memory_windows(config, &public.shard_counts, &public.windows).map_err(statement)?;
    let payload = guest_memory::PUBLIC_PAYLOAD_BYTES as usize;
    if public.input.len() > payload {
        return Err(statement("the public input is longer than its window"));
    }
    if public.output.len() > payload {
        return Err(statement("the public output is longer than its window"));
    }

    // 3. The occurrence rule, the counts' total summed in `u64` before any
    //    list is built from them; one memory commitment per statement
    //    position, of its family's `M` shape. At most `2^32` rows, so that
    //    the memory argument's `N/|Fp2|` stays below `2^−89.5` for every
    //    statement accepted (`docs/spec/proof.md` §1.1, §1.2).
    check_order(config, &public.shard_counts, &public.order).map_err(statement)?;
    if public.order.len() != public.memory_commitments.len() {
        return Err(statement(
            "the statement has not one memory commitment per position",
        ));
    }
    check_statement_rows(config, &public.shard_counts).map_err(statement)?;
    // A family's shape and its root level, found once a family: the root is a
    // search over block lengths, and a statement has many shards of a family.
    let shapes: Vec<_> = vk
        .circuits
        .iter()
        .map(|c| {
            let shape = opening_shape(&c.artifact);
            let root = shape.root();
            (c.family, shape, root, c.artifact.memory.len())
        })
        .collect();
    let shards = statement_shards(config, public);
    for ((family, _), c) in shards.iter().zip(&public.memory_commitments) {
        let (_, shape, root, columns) = shapes
            .iter()
            .find(|(f, ..)| f == family)
            .expect("a statement shard's family is a config family");
        if !root
            .as_ref()
            .is_some_and(|root| shape.fits_root(root, c, *columns))
        {
            return Err(statement(
                "a memory commitment is not its family's memory columns' shape",
            ));
        }
    }

    let global = global_commit(vk, public, layer);
    Ok(GlobalChallenges {
        memory: global.memory,
        digest: global.digest,
        suite: Suite::at(layer),
    })
}

/// What a shard's verification leaves its opening batch, `docs/spec/proof.md`
/// §5 and §6: its statement position, its digest (S5), and its column claims —
/// layer 0's, one value per committed column in layout order `M`, `W`, `S`,
/// every one at one point.
///
/// Only [`verify_shard_local`] makes one, and only for a shard whose steps 4
/// to 10c pass: the claims are what step 11, `verify_opening_batch`, opens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnClaims {
    /// The shard's place in statement order (`docs/spec/proof.md` §1.2).
    pub position: usize,
    /// The shard digest: the shard transcript's `digest()` after the GKR pass,
    /// which the batch transcript absorbs at O2.
    pub digest: Digest,
    /// `u`, variable `j` at index `j`.
    pub point: Vec<Fp2>,
    /// The claims' values, `ShardProof.gkr.layers[0].final_evals`.
    pub values: Vec<Fp2>,
}

/// One shard against a statement whose global phase is already derived,
/// `docs/spec/proof.md` §6 steps 4 to 9 and 10c: its seeding, its shape,
/// its circuit, its channels and, for a public window, its string. It
/// returns the shard's [`ColumnClaims`], the shard digest (S5)
/// among them, which its opening batch opens.
///
/// **Not a whole verification on its own.** The memory argument — the
/// boundary and the read/write root product over every shard, each its own
/// proof's outputs — needs every shard's proof, so it is
/// [`verify_global_memory`], which a block owes **once**; and nothing here
/// opens a claim, which is `verify_opening_batch`'s, once per batch.
/// `reduce_shard` and `verifier::verify_shard` open their one shard's claims
/// and run no memory argument; `verifier::verify_block` runs it once for the
/// block (B5) and opens each batch (B6).
///
/// `global` is [`derive_global_phase`]`(vk, public, layer)`; passing one
/// derived from another statement is a caller error and makes the answer
/// meaningless. Nothing `proof` or `public` carries makes this panic.
pub fn verify_shard_local(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    proof: &ShardProof,
    public: &PublicInputs,
) -> Result<ColumnClaims, VerifyError> {
    let statement = VerifyError::Statement;
    let config = &vk.config;

    // 5. The global transcript's digest, replayed.
    if global.digest != proof.global_digest {
        return Err(statement("the proof was made for another statement"));
    }

    // 6. The proof is a statement shard's, at the position of its family's
    //    `index`-th entry in `order`, and has its circuit's shape.
    let malformed = VerifyError::Malformed;
    let family_index = config
        .families
        .iter()
        .position(|(f, _)| *f == proof.family)
        .ok_or(malformed(
            "the proof names a shard the statement does not have",
        ))?;
    let position = shard_position(&public.order, proof.family, proof.shard_index).ok_or(
        malformed("the proof names a shard the statement does not have"),
    )?;
    let circuit = &vk.circuits[family_index];
    let artifact = &circuit.artifact;
    if !opening_shape(artifact).fits(&proof.witness_commitment, artifact.witness.len()) {
        return Err(malformed(
            "the witness commitment is not the circuit's witness columns' shape",
        ));
    }
    if proof.outputs.len() != artifact.outputs.len() {
        return Err(malformed("the outputs are not the circuit's output map"));
    }

    // 7. The circuit, over the shard transcript.
    let (mut t, g, beta) = shard_transcript(
        global.suite,
        global.digest,
        proof.family,
        proof.shard_index,
        &proof.witness_commitment,
    );
    let challenges: ExternalChallenges = shard_challenges(
        circuit,
        proof.shard_index,
        &public.windows,
        &global.memory,
        g,
        beta,
    );
    let claims =
        verify(artifact, &proof.gkr, &proof.outputs, &challenges, &mut t).map_err(|e| match e {
            GkrError::LayerInconsistency { layer } => VerifyError::Constraint { layer },
            GkrError::ProofShape { .. } => malformed("a GKR transition is not its layer's shape"),
            GkrError::OutputShape => malformed("the outputs are not the circuit's output map"),
            GkrError::MissingChallenge { .. } => {
                malformed("the circuit names a challenge no shard draws")
            }
        })?;

    // 8. One point.
    let point = claims.first().map(|c| c.point.clone()).unwrap_or_default();
    if claims.iter().any(|c| c.point != point) {
        return Err(VerifyError::Constraint { layer: 0 });
    }

    // S5. The shard digest ends the shard transcript: nothing after step 8
    //     reads it, and the opening runs in its batch's transcript instead,
    //     which absorbs this digest (`docs/spec/proof.md` §5.2).
    let digest = t.digest();

    // 9. Every channel balances.
    for (j, spec) in circuit.channels.iter().enumerate() {
        let root = (proof.outputs[2 + 2 * j], proof.outputs[3 + 2 * j]);
        if !channel_holds(root) {
            return Err(VerifyError::Lookup {
                channel: spec.channel,
            });
        }
    }

    // 10a is retired: the statement lists no roots to compare this proof's
    //     with. Its roots are its first two outputs, which step 7 bound and
    //     step 10b, `verify_global_memory`, reads over every shard.
    let memory = VerifyError::MemoryArgument;

    // 10c. A public value shard's committed column **is** the statement's
    //      byte string, at this shard's own evaluation point. `claims` are the
    //      base claims in layout order M, W, S, and neither family has a `W`
    //      or an `S` column, so `claims[1]` is `M[1] teardown_value` and
    //      `claims[2]` is `M[2] init_value`.
    //
    //      What each check is worth rests on the memory argument, not on this
    //      comparison alone (`docs/spec/public-values.md` §5): the multiset
    //      already forces a window's init column to be each address's **first**
    //      value and its teardown column to be its **last**. So holding
    //      `PUBLIC_INPUT`'s init column to `public.input` says the guest's
    //      first read of every input word read the statement's input, and
    //      holding `PUBLIC_OUTPUT`'s teardown column to `public.output` says
    //      the statement's output is what the guest's stores left behind. The
    //      journal cannot be pre-loaded at timestamp 0 instead, because that
    //      family's init leaf is a literal 0 with no column to choose.
    //      The column is named by **address** and not by position: a base
    //      claim carries the `PolyAddress` it is a claim about, so an artifact
    //      that reordered its columns would fail here loudly instead of
    //      quietly comparing the wrong one.
    let public_value = match proof.family {
        // `M[2] init_value`: the window's contents at timestamp 0.
        family::PUBLIC_INPUT => Some((
            2,
            &public.input,
            "the public input window is not the statement's input",
        )),
        // `M[1] teardown_value`: its contents at the end of the execution.
        family::PUBLIC_OUTPUT => Some((
            1,
            &public.output,
            "the public output window is not the statement's output",
        )),
        _ => None,
    };
    if let Some((slot, bytes, wrong)) = public_value {
        // The payload ceiling again, because this function is public and
        // `no_std`: `derive_global_phase` refuses a longer one as `Statement`,
        // but a caller that hands this a statement it did not derive the
        // global phase from must not reach `public_io_words`' panic. Nothing
        // a proof or public inputs carry makes this crate panic.
        if bytes.len() > guest_memory::PUBLIC_PAYLOAD_BYTES as usize {
            return Err(statement("a public value is longer than its window"));
        }
        let got = claims
            .get(slot)
            .filter(|c| c.address == PolyAddress::Memory(slot as u32))
            .ok_or(malformed("a public value shard has no value column"))?;
        let want = MultilinearPoly::new(PolyBacking::U32(public_io_words(bytes))).evaluate(&point);
        if got.value != want {
            return Err(memory(wrong));
        }
    }

    Ok(ColumnClaims {
        position,
        digest,
        point,
        values: claims.iter().map(|c| c.value).collect(),
    })
}

/// Internal, not an acceptance: `pub` for `verifier`'s `verify_block`.
///
/// Step 11 over one opening batch, `docs/spec/proof.md` §5.2 and §6: every
/// column claim of the batch's shards, opened by `batch.opening` in the batch
/// transcript — O1 the global digest and the range, O2 each shard's digest,
/// O3 the opening — and the batch's setup claim `(ρ*, s*)` it leaves, returned
/// **unchecked**; at layer 256 Akita-G reads the setup and leaves none
/// (`docs/spec/pcs.md` §9). A batch is opened as its shards stand, any sequence of
/// kinds: its groups and schedule are a function of its shards' kinds in
/// order (`docs/spec/proof.md` §5.1), each its family's circuit's in the key.
///
/// `shards` and `claims` are the batch's, in statement order: `claims[i]` is
/// [`verify_shard_local`]'s answer for `shards[i]`, at position
/// `batch.start + i`. The opening reads per shard its commitments in layout
/// order — `M` the statement's for its position, `W` its proof's, `S` the
/// key's for its family — each with its column count and a group of no column
/// left out, its point and its values (`docs/spec/pcs.md` §7). It reads no
/// setup coefficient: every one the opening's rows weigh is the prover's,
/// reduced to the setup claim this returns (`docs/spec/pcs.md` §4.1, §7.3).
///
/// **Not a whole verification on its own**: it opens claims, and only
/// [`verify_shard_local`] makes them claims of a circuit that holds; and it
/// opens them only given the setup claim, which [`check_setup_claim`] holds to
/// the key's setup, step 12. A caller that accepts the batch without step 12
/// accepts rows whose setup part the prover chose. `global` is
/// [`derive_global_phase`]`(vk, public, layer)`. A batch of no shard or of
/// more than `K`, or a list of proofs or claims not its shards', is refused
/// as `Statement`; nothing a caller hands this makes it panic.
#[doc(hidden)]
pub fn verify_opening_batch(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &PublicInputs,
    shards: &[ShardProof],
    claims: &[ColumnClaims],
    batch: &OpeningBatch,
) -> Result<Option<SetupClaim>, VerifyError> {
    open_batch(
        vk,
        global,
        public,
        shards,
        claims,
        [batch.start, batch.end],
        &batch.opening,
    )
}

/// [`verify_opening_batch`] over a range and an opening it borrows, so that
/// [`reduce_shard`] opens its one shard without a batch of its own.
fn open_batch(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &PublicInputs,
    shards: &[ShardProof],
    claims: &[ColumnClaims],
    [start, end]: [u32; 2],
    opening: &Opening,
) -> Result<Option<SetupClaim>, VerifyError> {
    let statement = VerifyError::Statement;
    // The batch holds 1 to `K` shards, and the proofs and claims are its
    // shards', in its order: refused rather than indexed by.
    let len = end
        .checked_sub(start)
        .filter(|n| (1..=constants::K).contains(n))
        .ok_or(statement("an opening batch is empty or longer than K"))? as usize;
    if shards.len() != len || claims.len() != len {
        return Err(statement(
            "an opening batch has not one proof and one claim set per shard",
        ));
    }
    if claims
        .iter()
        .zip(start as usize..)
        .any(|(c, position)| c.position != position)
    {
        return Err(statement(
            "an opening batch's claims are not its shards', in statement order",
        ));
    }

    // Per shard, its nonempty groups in layout order `M`, `W`, `S`, each with
    // its column count, its point and its values.
    let config = &vk.config;
    let mut opened = Vec::with_capacity(len);
    for (proof, c) in shards.iter().zip(claims) {
        let family_index = config
            .families
            .iter()
            .position(|(f, _)| *f == proof.family)
            .ok_or(statement("an opening batch's proof is of no config family"))?;
        let (circuit, setup) = vk
            .circuits
            .get(family_index)
            .zip(vk.setup_commitments.get(family_index))
            .ok_or(statement("the key has not one circuit per config family"))?;
        let memory = public.memory_commitments.get(c.position).ok_or(statement(
            "the statement has not one memory commitment per position",
        ))?;
        let commitments = [memory, &proof.witness_commitment, setup];
        opened.push(pcs_verify::Shard {
            commitments: commitments
                .into_iter()
                .zip(committed_groups(&circuit.artifact))
                .filter(|(_, columns)| *columns > 0)
                .collect(),
            point: &c.point,
            values: &c.values,
        });
    }

    // O1 and O2, then O3 in the batch transcript: the merge of every scan's
    // setup claim, its last message, is what the opening leaves. The suite
    // picks the opening: Akita-R under A64; under P2BN254 Akita-G, which
    // reads the key's setup and leaves no claim (`docs/spec/pcs.md` §9). W's
    // key opens its prefix group besides, at the setup claim W's record
    // holds (`docs/spec/proof.md` §10.5), which the statement, and so `t`,
    // has absorbed.
    let digests: Vec<Digest> = claims.iter().map(|c| c.digest).collect();
    let mut t = batch_transcript(global.suite, global.digest, start, end, &digests);
    let setup = vk.pcs.prefix();
    match global.suite {
        Suite::A64 => pcs_verify::verify(&mut t, &opened, opening).map(Some),
        Suite::P2BN254 => {
            let record = match vk.prefix {
                Some(_) => Some(
                    Record::read(&public.input, &public.output)
                        .ok_or(statement("W's statement is not a record"))?,
                ),
                None => None,
            };
            let prefix = vk.prefix.as_ref().zip(record.as_ref());
            let prefix = prefix.map(|(commitment, r)| Prefix {
                commitment,
                claim: &r.claim,
            });
            pcs_verify::verify_g::<SETUP_VARS>(&mut t, setup, &opened, prefix, opening)
                .map(|()| None)
        }
    }
    .map_err(VerifyError::Opening)
}

/// Step 12, `docs/spec/proof.md` §6: `claim` holds over the key's setup,
/// `S̃(ρ*) = s*` over `vk.pcs`, its first `SETUP_LEN` coefficients
/// (`docs/spec/pcs.md` §7.3), or it is refused as `Opening` — "the setup
/// claim does not hold", or, under a key whose setup is not that long, "the
/// setup prefix has the wrong length".
///
/// `claim` is one `verify_opening_batch` returned, the merge of every setup
/// claim its batch's opening left. Until it holds, that opening proves
/// nothing: each fold's setup part, and so the rows it carries, is the
/// prover's to choose (`docs/spec/pcs.md` §4.1). It reads the key's fixed
/// prefix and the claim alone and draws no challenge, so it runs after every
/// other step and wherever the claim is: `reduce_shard` runs it last,
/// `verifier::verify_block` once every batch has opened (B7), and a final
/// verifier on the claim a recursion node's journal carries
/// (`docs/spec/proof.md` §10.4, F5). `2^22` multiply-adds; nothing a claim
/// carries makes it panic.
pub fn check_setup_claim(vk: &VerifyingKey, claim: &SetupClaim) -> Result<(), VerifyError> {
    pcs_verify::check_claim(vk.pcs.prefix(), claim).map_err(VerifyError::Opening)
}

/// The memory argument, `docs/spec/proof.md` §6 step 10b and
/// `docs/spec/memory.md` §4.2: the boundary is in range and names the exit
/// status, which step 0 has held to 0, and the read/write root product
/// reconciles over every shard of the statement — each its own proof's first
/// two outputs, which that proof's step 7 binds — against the boundary's two
/// factors.
///
/// **Run once per statement**, by `verifier::verify_block` (B5), over every
/// shard's proof: no shard's proof holds another's roots, so neither
/// `verify_shard` nor `reduce_shard` runs it. Shard-set exactness,
/// `BlockProof::shape`, makes the proofs exactly the statement's shards, so
/// every root in the product is a verified shard's and none is missing.
///
/// `global` is [`derive_global_phase`]`(vk, public, layer)`. A proof without
/// its two root outputs is refused as `Malformed` before any is read, as B3
/// refuses it; nothing `public` or `shards` carries makes this panic.
pub fn verify_global_memory(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &PublicInputs,
    shards: &[ShardProof],
) -> Result<(), VerifyError> {
    if shards
        .iter()
        .any(|p| p.outputs.get(READ_ROOT).is_none() || p.outputs.get(WRITE_ROOT).is_none())
    {
        return Err(VerifyError::Malformed(
            "a shard proof has not its two root outputs",
        ));
    }
    let roots: Vec<[Fp2; 2]> = shards
        .iter()
        .map(|p| [p.outputs[READ_ROOT], p.outputs[WRITE_ROOT]])
        .collect();
    verify_global_memory_roots(vk, global, public, &roots)
}

/// [`verify_global_memory`] over every shard's two roots, `[read, write]`,
/// held by a caller with no proof of them: the circuit check's, whose roots
/// are folded from the rows (`docs/spec/streaming.md` §7). Step 10b's three
/// checks, in order.
pub fn verify_global_memory_roots(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &PublicInputs,
    roots: &[[Fp2; 2]],
) -> Result<(), VerifyError> {
    let reads: Vec<Fp2> = roots.iter().map(|r| r[0]).collect();
    let writes: Vec<Fp2> = roots.iter().map(|r| r[1]).collect();
    memory_half(
        vk,
        global,
        (&public.boundary, public.exit_status),
        [&reads, &writes],
        VerifyError::MemoryArgument("the statement's roots do not reconcile"),
    )
}

/// Step 10b over the products it multiplies, `reads` and `writes`: every
/// boundary timestamp below `2^38`, `x10`'s final low word the exit status,
/// then `reconciles` against the boundary's factors, refused as
/// `unreconciled`. [`verify_global_memory`] passes every shard's proof's
/// roots, and closing's C5 a block's merged segment's products, which are
/// products of the same roots (`docs/spec/proof.md` §10.3), over the
/// statement's boundary and exit status or a block's closing inputs'.
pub(crate) fn memory_half(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    (b, exit_status): (&BoundaryFinals, u32),
    [reads, writes]: [&[Fp2]; 2],
    unreconciled: VerifyError,
) -> Result<(), VerifyError> {
    let memory = VerifyError::MemoryArgument;
    if b.reg_ts
        .iter()
        .chain([&b.pc_ts])
        .any(|t| *t >= 1 << TS_BITS)
    {
        return Err(memory("a boundary timestamp is not below 2^38"));
    }
    if b.reg_values[EXIT_STATUS_REGISTER] as u32 != exit_status {
        return Err(memory("x10's final low word is not the exit status"));
    }
    let drawn = crate::statement::memory_slots(&global.memory);
    let factors = boundary_factors(&drawn, vk.entry_pc, b);
    if !reconciles(reads, writes, factors) {
        return Err(unreconciled);
    }
    Ok(())
}

/// Internal, not an acceptance: `pub` for `verifier`'s `verify_shard`.
///
/// Verify `proof` and `opening`, the opening of the batch of this shard alone,
/// `[p, p + 1)` for its position `p`, at `layer`, or refuse them with the
/// class of the first check that fails, `docs/spec/proof.md` §6. Accepted,
/// the answer is the batch's setup claim, which step 12 has held.
///
/// Every step but 10b: one shard's checks and its opening. The memory
/// argument reads every shard's roots, each its own proof's outputs, so it
/// answers for a statement, not a shard: `verifier::verify_block` runs it
/// (B5), and a shard this accepts is one shard of a statement whose memory
/// argument is still to hold.
///
/// The one no_std entry point for a single shard; `verifier::verify_shard` is
/// this and nothing more. A block runs the five parts instead, with
/// [`verify_shard_local`] per shard, [`verify_opening_batch`] per batch,
/// [`verify_global_memory`] once and [`check_setup_claim`] per batch once
/// every batch has opened. `layer` is the caller's, as
/// [`derive_global_phase`] takes it. `vk` has passed its load
/// (`VerifyingKey::check`), which attaches its setup; nothing `proof`,
/// `opening`, `public` or `layer` carries makes this panic.
#[doc(hidden)]
pub fn reduce_shard(
    vk: &VerifyingKey,
    proof: &ShardProof,
    opening: &Opening,
    public: &PublicInputs,
    layer: u32,
) -> Result<Option<SetupClaim>, VerifyError> {
    let global = derive_global_phase(vk, public, layer)?;
    let claims = verify_shard_local(vk, &global, proof, public)?;
    // 11. The batch `[p, p + 1)`, its setup claim unchecked.
    let start = u32::try_from(claims.position)
        .ok()
        .filter(|p| *p < u32::MAX)
        .ok_or(VerifyError::Statement(
            "the shard's position is past every opening batch",
        ))?;
    let claim = open_batch(
        vk,
        &global,
        public,
        core::slice::from_ref(proof),
        core::slice::from_ref(&claims),
        [start, start + 1],
        opening,
    )?;
    // 12. The setup claim, last.
    if let Some(claim) = &claim {
        check_setup_claim(vk, claim)?;
    }
    Ok(claim)
}
