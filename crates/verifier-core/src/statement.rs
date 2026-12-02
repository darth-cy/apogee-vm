//! The statement: the static `VmConfig`, its descriptor and window rules, the
//! identity digest, the order of a statement's shards, the global transcript
//! that turns a statement into the memory challenges and the digest every
//! shard and every opening batch is seeded with, and the shard and batch
//! transcripts it seeds.
//!
//! `crates/program` re-exports or wraps `VmConfig`, `ProgramIdentity`,
//! `absorb_statement_descriptor`, `check_memory_windows` and the identity
//! digest: they live here so the verifier core, which is `#![no_std]`,
//! implements statement binding once, for the prover and the verifier alike.
//! `docs/spec/proof.md` §1–§5.

use alloc::vec::Vec;

use constants::memory::TS_BITS;
use constants::{
    challenge_slot, family, guest_memory, transcript_tags as tags, MAX_LAYER, PROTOCOL_VERSION,
};
use field::{Fp, Fp2};
use gkr_verify::{window_challenges, BoundaryFinals, ExternalChallenges};
use pcs_verify::Commitment;
use transcript::{io_digest, Digest, Tag, Transcript};

use crate::{PublicInputs, VerifyingKey};

// ---------------------------------------------------------------------------
// The static shape
// ---------------------------------------------------------------------------

/// The static VM shape a program derives: which families it needs, how tall
/// each family's trace is, and the bytecode ceiling it was checked against.
///
/// Per-proof shard counts are deliberately **not** here — they vary with the
/// execution, and a program's shape does not. They join it in the statement
/// descriptor; see [`absorb_statement_descriptor`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmConfig {
    /// `(family, height)`, strictly ascending by family, heights on the menu.
    pub families: Vec<(u32, u32)>,
    pub bytecode_size_words: u32,
}

impl VmConfig {
    /// The height of `family`, or `None` if it is detached.
    pub fn height(&self, family: u32) -> Option<u32> {
        self.families
            .iter()
            .find(|(f, _)| *f == family)
            .map(|(_, h)| *h)
    }

    /// `family`'s circuit at `trace_vars`, from the registry: the one source of
    /// a key's circuits, for the key's load rule and the prover's registration
    /// alike.
    pub fn circuit(&self, family: u32, trace_vars: u32) -> Option<constraints::FamilyCircuit> {
        constraints::family_circuit(family, trace_vars)
    }

    /// The wire form: `u32` LE family count `k`, then `k` pairs of
    /// `u32` LE `(family, height)`, then `u32` LE `bytecode_size_words`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + 8 * self.families.len());
        out.extend_from_slice(&(self.families.len() as u32).to_le_bytes());
        for (f, h) in &self.families {
            out.extend_from_slice(&f.to_le_bytes());
            out.extend_from_slice(&h.to_le_bytes());
        }
        out.extend_from_slice(&self.bytecode_size_words.to_le_bytes());
        out
    }

    /// Decode, refusing anything [`VmConfig::to_bytes`] could not have written
    /// from a derived config: a wrong length, an unknown, retired or
    /// out-of-order family, a height off the menu, or a config
    /// [`window_height`] refuses — one without `INIT_TEARDOWN`,
    /// `ZERO_WINDOWS`, `ADVICE_WINDOWS` or the two public families, which
    /// derivation puts in every config, or with them at the wrong heights.
    /// `None` rather than a panic.
    pub fn from_bytes(bytes: &[u8]) -> Option<VmConfig> {
        let word = |i: usize| -> Option<u32> {
            Some(u32::from_le_bytes(
                bytes.get(4 * i..4 * i + 4)?.try_into().ok()?,
            ))
        };
        let k = word(0)? as usize;
        if k > family::COUNT as usize || bytes.len() != 4 * (2 * k + 2) {
            return None;
        }
        let mut families = Vec::with_capacity(k);
        for j in 0..k {
            let (f, h) = (word(1 + 2 * j)?, word(2 + 2 * j)?);
            if f >= family::COUNT
                || family::RETIRED.contains(&f)
                || !family::HEIGHT_MENU.contains(&h)
            {
                return None;
            }
            if families.last().is_some_and(|(prev, _)| *prev >= f) {
                return None;
            }
            families.push((f, h));
        }
        let config = VmConfig {
            families,
            bytecode_size_words: word(1 + 2 * k)?,
        };
        window_height(&config).ok()?;
        Some(config)
    }
}

/// The one height of the three window families, or the rule a config breaks.
///
/// `INIT_TEARDOWN`, `ZERO_WINDOWS` and `ADVICE_WINDOWS` are all present, at
/// one height `h`. `docs/spec/memory.md` §3.2: a `ZERO_WINDOWS` height below
/// `INIT_TEARDOWN`'s would give image words a second init row, and an
/// `ADVICE_WINDOWS` height of its own would put the advice region's windows on
/// a different grid from the one [`advice_first_window`] computes.
///
/// It also checks the two **public value** families, because their height is
/// what places their windows and every other rule about them reads it
/// (`docs/spec/public-values.md` §2): both present, both at exactly
/// `family::PUBLIC_WINDOW_HEIGHT`, and `h` large enough that both public
/// windows lie inside RAM window 0 — whose rows below `RAM_ORIGIN` are masked
/// by `V[ram_live]` at every height — so that no `ZERO_WINDOWS` id can claim
/// one and give a public word a second init row.
pub fn window_height(config: &VmConfig) -> Result<u32, &'static str> {
    let height = match (
        config.height(family::INIT_TEARDOWN),
        config.height(family::ZERO_WINDOWS),
        config.height(family::ADVICE_WINDOWS),
    ) {
        (Some(init), Some(zero), Some(advice)) if init == zero && init == advice => init,
        (Some(_), Some(_), Some(_)) => {
            return Err("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS have one height")
        }
        _ => return Err("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS are in every VmConfig"),
    };
    match (
        config.height(family::PUBLIC_INPUT),
        config.height(family::PUBLIC_OUTPUT),
    ) {
        (Some(a), Some(b))
            if a == family::PUBLIC_WINDOW_HEIGHT && b == family::PUBLIC_WINDOW_HEIGHT => {}
        (Some(_), Some(_)) => {
            return Err("the public value families are at family::PUBLIC_WINDOW_HEIGHT")
        }
        _ => return Err("PUBLIC_INPUT and PUBLIC_OUTPUT are in every VmConfig"),
    }
    let public_end =
        guest_memory::PUBLIC_OUTPUT_ORIGIN as u64 + guest_memory::PUBLIC_WINDOW_BYTES as u64;
    if 4 * (height as u64) < public_end {
        return Err("the window height puts a public window outside RAM window 0");
    }
    Ok(height)
}

/// The first advice window id at window height `h`: the window holding
/// `guest_memory::ADVICE_ORIGIN`.
///
/// The advice region is the `k` **consecutive** windows from here up, `k` being
/// `ADVICE_WINDOWS`' shard count, so a statement needs no advice window list —
/// the count is already in `shard_counts` (`docs/spec/public-values.md` §6).
pub fn advice_first_window(height: u32) -> u32 {
    (guest_memory::ADVICE_ORIGIN as u64 / (4 * height as u64)) as u32
}

/// The `family::PUBLIC_WINDOW_HEIGHT` words a public window holds for `bytes`:
/// word 0 the payload's **byte length**, then the payload little-endian,
/// zero-padded to the end of the window.
///
/// The one spelling of the conversion; the executor seeding the input window,
/// `trace`'s column builder and the verifier checking what it was handed all
/// call it, so there is one layout and not three. `bytes` longer than
/// `guest_memory::PUBLIC_PAYLOAD_BYTES` is a caller error and panics — a
/// statement carrying one is refused as `Statement` before anything is built
/// from it.
pub fn public_io_words(bytes: &[u8]) -> Vec<u32> {
    assert!(
        bytes.len() <= guest_memory::PUBLIC_PAYLOAD_BYTES as usize,
        "a public window carries at most {} payload bytes, not {}",
        guest_memory::PUBLIC_PAYLOAD_BYTES,
        bytes.len()
    );
    let mut words = alloc::vec![0u32; family::PUBLIC_WINDOW_HEIGHT as usize];
    words[0] = bytes.len() as u32;
    for (i, chunk) in bytes.chunks(4).enumerate() {
        let mut word = [0u8; 4];
        word[..chunk.len()].copy_from_slice(chunk);
        words[1 + i] = u32::from_le_bytes(word);
    }
    words
}

/// The static `VmConfig` as one typed message: the family ids ascending, then
/// their heights in the same order, then `bytecode_size_words`. Its length,
/// `2k + 1`, is what fixes `k`.
fn absorb_vm_config(tr: &mut Transcript, config: &VmConfig) {
    let mut message: Vec<Fp> = config
        .families
        .iter()
        .map(|(f, _)| Fp::from_u64(*f as u64))
        .collect();
    message.extend(config.families.iter().map(|(_, h)| Fp::from_u64(*h as u64)));
    message.push(Fp::from_u64(config.bytecode_size_words as u64));
    tr.append_scalars(tags::VM_CONFIG, &message);
}

/// The statement descriptor: the static `VmConfig`, the per-proof shard count
/// of each of its families, and the RAM window list, as three adjacent typed
/// messages.
///
/// The first is exactly the `VmConfig` message program identity absorbs; the
/// second is one count per family, in the same ascending order, under
/// `SHARD_COUNTS`. A family present in the config and run zero times has count
/// 0 — it still has a slot, so the counts line up with the families by
/// position and by nothing else. The third is `ZERO_WINDOWS`' window ids
/// `[w_1 … w_k]` under `MEMORY_WINDOWS`, empty when `k = 0`: its length varies
/// per execution exactly as the counts do. Absorbing checks nothing;
/// [`check_memory_windows`] is the rule over the same three.
/// `docs/spec/memory.md` §6.1.
pub fn absorb_statement_descriptor(
    tr: &mut Transcript,
    config: &VmConfig,
    shard_counts: &[u32],
    windows: &[u32],
) {
    assert_eq!(
        shard_counts.len(),
        config.families.len(),
        "the statement descriptor carries one shard count per family in the VmConfig"
    );
    absorb_vm_config(tr, config);
    let counts: Vec<Fp> = shard_counts
        .iter()
        .map(|c| Fp::from_u64(*c as u64))
        .collect();
    tr.append_scalars(tags::SHARD_COUNTS, &counts);
    let ids: Vec<Fp> = windows.iter().map(|w| Fp::from_u64(*w as u64)).collect();
    tr.append_scalars(tags::MEMORY_WINDOWS, &ids);
}

/// The verifier's window rules over the statement, checked before the memory
/// challenges (`docs/spec/memory.md` §3.5): [`window_height`]'s, which give
/// the one height `h`; exactly one `INIT_TEARDOWN` shard; one window id per
/// `ZERO_WINDOWS` shard; the ids strictly increasing; every id in
/// `[1, 2^29 / h - 1]`; exactly one shard of each public family; and the
/// advice windows below the top of the address space. `ZERO_WINDOWS` shard `i`
/// is window `windows[i]`, so
/// together they give every RAM word exactly one init row. The error names
/// the rule broken.
///
/// `config` is one derivation produced or [`VmConfig::from_bytes`] decoded —
/// families strictly ascending, heights on the menu — and nothing here checks
/// that again. `shard_counts` holds one count per family of `config`, as the
/// statement descriptor does; anything else is a caller error and panics.
pub fn check_memory_windows(
    config: &VmConfig,
    shard_counts: &[u32],
    windows: &[u32],
) -> Result<(), &'static str> {
    assert_eq!(
        shard_counts.len(),
        config.families.len(),
        "check_memory_windows: one shard count per family in the VmConfig"
    );
    let height = window_height(config)?;
    let count = |id: u32| {
        let i = config.families.iter().position(|(f, _)| *f == id);
        shard_counts[i.expect("window_height found both init families")]
    };
    if count(family::INIT_TEARDOWN) != 1 {
        return Err("INIT_TEARDOWN proves exactly one shard");
    }
    if windows.len() as u64 != count(family::ZERO_WINDOWS) as u64 {
        return Err("the window list has one id per ZERO_WINDOWS shard");
    }
    if windows.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err("the window ids are strictly increasing");
    }
    let n = (1u64 << 29) / height as u64;
    if windows.iter().any(|w| *w == 0 || *w as u64 >= n) {
        return Err("every window id is in [1, 2^29 / h - 1]");
    }
    // The two public windows are one shard each, always: a count a prover
    // could drop is a way to publish nothing while having published something
    // (`docs/spec/public-values.md` §4).
    if count(family::PUBLIC_INPUT) != 1 {
        return Err("PUBLIC_INPUT proves exactly one shard");
    }
    if count(family::PUBLIC_OUTPUT) != 1 {
        return Err("PUBLIC_OUTPUT proves exactly one shard");
    }
    // The advice windows are the `k` consecutive windows from ADVICE_ORIGIN
    // up, which must stay below the top of the address space. They need no
    // list and no disjointness rule: they start where the `ZERO_WINDOWS` ids
    // stop, `2^29 / h` being both bounds.
    let advice = count(family::ADVICE_WINDOWS) as u64;
    if advice_first_window(height) as u64 + advice > (1u64 << 30) / height as u64 {
        return Err("the advice windows do not fit below the top of the address space");
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// The digests
// ---------------------------------------------------------------------------

/// A program's identity: the digest of the recipe in [`identity_digest`]. Its
/// wire form is its 8 lanes' canonical encodings in order, 64 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProgramIdentity(pub Digest);

impl ProgramIdentity {
    pub fn to_bytes(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        for (chunk, lane) in out.chunks_exact_mut(8).zip(&self.0) {
            chunk.copy_from_slice(&lane.to_bytes());
        }
        out
    }

    /// `None` for a non-canonical lane; never reduces.
    pub fn from_bytes(bytes: &[u8; 64]) -> Option<ProgramIdentity> {
        let mut lanes = [Fp::ZERO; 8];
        for (lane, chunk) in lanes.iter_mut().zip(bytes.chunks_exact(8)) {
            *lane = Fp::from_bytes(chunk.try_into().expect("8 bytes"))?;
        }
        Some(ProgramIdentity(lanes))
    }
}

/// The identity digest: what a verifying-key loader recomputes. A fresh typed
/// transcript absorbs, in this order (`docs/spec/program.md` §8):
///
/// 1. `PROGRAM_IDENTITY`: `[code_version]`;
/// 2. `VM_CONFIG`: the family ids, their heights, `bytecode_size_words`;
/// 3. `PROGRAM_ENTRY`: `entry_pc`, one scalar;
/// 4. `SETUP_COMMITMENT`, once per family of `config` in its order: the
///    commitment to its setup columns — the decoded table, `INIT_TEARDOWN`'s
///    image column, the packed generic table — empty for a family with none;
/// 5. `CIRCUIT_DIGEST`, once per family of `config` in its order: its
///    circuit digest's 8 lanes ([`crate::circuit_digest`]), a fresh sponge
///    over the circuit as a key carries it ([`crate::circuit_bytes`]);
/// 6. `digest()`, which is the identity.
///
/// So the identity binds every instruction and every image word, which are
/// setup columns, and every circuit that proves them, through its digest, so
/// a key whose circuits are another registry's names another program. The
/// two levels are for recursion: a node recomputes a child's identity from
/// the circuits' digests, never their bytes.
pub fn identity_digest(
    code_version: u32,
    config: &VmConfig,
    entry_pc: u32,
    setup_commitments: &[Commitment],
    circuits: &[constraints::FamilyCircuit],
) -> ProgramIdentity {
    let mut tr = Transcript::new();
    tr.append_scalars(tags::PROGRAM_IDENTITY, &[Fp::from_u64(code_version as u64)]);
    absorb_vm_config(&mut tr, config);
    tr.append_scalar(tags::PROGRAM_ENTRY, Fp::from_u64(entry_pc as u64));
    for c in setup_commitments {
        absorb_commitment(&mut tr, tags::SETUP_COMMITMENT, c);
    }
    for c in circuits {
        tr.append_scalars(tags::CIRCUIT_DIGEST, &crate::circuit_digest(c));
    }
    ProgramIdentity(tr.digest())
}

/// A commitment as one typed message: its payloads, concatenated in slice
/// order. Their count and lengths are the schedule's, which the opening holds
/// them to.
pub fn absorb_commitment(t: &mut Transcript, tag: Tag, c: &Commitment) {
    t.append_scalars(tag, &c.0.concat());
}

// ---------------------------------------------------------------------------
// The statement's shards and its transcript
// ---------------------------------------------------------------------------

/// The time window a window family's shard claims: the whole clock,
/// `[0, 2^38)`. `docs/spec/proof.md` §8.
pub const TRIVIAL_TS_WINDOW: [u64; 2] = [0, 1 << TS_BITS];

/// The most rows a statement may have, `docs/spec/proof.md` §1.1: `2^32`.
///
/// **The memory argument is why.** Its error is `N/|Fp2|` for `N` tuples, at
/// most 85 a row and 66 more (`docs/spec/memory.md` §4.2, §9), so the rows
/// bound it: below `2^−89.5` here, where the format alone, `u32` counts
/// over 27 families at `2^22`, admitted `2^65` tuples and `2^−63`. The cap
/// is 338 times the reference block's rows and 4 times a batch of 256 shards
/// at `2^22`. It bounds a statement's summed LogUp `g` terms too, below
/// `2^−88` (`docs/spec/proof.md` §11.1).
pub const MAX_STATEMENT_ROWS: u64 = 1 << 32;

/// A statement's **rows**, `docs/spec/proof.md` §1.1: `Σ count·h` over
/// `config`'s families, every shard at its family's height `h`, padding rows
/// included — the rows `docs/spec/memory.md` §4.2 counts tuples over.
///
/// `shard_counts` holds one count per family of `config`; anything else is a
/// caller error and panics. The sum saturates, so a config built in memory
/// with heights no derivation gives still compares above the cap.
pub fn statement_rows(config: &VmConfig, shard_counts: &[u32]) -> u64 {
    assert_eq!(
        shard_counts.len(),
        config.families.len(),
        "statement_rows: one shard count per family in the VmConfig"
    );
    config
        .families
        .iter()
        .zip(shard_counts)
        .fold(0u64, |rows, ((_, h), c)| {
            rows.saturating_add(u64::from(*c) * u64::from(*h))
        })
}

/// The statement's rows, or its refusal: more than [`MAX_STATEMENT_ROWS`]
/// (`docs/spec/proof.md` §1.1). The one check of the cap, which
/// `derive_global_phase` runs at step 3, `BlockProof::shape` at decode and
/// the prover as soon as a statement's counts exist; a recursion node's
/// `HEADER` holds the same bound in its own ops. `shard_counts` as
/// [`statement_rows`] takes it.
pub fn check_statement_rows(config: &VmConfig, shard_counts: &[u32]) -> Result<u64, &'static str> {
    let rows = statement_rows(config, shard_counts);
    if rows > MAX_STATEMENT_ROWS {
        return Err("the statement has more than 2^32 rows");
    }
    Ok(rows)
}

/// A statement's shards in statement order, `docs/spec/proof.md` §1.2:
/// `INIT_TEARDOWN`'s, then `ZERO_WINDOWS`', then every other family's,
/// ascending, each family's shards ascending. `(family, shard index)`.
///
/// `shard_counts` holds one count per family of `config`; anything else is a
/// caller error and panics. The caller bounds the total first: a statement's
/// counts are data.
pub fn statement_shards(config: &VmConfig, shard_counts: &[u32]) -> Vec<(u32, u32)> {
    assert_eq!(
        shard_counts.len(),
        config.families.len(),
        "statement_shards: one shard count per family in the VmConfig"
    );
    let mut out = Vec::new();
    for (family, count) in groups(config, shard_counts) {
        out.extend((0..count).map(|i| (family, i)));
    }
    out
}

/// `(family, count)` per family of `config`, in statement order:
/// `INIT_TEARDOWN`, `ZERO_WINDOWS`, then every other family ascending.
pub(crate) fn groups(config: &VmConfig, shard_counts: &[u32]) -> Vec<(u32, u32)> {
    let pairs = config
        .families
        .iter()
        .zip(shard_counts)
        .map(|((f, _), c)| (*f, *c));
    let init = pairs.clone().filter(|(f, _)| *f == family::INIT_TEARDOWN);
    let zero = pairs.clone().filter(|(f, _)| *f == family::ZERO_WINDOWS);
    let rest = pairs.filter(|(f, _)| *f != family::INIT_TEARDOWN && *f != family::ZERO_WINDOWS);
    init.chain(zero).chain(rest).collect()
}

/// The 95 boundary scalars in `MEMORY_BOUNDARY`'s order,
/// `docs/spec/memory.md` §4.1: `t_0 … t_31`, `t_pc`, the low words of
/// `v_1 … v_31`, then their high words.
pub fn boundary_scalars(finals: &BoundaryFinals) -> Vec<Fp> {
    let mut out = Vec::with_capacity(95);
    out.extend(finals.reg_ts.iter().map(|t| Fp::from_u64(*t)));
    out.push(Fp::from_u64(finals.pc_ts));
    out.extend(
        finals
            .reg_values
            .iter()
            .map(|v| Fp::from_u64(*v & u32::MAX as u64)),
    );
    out.extend(finals.reg_values.iter().map(|v| Fp::from_u64(*v >> 32)));
    out
}

/// How many memory challenges the global transcript draws: `γ_M, α_addr,
/// α_ts, α_val, α_hi`.
pub const MEMORY_CHALLENGES: usize = 5;

/// What the global transcript yields: the transcript after its last squeeze,
/// the five memory challenges `γ_M, α_addr, α_ts, α_val, α_hi`, and the global
/// state digest.
pub struct GlobalTranscript {
    pub transcript: Transcript,
    pub memory: [Fp2; MEMORY_CHALLENGES],
    pub digest: Fp2,
}

/// The global transcript, `docs/spec/proof.md` §2: run identically by the
/// prover's global phase and by the verifier. Every field of `statement` is
/// absorbed but two: `memory_roots`, computed after the challenges and bound by
/// each shard's own proof, and `exit_status`, which step 0 requires to be 0
/// and step 10b, `verify_global_memory`, holds to `x10`'s final value in the
/// boundary absorbed here. A caller that skips step 10b has not bound `x10`
/// to it. Every shard's memory commitment precedes the memory challenges, so
/// no `M` column can be chosen after them.
///
/// `layer` is the proof's, its caller's to give (`docs/spec/proof.md` §2): 0
/// for an app's block, `ℓ` for a recursion node's proof at layer `ℓ`. G1
/// absorbs it beside the version, `[PROTOCOL_VERSION, layer]`, so a proof made
/// at one layer is refused at any other: every challenge moves from G1 on.
///
/// `statement` must be consistent with `vk`: one shard count per config family;
/// and `layer` at most `MAX_LAYER`, 256. The verifier checks both first and
/// refuses as `Statement`; a broken one here is a caller error and panics.
pub fn global_commit(vk: &VerifyingKey, statement: &PublicInputs, layer: u32) -> GlobalTranscript {
    global_transcript(&vk.config, vk.identity, statement, layer)
}

/// [`global_commit`] over the two things it reads of a key.
pub(crate) fn global_transcript(
    config: &VmConfig,
    identity: ProgramIdentity,
    statement: &PublicInputs,
    layer: u32,
) -> GlobalTranscript {
    assert!(
        layer <= MAX_LAYER,
        "a proof's layer is at most MAX_LAYER, and {layer} is above it"
    );
    let mut t = Transcript::new();
    t.append_scalars(
        tags::PROTOCOL_SUITE,
        &[
            Fp::from_u64(PROTOCOL_VERSION as u64),
            Fp::from_u64(layer as u64),
        ],
    );
    absorb_statement_descriptor(&mut t, config, &statement.shard_counts, &statement.windows);
    t.append_scalars(tags::PROGRAM_IDENTITY, &identity.0);
    t.append_scalars(
        tags::PUBLIC_INPUTS,
        &io_digest(&statement.input, &statement.output),
    );
    for c in &statement.memory_commitments {
        absorb_commitment(&mut t, tags::MEMORY_COMMITMENT, c);
    }
    t.append_scalars(
        tags::MEMORY_BOUNDARY,
        &boundary_scalars(&statement.boundary),
    );

    let mut memory = [Fp2::ZERO; MEMORY_CHALLENGES];
    for slot in memory.iter_mut() {
        *slot = t.challenge(tags::MEMORY_CHALLENGE);
    }
    let digest = t.challenge(tags::GLOBAL_STATE_DIGEST);
    GlobalTranscript {
        transcript: t,
        memory,
        digest,
    }
}

/// A shard transcript through its lookup challenges, `docs/spec/proof.md`
/// §4: the seed, the time window, the commitment to the shard's `W` columns,
/// multiplicities included, then `g` and `β`. Returns the transcript and the
/// two challenges.
pub fn shard_transcript(
    digest: Fp2,
    family: u32,
    index: u32,
    ts_window: [u64; 2],
    witness: &Commitment,
) -> (Transcript, Fp2, Fp2) {
    let mut t = Transcript::new();
    t.append_scalars(
        tags::SHARD_SEED,
        &[
            digest.c0,
            digest.c1,
            Fp::from_u64(family as u64),
            Fp::from_u64(index as u64),
        ],
    );
    t.append_scalars(
        tags::SHARD_TS_WINDOW,
        &[Fp::from_u64(ts_window[0]), Fp::from_u64(ts_window[1])],
    );
    absorb_commitment(&mut t, tags::WITNESS_COMMITMENT, witness);
    let g = t.challenge(tags::LOOKUP_CHALLENGE);
    let beta = t.challenge(tags::LOOKUP_CHALLENGE);
    (t, g, beta)
}

/// Opening batch `[start, end)`'s transcript up to its opening,
/// `docs/spec/proof.md` §5.2: a fresh sponge, O1 the global state digest and
/// the range, then O2 each shard's digest (S5), `shards` holding the digests
/// of positions `start` to `end − 1` in that order, then, for a batch opened
/// under a shape, O2a its shape and mask under `BATCH_SHAPE`
/// ([`crate::BatchShape::lanes`]). The opening (O3) runs in what this
/// returns, run alike by the prover and the verifier.
///
/// Every commitment and claim the opening reads precedes its first challenge
/// through these messages: a shard's digest binds its `W` commitment, its GKR
/// messages and so its point and values, and the global digest it was seeded
/// with, which binds its `M` commitment and, through the identity, its
/// family's `S` commitment; a padding shard's commitments, point and values
/// are constants of its kind, which O2a binds with its position. O1 binds the
/// batch to one statement and one range, O2 each shard to its place in it,
/// O2a its shape and padding.
///
/// `start ≤ end`, `shards` holds one digest per position of the range, and a
/// shape marks one position per shard; anything else is a caller error and
/// panics.
pub fn batch_transcript(
    digest: Fp2,
    start: u32,
    end: u32,
    shards: &[Digest],
    shape: Option<&crate::BatchShape>,
) -> Transcript {
    assert!(
        start <= end && shards.len() as u64 == u64::from(end - start),
        "batch_transcript: one shard digest per position of [start, end)"
    );
    assert!(
        shape.is_none_or(|s| s.marked() == shards.len()),
        "batch_transcript: the shape marks one position per shard"
    );
    let mut t = Transcript::new();
    t.append_scalars(
        tags::OPENING_BATCH,
        &[
            digest.c0,
            digest.c1,
            Fp::from_u64(start as u64),
            Fp::from_u64(end as u64),
        ],
    );
    for d in shards {
        t.append_scalars(tags::SHARD_DIGEST, d);
    }
    if let Some(shape) = shape {
        t.append_scalars(tags::BATCH_SHAPE, &shape.lanes());
    }
    t
}

/// Slots 1 to 4 and 14, `γ_M, α_addr, α_ts, α_val, α_hi`, from the global
/// transcript's five memory challenges.
pub fn memory_slots(memory: &[Fp2; MEMORY_CHALLENGES]) -> ExternalChallenges {
    let mut drawn = ExternalChallenges::new();
    let slots = [
        challenge_slot::MEM_GAMMA,
        challenge_slot::MEM_ALPHA_ADDR,
        challenge_slot::MEM_ALPHA_TS,
        challenge_slot::MEM_ALPHA_VAL,
        challenge_slot::MEM_ALPHA_HI,
    ];
    for (slot, value) in slots.iter().zip(memory) {
        drawn.insert(*slot, *value);
    }
    drawn
}

/// The window shard `index` of a window family initializes, on its own grid
/// of `2^trace_vars`-row windows, or `None` for a family whose rows are not a
/// window: 0 for `INIT_TEARDOWN`, `windows[index]` for `ZERO_WINDOWS`, the
/// public windows' constant ids, and the `index`-th window from the advice
/// origin up.
///
/// `index` is below the family's count and `windows` is the statement's list,
/// which the window rules hold to that count; anything else panics.
pub fn shard_window(family: u32, index: u32, windows: &[u32], trace_vars: u32) -> Option<u32> {
    match family {
        family::INIT_TEARDOWN => Some(0),
        family::ZERO_WINDOWS => Some(windows[index as usize]),
        // The public windows' ids are constants, because their height is.
        family::PUBLIC_INPUT => Some(family::PUBLIC_INPUT_WINDOW),
        family::PUBLIC_OUTPUT => Some(family::PUBLIC_OUTPUT_WINDOW),
        family::ADVICE_WINDOWS => Some(advice_first_window(1 << trace_vars) + index),
        _ => None,
    }
}

/// The external challenges shard `(family, index)`'s circuit reads,
/// `docs/spec/proof.md` §4: slots 1 to 4 from `memory`; for a window
/// family, the derived slot 5 at [`shard_window`]'s window; then the LogUp
/// slots from `g`, `β` and the circuit. Panics as [`shard_window`] does.
pub fn shard_challenges(
    circuit: &constraints::FamilyCircuit,
    index: u32,
    windows: &[u32],
    memory: &[Fp2; MEMORY_CHALLENGES],
    g: Fp2,
    beta: Fp2,
) -> ExternalChallenges {
    let drawn = memory_slots(memory);
    let trace_vars = circuit.artifact.trace_vars;
    let mut out = match shard_window(circuit.family, index, windows, trace_vars) {
        Some(w) => window_challenges(&drawn, w, trace_vars),
        None => drawn,
    };
    gkr_verify::insert_lookup_challenges(&mut out, g, beta, &circuit.artifact);
    out
}

/// Every final 0: a helper for tests building a statement by hand.
#[cfg(test)]
pub(crate) fn empty_finals() -> BoundaryFinals {
    BoundaryFinals {
        reg_ts: [0; 32],
        pc_ts: 0,
        reg_values: [0; 31],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn config() -> VmConfig {
        VmConfig {
            families: vec![
                (family::ADD_SUB_LUI_AUIPC, 1 << 20),
                (family::MEM_WORD, 1 << 20),
                (family::INIT_TEARDOWN, 1 << 16),
                (family::ZERO_WINDOWS, 1 << 16),
                (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::ADVICE_WINDOWS, 1 << 16),
            ],
            bytecode_size_words: 1 << 20,
        }
    }

    /// The init families lead, then every other family ascending, each
    /// family's shards ascending; a family with count 0 has no entry.
    #[test]
    fn the_statement_order_puts_the_init_families_first() {
        assert_eq!(
            statement_shards(&config(), &[2, 0, 1, 2, 1, 1, 0]),
            vec![
                (family::INIT_TEARDOWN, 0),
                (family::ZERO_WINDOWS, 0),
                (family::ZERO_WINDOWS, 1),
                (family::ADD_SUB_LUI_AUIPC, 0),
                (family::ADD_SUB_LUI_AUIPC, 1),
                // The public pair, in the same ascending tail as any other
                // family; `ADVICE_WINDOWS` has no shard here.
                (family::PUBLIC_INPUT, 0),
                (family::PUBLIC_OUTPUT, 0),
            ]
        );
    }

    /// The window height is the three window families' one height, and the two
    /// public value families are at their pinned one
    /// (`docs/spec/public-values.md` §2).
    #[test]
    fn the_window_height_is_the_window_families_one_height() {
        assert_eq!(window_height(&config()), Ok(1 << 16));

        let mut bad = config();
        bad.families[3].1 = 1 << 18;
        assert_eq!(
            window_height(&bad),
            Err("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS have one height")
        );

        let mut bad = config();
        bad.families[6].1 = 1 << 18;
        assert_eq!(
            window_height(&bad),
            Err("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS have one height")
        );

        let mut bad = config();
        bad.families[4].1 = 1 << 16;
        assert_eq!(
            window_height(&bad),
            Err("the public value families are at family::PUBLIC_WINDOW_HEIGHT")
        );

        let mut bad = config();
        bad.families.remove(6);
        assert_eq!(
            window_height(&bad),
            Err("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS are in every VmConfig")
        );

        let mut bad = config();
        bad.families.remove(4);
        assert_eq!(
            window_height(&bad),
            Err("PUBLIC_INPUT and PUBLIC_OUTPUT are in every VmConfig")
        );
    }

    /// The boundary message is `t_0 … t_31, t_pc, v_1 … v_31, u_1 … u_31`: the
    /// values' low words, then their high words.
    #[test]
    fn the_boundary_scalars_are_in_the_frozen_order() {
        let mut f = empty_finals();
        f.reg_ts[31] = 5;
        f.pc_ts = 6;
        f.reg_values[0] = 7 | 8 << 32;
        f.reg_values[30] = 9 << 32;
        let s = boundary_scalars(&f);
        assert_eq!(s.len(), 95);
        assert_eq!(s[31], Fp::from_u64(5));
        assert_eq!(s[32], Fp::from_u64(6));
        assert_eq!(s[33], Fp::from_u64(7));
        assert_eq!(s[63], Fp::ZERO);
        assert_eq!(s[64], Fp::from_u64(8));
        assert_eq!(s[94], Fp::from_u64(9));
    }

    /// The trivial window is the 38-bit clock.
    #[test]
    fn the_trivial_window_is_the_whole_clock() {
        assert_eq!(TRIVIAL_TS_WINDOW, [0, 1u64 << 38]);
    }
}
