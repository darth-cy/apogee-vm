//! A recursion node's formats and digests, `docs/spec/recursion.md` §1 and
//! §3.2, and a block's segments, closing and claims, `docs/spec/proof.md`
//! §10.
//!
//! A node reads a [`NodeInput`] and writes a [`NodeJournal`], both of fixed
//! size. Its open [`Segment`]s, at most two, travel beside its proof as
//! [`NodeLists`], held to the journal's count and chain. The block claims
//! under it travel with no node: its journal carries its piece of the
//! workload's **claims chain**, `h_start` to `h_end`, and their count, and
//! only the final proof lists the claims, each once, streamed
//! ([`ClaimsChain`], `check_claims`). Their wire forms are §9's encoding
//! (`docs/spec/proof.md` §10.5), and every decoder is total, as
//! [`crate::wire`]'s are.
//!
//! Every digest here is `digest()` of a fresh sponge after one typed message
//! (`docs/spec/transcript.md` §3), under a tag of its own: the admitted
//! digest ([`fam_digest`]), a seal ([`seal`]) — of a key root's leaf or node
//! ([`key_root`]) and of the cursor ([`crate::Cursor::seal`]) among them — a
//! link of the claims chain ([`claim_link`]) or of a journal's segments
//! chain ([`segment_link`]), a commitment's digest and a public string's.
//! They are the native forms a node's programs are held to
//! (`docs/spec/recursion.md` §6.6), and what closing and the final verifier
//! recompute (`docs/spec/proof.md` §10.3, §10.4).
//!
//! A batch's segment, merging and a block's closing are here natively
//! (`docs/spec/proof.md` §10.2, §10.3): a batch's [`Segment`] is what
//! verifying one opening batch establishes, walked from the batch's boundary
//! state (`segment_of_batch`, which only this crate's tests build);
//! `merge_segments` joins adjacent ones; and `close_segments` holds a block's
//! merged segment to its [`ClosingInputs`] and key, C1 to C5, answering with
//! the block's claim and the digest of the record it reconstructed.

use alloc::vec::Vec;

use constants::recursion::{
    seal as kind, FAM_MAX, MAX_WORKLOAD_BLOCKS, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES,
};
use constants::{family, guest_memory, transcript_tags as tags, MAX_LAYER};
use field::{Fp, Fp2};
use gkr_verify::BoundaryFinals;
use pcs_verify::{Commitment, SetupClaim, SETUP_VARS};
use transcript::{io_digest, io_digest_of, Digest, Tag, Transcript};
use transcript::{TranscriptSnapshot, WIDTH};

use crate::reduce::{memory_half, GlobalChallenges};
use crate::statement::{
    absorb_commitment, check_statement_rows, check_window_counts, global_head, global_tail,
    identity_digest, position_window, BoundaryState, Cursor, GlobalSponge, ProgramIdentity,
    VmConfig, MEMORY_CHALLENGES,
};
use crate::types::{
    committed_groups, opening_shape, read_finals, write_finals, PublicInputs, VerifyError,
    VerifyingKey,
};
use crate::wire::{Read, Reader, Writer};

/// The zero digest, 8 zero lanes: where the claims chain and a segments
/// chain start (`h_0`, `g_0`), a node's `h_start` and `h_end` when it has no
/// claim, an identity slot past a node's `count`, an empty slot of a key
/// root, and an absent string's lanes in a segment.
pub const ZERO_DIGEST: Digest = [Fp::ZERO; 8];

/// The most open segments a node passes up (`docs/spec/proof.md` §10.3): a
/// leaf its batch's, a join one for each block across an end of its range.
pub const MAX_OPEN_SEGMENTS: u32 = 2;

/// A block claim's bytes on the wire, its identity's and its `io`'s lanes.
pub const CLAIM_BYTES: usize = 2 * DIGEST_BYTES;

const DIGEST_BYTES: usize = 64;
const EXT_BYTES: usize = 16;
const SPONGE_BYTES: usize = 8 * WIDTH + 4;

// The fixed forms' sizes from their fields (`docs/spec/proof.md` §10.5), held
// to the numbers `constants::recursion` assigns them and to a public window's
// payload, which holds each. A setup claim is `SETUP_VARS` coordinates and its
// value, `SETUP_VARS` being the setup prefix's variables (`docs/spec/pcs.md`
// §7.3).
const _: () = assert!(4 + 4 + FAM_MAX * DIGEST_BYTES == NODE_INPUT_BYTES);
const _: () = assert!(
    4 + DIGEST_BYTES + (SETUP_VARS + 1) * EXT_BYTES + 4 + 4 + 3 * DIGEST_BYTES
        == NODE_JOURNAL_BYTES
);
const _: () = assert!(NODE_INPUT_BYTES <= guest_memory::PUBLIC_PAYLOAD_BYTES as usize);
const _: () = assert!(NODE_JOURNAL_BYTES <= guest_memory::PUBLIC_PAYLOAD_BYTES as usize);

/// A segment's least bytes on the wire, both its strings absent: 658.
const SEGMENT_MIN_BYTES: usize = 2 * DIGEST_BYTES
    + (MEMORY_CHALLENGES + 1) * EXT_BYTES
    + 4
    + 4
    + 2 * SPONGE_BYTES
    + 2 * DIGEST_BYTES
    + 2 * EXT_BYTES
    + 2;
const _: () = assert!(SEGMENT_MIN_BYTES == 658);

/// A node's layer is 1 to 255: 0 is an app's block and 256 the wrap's
/// (`docs/spec/proof.md` §2).
fn is_node_layer(layer: u32) -> bool {
    (1..MAX_LAYER).contains(&layer)
}

// ---------------------------------------------------------------------------
// The forms
// ---------------------------------------------------------------------------

/// A node's public input, `docs/spec/recursion.md` §1.1: the layer its proof
/// is made at and the identities it admits as children. The list is data,
/// not identity: a node cannot hold its own identity, so whoever accepts a top
/// proof pins the list and checks the top proof's identity against it (§1.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeInput {
    /// `ℓ`, 1 to 255.
    pub layer: u32,
    /// The admitted identities, 1 to [`FAM_MAX`] of them: `count` is their
    /// number, and the fixed form pads them with zero identities.
    pub admitted: Vec<ProgramIdentity>,
}

/// A node's journal, `docs/spec/recursion.md` §1.2: 636 bytes whatever the
/// node verified, because a fixed `FINISH` writes it. Its open segments
/// travel beside the proof ([`NodeLists`]), held to `nsegs` and `segs`; the
/// claims under it travel with no node, and only its piece of the claims
/// chain is here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeJournal {
    /// `ℓ`, as in the node's public input.
    pub layer: u32,
    /// The admitted digest of the node's public input ([`fam_digest`]).
    pub fam: Digest,
    /// The node's setup claim `S̃(ρ) = s`, into which every opening below it
    /// merged its own (`docs/spec/recursion.md` §4.5): what the final
    /// verifier holds to the key's setup (`docs/spec/proof.md` §10.4, F5).
    pub setup: SetupClaim,
    /// The block claims under the node: its piece of the claims chain's
    /// length.
    pub nblocks: u32,
    /// The open segments' count, at most [`MAX_OPEN_SEGMENTS`].
    pub nsegs: u32,
    /// The claims chain before the node's first claim, 0 where it has none.
    pub h_start: Digest,
    /// The claims chain after its last, 0 where it has none.
    pub h_end: Digest,
    /// The open segments' chain, [`segments_chain`].
    pub segs: Digest,
}

/// A block claim, `docs/spec/proof.md` §10.3: the program of `identity`, on
/// the public input and output whose `io_digest` is `io`, exited 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockClaim {
    pub identity: ProgramIdentity,
    pub io: Digest,
}

/// A segment, `docs/spec/proof.md` §10.2: what verifying opening batch
/// `[a, b)` of a block establishes, against the key of `identity` and root
/// `kt`, under `glob`, its positions walked from the global state `g_a` and
/// the cursor `w_a` seals to `g_b` and `w_b`; and what merging adjacent ones
/// keeps (§10.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub identity: ProgramIdentity,
    /// The key root ([`key_root`]) every position's entry was held to.
    pub kt: Digest,
    /// The five memory challenges and the global state digest the batch was
    /// verified under (`docs/spec/proof.md` §2, G8–G9).
    pub glob: GlobalChallenges,
    pub a: u32,
    pub b: u32,
    /// The global state at `a`: `(g_a, at_a)`, lanes and absorb position.
    pub g_a: GlobalSponge,
    /// The global state at `b`: `(g_b, at_b)`.
    pub g_b: GlobalSponge,
    /// The cursor's seal at `a` and at `b` (`docs/spec/proof.md` §10.1).
    pub w_a: Digest,
    pub w_b: Digest,
    /// The products of the range's read roots and of its write roots.
    pub read: Fp2,
    pub write: Fp2,
    /// The input's [`string_digest`](crate::string_digest), present exactly
    /// when the range holds the `PUBLIC_INPUT` shard.
    pub input: Option<Digest>,
    /// The output's, present exactly when it holds the `PUBLIC_OUTPUT` shard.
    pub output: Option<Digest>,
}

/// The list beside a node's proof, `docs/spec/proof.md` §10.5: its open
/// segments, at most [`MAX_OPEN_SEGMENTS`], in item order, and no claim.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeLists {
    pub segments: Vec<Segment>,
}

/// A block's **closing inputs** (`docs/spec/orchestration.md` §2): what its
/// closing reads of its statement — its **header**, all of it but its
/// positions: its strings, its exit status, its counts, and its boundary,
/// its config the key's — and of its positions one value, `z_n`, its last
/// `ZERO_WINDOWS` window id, which the final cursor seals beside the counts
/// (`docs/spec/proof.md` §10.1, §10.3). What a block's storage keeps once its
/// positions are gone, and all `close_segments` reads of the statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosingInputs {
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub exit_status: u32,
    /// One count per config family, in config order.
    pub shard_counts: Vec<u32>,
    pub boundary: BoundaryFinals,
    /// `z_n`, 0 for a block with no `ZERO_WINDOWS` shard.
    pub last_zero_window: u32,
}

// ---------------------------------------------------------------------------
// Lanes and digests
// ---------------------------------------------------------------------------

/// `digest()` of a fresh sponge after `append_scalars(tag, lanes)`.
fn one_message(tag: Tag, lanes: &[Fp]) -> Digest {
    let mut t = Transcript::new();
    t.append_scalars(tag, lanes);
    t.digest()
}

/// `seal(kind, lanes)`, `docs/spec/recursion.md` §3.2: `digest()` of a fresh
/// sponge after `append_scalars(NODE_SEAL, [kind] ++ lanes)`, `kind` one of
/// `constants::recursion::seal`, which keeps two seals of the same lanes for
/// different uses apart. No lanes seal to 0 short of a preimage, which is why
/// 0 can stand for "none" wherever a seal is held.
pub fn seal(kind: u64, lanes: &[Fp]) -> Digest {
    let mut message = Vec::with_capacity(1 + lanes.len());
    message.push(Fp::from_u64(kind));
    message.extend_from_slice(lanes);
    one_message(tags::NODE_SEAL, &message)
}

/// `fam`, the admitted digest of a node admitting `admitted`,
/// `docs/spec/recursion.md` §1.1: `digest()` of a fresh sponge after one
/// `ADMITTED` message, `[count, 128 lanes]`, the identities and then zero
/// identities to [`FAM_MAX`]. `count` is `admitted.len()`, which a node's
/// input holds from 1 to `FAM_MAX`; more is a caller error and panics.
pub fn fam_digest(admitted: &[ProgramIdentity]) -> Digest {
    assert!(
        admitted.len() <= FAM_MAX,
        "a node admits at most FAM_MAX identities"
    );
    let mut message = Vec::with_capacity(1 + 8 * FAM_MAX);
    message.push(Fp::from_u64(admitted.len() as u64));
    for slot in 0..FAM_MAX {
        message.extend_from_slice(&admitted.get(slot).map_or(ZERO_DIGEST, |id| id.0));
    }
    one_message(tags::ADMITTED, &message)
}

/// A commitment's digest, `docs/spec/proof.md` §10.1: `digest()` of a fresh
/// sponge after `absorb_commitment(tag, c)`, `MEMORY_COMMITMENT` for `M`,
/// `WITNESS_COMMITMENT` for `W` and `SETUP_COMMITMENT` for `S`; the empty
/// commitment is an empty message. Records and a node's key entries carry
/// these 8 lanes, never the payloads.
pub fn commitment_digest(tag: Tag, c: &Commitment) -> Digest {
    let mut t = Transcript::new();
    absorb_commitment(&mut t, tag, c);
    t.digest()
}

impl BlockClaim {
    /// Its lanes as a chain's entry: the identity's 8, then `io`'s.
    pub fn lanes(&self) -> [Fp; 16] {
        let mut out = [Fp::ZERO; 16];
        out[..8].copy_from_slice(&self.identity.0);
        out[8..].copy_from_slice(&self.io);
        out
    }

    /// Its wire form, [`CLAIM_BYTES`]: the identity's lanes, then `io`'s.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_digest(&mut w, &self.identity.0);
        write_digest(&mut w, &self.io);
        w.bytes
    }

    /// Decode one claim of exactly [`CLAIM_BYTES`], refusing a lane at or
    /// above `p`: what a claims file's reader decodes a claim at a time.
    pub fn from_bytes(bytes: &[u8]) -> Result<BlockClaim, &'static str> {
        let mut r = Reader::new(bytes);
        let claim = read_claim(&mut r)?;
        r.finish()?;
        Ok(claim)
    }
}

// ---------------------------------------------------------------------------
// The claims chain, `docs/spec/proof.md` §10.4
// ---------------------------------------------------------------------------

/// A link of the claims chain, `docs/spec/proof.md` §10.4:
/// `h_{j+1} = digest()` of a fresh sponge after
/// `append_scalars(BLOCK_CLAIM, [h_j, identity, io])`, 24 lanes.
pub fn claim_link(h: &Digest, claim: &BlockClaim) -> Digest {
    let mut message = Vec::with_capacity(24);
    message.extend_from_slice(h);
    message.extend_from_slice(&claim.lanes());
    one_message(tags::BLOCK_CLAIM, &message)
}

/// The claims chain run a claim at a time from a value of it, its claims
/// counted with a checked `u32` addition: what a join links and the final
/// verifier streams, holding one value and one count, never the list
/// (`docs/spec/proof.md` §10.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimsChain {
    end: Digest,
    count: u32,
}

impl ClaimsChain {
    /// The chain from `start`, no claim taken: from 0, a workload's whole
    /// chain; from a journal's `h_start`, its piece.
    pub fn starting_at(start: Digest) -> ClaimsChain {
        ClaimsChain {
            end: start,
            count: 0,
        }
    }

    /// Extend it by `claim`, refusing a claim past
    /// [`MAX_WORKLOAD_BLOCKS`], which no workload holds, as `Statement`.
    // The bound is `u32::MAX` today, which the comparison would still hold
    // were it lowered.
    #[allow(clippy::absurd_extreme_comparisons)]
    pub fn push(&mut self, claim: &BlockClaim) -> Result<(), VerifyError> {
        if self.count >= MAX_WORKLOAD_BLOCKS {
            return Err(claims::TOO_MANY);
        }
        self.end = claim_link(&self.end, claim);
        self.count += 1;
        Ok(())
    }

    /// Link a child's piece of the chain, as a join takes each child's
    /// claims as one link (`docs/spec/recursion.md` §1.2): its `h_start`
    /// held to the chain so far, refused as `Statement` ([`claims::LINK`]);
    /// the chain going on from its `h_end`; and its `nblocks` added with a
    /// checked `u32` addition, refused past [`MAX_WORKLOAD_BLOCKS`]. A child
    /// of no claim adds nothing and is not linked.
    #[allow(clippy::absurd_extreme_comparisons)]
    pub fn link(
        &mut self,
        h_start: &Digest,
        h_end: &Digest,
        nblocks: u32,
    ) -> Result<(), VerifyError> {
        if nblocks == 0 {
            return Ok(());
        }
        if *h_start != self.end {
            return Err(claims::LINK);
        }
        self.count = self
            .count
            .checked_add(nblocks)
            .filter(|c| *c <= MAX_WORKLOAD_BLOCKS)
            .ok_or(claims::TOO_MANY)?;
        self.end = *h_end;
        Ok(())
    }

    /// The chain's value after the claims taken.
    pub fn end(&self) -> Digest {
        self.end
    }

    /// The claims taken.
    pub fn count(&self) -> u32 {
        self.count
    }
}

/// The chain from `start` over `claims`, in order, with their count, or
/// [`ClaimsChain::push`]'s refusal.
pub fn claims_chain(start: Digest, claims: &[BlockClaim]) -> Result<ClaimsChain, VerifyError> {
    let mut chain = ClaimsChain::starting_at(start);
    for c in claims {
        chain.push(c)?;
    }
    Ok(chain)
}

/// Internal, not an acceptance: `pub` for `verifier`'s `verify_final`.
///
/// **F6** (`docs/spec/proof.md` §10.4) over a top node's journal and the
/// final proof's claims, streamed in block order: the journal's `h_start` is
/// 0; it claims at least one block, an empty workload having no final
/// proof; each claim decodes, one that does not refused there, and they are
/// no more than its `nblocks`, refused as soon as one more arrives; the chain
/// from 0 over them ends at its `h_end`; and they number its `nblocks`.
/// Every refusal is `Statement`. One pass, a claim at a time, in bounded
/// memory: a caller that acts on the claims takes each as it streams by,
/// wrapping `claims`, and acts once the whole final proof is accepted.
/// Accepted, the answer is the count.
#[doc(hidden)]
pub fn check_claims<I>(journal: &NodeJournal, claims: I) -> Result<u32, VerifyError>
where
    I: IntoIterator<Item = Result<BlockClaim, &'static str>>,
{
    if journal.h_start != ZERO_DIGEST {
        return Err(claims::START);
    }
    if journal.nblocks == 0 {
        return Err(claims::EMPTY);
    }
    let mut chain = ClaimsChain::starting_at(ZERO_DIGEST);
    for claim in claims {
        let claim = claim.map_err(VerifyError::Statement)?;
        if chain.count() >= journal.nblocks {
            return Err(claims::COUNT);
        }
        chain.push(&claim)?;
    }
    if chain.end() != journal.h_end {
        return Err(claims::CHAIN);
    }
    if chain.count() != journal.nblocks {
        return Err(claims::COUNT);
    }
    Ok(chain.count())
}

/// The claims chain's and a final proof's claims' refusals
/// (`docs/spec/proof.md` §10.4, F6), all `Statement`.
pub mod claims {
    use crate::types::VerifyError;

    /// The top journal's chain does not start at 0.
    pub const START: VerifyError =
        VerifyError::Statement("the journal's claims chain does not start at 0");
    /// The top journal claims no block: an empty workload has no final
    /// proof.
    pub const EMPTY: VerifyError = VerifyError::Statement(
        "the journal claims no block, and a final proof claims at least one",
    );
    /// The claims are more or fewer than the journal's `nblocks`.
    pub const COUNT: VerifyError =
        VerifyError::Statement("the claims are not as many as the journal's");
    /// The chain over the claims does not end at the journal's `h_end`.
    pub const CHAIN: VerifyError = VerifyError::Statement("the claims are not the journal's chain");
    /// A child's piece that does not start where the chain is.
    pub const LINK: VerifyError =
        VerifyError::Statement("a child's claims do not start where the chain is");
    /// A claim past `MAX_WORKLOAD_BLOCKS`.
    pub const TOO_MANY: VerifyError =
        VerifyError::Statement("more than 2^32 - 1 claims, more than a workload holds");
}

// ---------------------------------------------------------------------------
// The key root, `docs/spec/proof.md` §10.1
// ---------------------------------------------------------------------------

/// The key root's depth: 64 slots, one a family id.
pub const KEY_DEPTH: usize = 6;
/// The key root's slots, `2^KEY_DEPTH`.
pub const KEY_SLOTS: usize = 1 << KEY_DEPTH;
const _: () = assert!(family::COUNT as usize <= KEY_SLOTS);

/// Config family `f`'s key entry `(f, h, ℓ_M, d_S)` (`docs/spec/proof.md`
/// §10.1): its height, its row count; the lanes of one of its shards'
/// memory commitments, a constant of its circuit's `M` shape, 0 for a shape
/// with no root level, which no registered family has; and its setup
/// commitment's digest. `None` for a family not in the key's config.
/// `vk` has passed its load, one circuit and one setup commitment per config
/// family; anything else is a caller error and panics.
pub fn key_entry(vk: &VerifyingKey, f: u32) -> Option<[Fp; 11]> {
    let i = vk.config.families.iter().position(|(g, _)| *g == f)?;
    let height = vk.config.families[i].1;
    let circuit = vk.circuit(f).expect("a config family has its circuit");
    let shape = opening_shape(&circuit.artifact);
    let columns = committed_groups(&circuit.artifact)[0];
    let lanes = shape.root().map_or(0, |_| {
        let (n, len) = shape.commitment_shape(columns);
        n * len
    });
    let d_s = commitment_digest(
        tags::SETUP_COMMITMENT,
        vk.setup_commitments
            .get(i)
            .expect("a config family has its setup commitment"),
    );
    let mut entry = [Fp::ZERO; 11];
    entry[0] = Fp::from_u64(f.into());
    entry[1] = Fp::from_u64(height.into());
    entry[2] = Fp::from_u64(lanes as u64);
    entry[3..].copy_from_slice(&d_s);
    Some(entry)
}

/// The key root's 64 leaves: slot `f` `seal(KEY, [f, h, ℓ_M, d_S])` for a
/// config family `f`, 8 zero lanes for every other.
pub fn key_leaves(vk: &VerifyingKey) -> [Digest; KEY_SLOTS] {
    let mut leaves = [ZERO_DIGEST; KEY_SLOTS];
    for (f, _) in &vk.config.families {
        let entry = key_entry(vk, *f).expect("a config family's entry");
        leaves[*f as usize] = seal(kind::KEY, &entry);
    }
    leaves
}

/// An inner node of the key root, `seal(KEY, [left, right])`: 17 lanes with
/// the kind, so never a leaf's 12.
fn key_node(left: &Digest, right: &Digest) -> Digest {
    let mut lanes = [Fp::ZERO; 16];
    lanes[..8].copy_from_slice(left);
    lanes[8..].copy_from_slice(right);
    seal(kind::KEY, &lanes)
}

/// **The key root** `kt`, `docs/spec/proof.md` §10.1: the root of the binary
/// Merkle tree of depth 6 over [`key_leaves`], every inner node
/// `seal(KEY, [left, right])`. `vk` as [`key_entry`] takes it.
pub fn key_root(vk: &VerifyingKey) -> Digest {
    let mut level: Vec<Digest> = key_leaves(vk).to_vec();
    while level.len() > 1 {
        level = level
            .chunks(2)
            .map(|pair| key_node(&pair[0], &pair[1]))
            .collect();
    }
    level[0]
}

/// Slot `f`'s siblings, leaf level first: the path that holds its leaf to
/// [`key_root`], turning by `f`'s bits. `None` for `f` past the slots.
pub fn key_path(vk: &VerifyingKey, f: u32) -> Option<[Digest; KEY_DEPTH]> {
    let mut at = usize::try_from(f).ok().filter(|f| *f < KEY_SLOTS)?;
    let mut level: Vec<Digest> = key_leaves(vk).to_vec();
    let mut path = [ZERO_DIGEST; KEY_DEPTH];
    for sibling in path.iter_mut() {
        *sibling = level[at ^ 1];
        level = level
            .chunks(2)
            .map(|pair| key_node(&pair[0], &pair[1]))
            .collect();
        at /= 2;
    }
    Some(path)
}

/// The root a leaf at slot `f` and its `path` give, as a node holds an entry
/// to `kt` (`docs/spec/proof.md` §10.2, step 2). `f` past the slots answers
/// with no root.
pub fn key_root_of_path(leaf: &Digest, f: u32, path: &[Digest; KEY_DEPTH]) -> Option<Digest> {
    let f = usize::try_from(f).ok().filter(|f| *f < KEY_SLOTS)?;
    let mut node = *leaf;
    for (depth, sibling) in path.iter().enumerate() {
        node = match (f >> depth) & 1 {
            0 => key_node(&node, sibling),
            _ => key_node(sibling, &node),
        };
    }
    Some(node)
}

// ---------------------------------------------------------------------------
// Segments, `docs/spec/proof.md` §10.2
// ---------------------------------------------------------------------------

impl Segment {
    /// A segment's lanes as a chain's entry.
    pub const LANES: usize = 102;

    /// Its lanes, `docs/spec/proof.md` §10.2: its fields in order, `glob`'s
    /// six values, `read` and `write` two lanes each, a global state its 16
    /// lanes then its position, and each string a 1 then its digest's 8
    /// lanes, or a 0 then 8 zero lanes where it is absent.
    pub fn lanes(&self) -> [Fp; Segment::LANES] {
        let mut out = Vec::with_capacity(Segment::LANES);
        out.extend_from_slice(&self.identity.0);
        out.extend_from_slice(&self.kt);
        for v in self.glob.memory.iter().chain([&self.glob.digest]) {
            out.extend([v.c0, v.c1]);
        }
        out.extend([self.a, self.b].map(|v| Fp::from_u64(v.into())));
        for g in [&self.g_a, &self.g_b] {
            out.extend_from_slice(&g.lanes);
            out.push(Fp::from_u64(g.at.into()));
        }
        out.extend_from_slice(&self.w_a);
        out.extend_from_slice(&self.w_b);
        out.extend([self.read.c0, self.read.c1, self.write.c0, self.write.c1]);
        for string in [self.input, self.output] {
            out.push(Fp::from_u64(string.is_some().into()));
            out.extend_from_slice(&string.unwrap_or(ZERO_DIGEST));
        }
        out.try_into().expect("a segment is 102 lanes")
    }
}

/// A link of a journal's segments chain, `docs/spec/recursion.md` §1.2:
/// `g_{j+1} = digest()` of a fresh sponge after
/// `append_scalars(SEGMENT, [g_j, the segment's 102 lanes])`.
pub fn segment_link(g: &Digest, segment: &Segment) -> Digest {
    let mut message = Vec::with_capacity(8 + Segment::LANES);
    message.extend_from_slice(g);
    message.extend_from_slice(&segment.lanes());
    one_message(tags::SEGMENT, &message)
}

/// `g_n` over `segments` from `g_0 = 0`: the `segs` of a journal that lists
/// them.
pub fn segments_chain(segments: &[Segment]) -> Digest {
    segments
        .iter()
        .fold(ZERO_DIGEST, |g, s| segment_link(&g, s))
}

/// The global sponge a state's lanes and position resume, or `None` for a
/// position past the rate. From G1 to G7 the sponge only absorbs, so its
/// squeeze position is the rate's (`docs/spec/proof.md` §10.1).
fn resume(g: &GlobalSponge) -> Option<Transcript> {
    let at = usize::try_from(g.at).ok()?;
    TranscriptSnapshot::absorbing(g.lanes, at).map(|s| Transcript::restore(&s))
}

/// The walk of statement `public`'s positions from `start` to `end`
/// (`docs/spec/proof.md` §10.2, steps 1, 3 and 5): from `start`'s global
/// state and cursor, each position's G6a messages absorbed — `SHARD_POSITION`
/// `[f, w]`, its family and its window ([`position_window`], its index the
/// cursor's count of `f`), then its memory commitment — and the cursor past
/// it. Answers with the boundary state at `end`, or `None` for a `start`
/// whose absorb position is past the rate, which no global state has.
///
/// `public` is a statement `derive_global_phase` accepted under a key of
/// `config`, and `start.position ≤ end ≤` its positions; anything else is a
/// caller error and panics, as `global_commit` does. The prover's one pass
/// gives every batch's start ([`crate::global_commit_bounded`]); this walks
/// one batch, as its node does.
pub fn walk_positions(
    config: &VmConfig,
    public: &PublicInputs,
    start: &BoundaryState,
    end: u32,
) -> Option<BoundaryState> {
    let mut t = resume(&start.global)?;
    let mut cursor = start.cursor;
    for p in start.position as usize..end as usize {
        let f = public.order[p];
        let window = position_window(config, &public.windows, f, cursor.counts[f as usize]);
        t.append_scalars(
            tags::SHARD_POSITION,
            &[Fp::from_u64(f.into()), Fp::from_u64(window.into())],
        );
        absorb_commitment(
            &mut t,
            tags::MEMORY_COMMITMENT,
            &public.memory_commitments[p],
        );
        cursor.take(f, window);
    }
    Some(BoundaryState {
        position: end,
        global: GlobalSponge::of(&t.snapshot()),
        cursor,
        seal: cursor.seal(),
    })
}

/// Test-only: the native reference the tests hold a batch's segment to.
///
/// The segment of opening batch `batch` of statement `public` under `vk`,
/// natively (`docs/spec/proof.md` §10.2): step 11 over the batch, as
/// [`verify_opening_batch`] runs it, then the segment of `[a, b)` — the key's
/// identity and root, `global` as its `glob`, `start`'s global state and
/// cursor seal at `a`, the walk's at `b` ([`walk_positions`]), the products
/// of the batch's proofs' read and of their write roots, and the digest of
/// each public string whose window shard the range holds. It answers with
/// the segment and the batch's setup claim, **unchecked**: a caller that
/// accepts the batch merges it into a claim the final verifier checks, or
/// checks it itself (step 12), as `verify_block` does at B7.
///
/// `start` is the statement's boundary state at `a`, the one the prover's
/// pass records for every batch ([`crate::global_commit_bounded`]) and a
/// batch's handoff carries: a node takes it from its advice, holding the
/// cursor's values to their seal, and so does this, refusing as `Statement` a
/// state at another position, a cursor that is not its seal's or a position
/// past the rate. Of another statement, it makes a segment no closing
/// accepts (§10.3).
///
/// `shards` and `claims` are as [`verify_opening_batch`] takes them:
/// `claims[i]` is [`crate::verify_shard_local`]'s answer for `shards[i]`, at
/// position `batch.start + i`, and the caller owes steps 4 to 9 and 10c that
/// way. `global` is [`crate::derive_global_phase`]`(vk, public, layer)`, so
/// `public` is a statement it accepted under `vk`, a key that loaded;
/// anything else is a caller error and panics, as [`walk_positions`] does.
/// Nothing `shards`, `claims`, `batch` or `start` carries makes this panic: a
/// batch the partition does not make, or proofs and claims that are not its
/// shards', in order, are refused at step 11, and a proof short of its two
/// roots as `Malformed`.
#[cfg(test)]
pub(crate) fn segment_of_batch(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &PublicInputs,
    shards: &[crate::types::ShardProof],
    claims: &[crate::reduce::ColumnClaims],
    batch: &crate::block::OpeningBatch,
    start: &BoundaryState,
) -> Result<(Segment, SetupClaim), VerifyError> {
    // 11. Past it, the batch is `[a, b)` with `0 < b − a`, within the
    //     statement, and `shards` are its positions' proofs in order.
    let claim = crate::reduce::verify_opening_batch(vk, global, public, shards, claims, batch)?;

    let statement = VerifyError::Statement;
    if start.position != batch.start {
        return Err(statement(
            "the boundary state is not at the batch's first position",
        ));
    }
    if start.seal != start.cursor.seal() {
        return Err(statement("the boundary state's cursor is not its seal's"));
    }
    let end = walk_positions(&vk.config, public, start, batch.end).ok_or(statement(
        "the boundary state's absorb position is past the rate",
    ))?;

    let mut read = Fp2::ONE;
    let mut write = Fp2::ONE;
    for proof in shards {
        let roots = crate::block::roots_of(proof)?;
        read *= roots[constants::memory::READ_ROOT];
        write *= roots[constants::memory::WRITE_ROOT];
    }
    let range = &public.order[batch.start as usize..batch.end as usize];
    let holds = |f: u32| range.contains(&f);
    let segment = Segment {
        identity: vk.identity,
        kt: key_root(vk),
        glob: *global,
        a: batch.start,
        b: batch.end,
        g_a: start.global,
        g_b: end.global,
        w_a: start.seal,
        w_b: end.seal,
        read,
        write,
        input: holds(family::PUBLIC_INPUT)
            .then(|| transcript::string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
        output: holds(family::PUBLIC_OUTPUT)
            .then(|| transcript::string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
    };
    Ok((segment, claim))
}

// ---------------------------------------------------------------------------
// Merging and closing, `docs/spec/proof.md` §10.3
// ---------------------------------------------------------------------------

/// Internal, not an acceptance: `pub` for `recursion`'s join.
///
/// Merge `σ` and `τ`, adjacent segments of one block, `σ` first
/// (`docs/spec/proof.md` §10.3), or refuse them: a segment of no position
/// as `Statement` ([`closing::EMPTY`]), since every batch holds one or more;
/// two that do not **agree** — the same `identity`, `kt` and `glob` — or do
/// not **link** — `σ.b = τ.a`, `σ`'s end state `τ`'s start state, `σ.w_b =
/// τ.w_a` — as `Statement` ([`closing::AGREE`], [`closing::LINK`]); and a
/// string's digest both carry as `MemoryArgument` ([`closing::TWICE`]).
/// Their merge is the segment of `[σ.a, τ.b)`: `σ`'s start state and cursor,
/// `τ`'s end ones, the products multiplied, each string's digest from the
/// one that carries it. Merging is associative, so a block's segments merged
/// in order, grouped any way, are one segment.
#[doc(hidden)]
pub fn merge_segments(sigma: &Segment, tau: &Segment) -> Result<Segment, VerifyError> {
    if sigma.a >= sigma.b || tau.a >= tau.b {
        return Err(closing::EMPTY);
    }
    if sigma.identity != tau.identity || sigma.kt != tau.kt || sigma.glob != tau.glob {
        return Err(closing::AGREE);
    }
    if sigma.b != tau.a || sigma.g_b != tau.g_a || sigma.w_b != tau.w_a {
        return Err(closing::LINK);
    }
    if (sigma.input.is_some() && tau.input.is_some())
        || (sigma.output.is_some() && tau.output.is_some())
    {
        return Err(closing::TWICE);
    }
    Ok(Segment {
        identity: sigma.identity,
        kt: sigma.kt,
        glob: sigma.glob,
        a: sigma.a,
        b: tau.b,
        g_a: sigma.g_a,
        g_b: tau.g_b,
        w_a: sigma.w_a,
        w_b: tau.w_b,
        read: sigma.read * tau.read,
        write: sigma.write * tau.write,
        input: sigma.input.or(tau.input),
        output: sigma.output.or(tau.output),
    })
}

impl ClosingInputs {
    /// A statement's closing inputs: its header and `z_n`, the window id of
    /// its last `ZERO_WINDOWS` position — its list's last, the family's
    /// positions in index order — or 0 where it has none.
    pub fn of(public: &PublicInputs) -> ClosingInputs {
        ClosingInputs {
            input: public.input.clone(),
            output: public.output.clone(),
            exit_status: public.exit_status,
            shard_counts: public.shard_counts.clone(),
            boundary: public.boundary,
            last_zero_window: public.windows.last().copied().unwrap_or(0),
        }
    }

    /// The block's `io`, `io_digest(input, output)` (`docs/spec/proof.md`
    /// §2): its claim's, and what G6 absorbs.
    pub fn io(&self) -> Digest {
        io_digest(&self.input, &self.output)
    }

    /// The wire form, in §9's encoding: `input` and `output` as byte
    /// strings, `exit_status`, `shard_counts` as a list, the boundary as
    /// `PublicInputs` writes it, then `z_n`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.bytes(&self.input);
        w.bytes(&self.output);
        w.u32(self.exit_status);
        w.u32s(&self.shard_counts);
        write_finals(&mut w, &self.boundary);
        w.u32(self.last_zero_window);
        w.bytes
    }

    /// Decode, refusing anything [`ClosingInputs::to_bytes`] would not
    /// write, and a boundary `PublicInputs::from_bytes` refuses.
    pub fn from_bytes(bytes: &[u8]) -> Result<ClosingInputs, &'static str> {
        let mut r = Reader::new(bytes);
        let input = r.bytes()?.to_vec();
        let output = r.bytes()?.to_vec();
        let exit_status = r.u32()?;
        let shard_counts = r.u32s()?;
        let boundary = read_finals(&mut r)?;
        let last_zero_window = r.u32()?;
        r.finish()?;
        Ok(ClosingInputs {
            input,
            output,
            exit_status,
            shard_counts,
            boundary,
            last_zero_window,
        })
    }
}

/// Internal, not an acceptance: `pub` for `recursion`'s join.
///
/// Close a block from its `segments`, in order, under `vk`, in a node
/// admitting `admitted` (`docs/spec/proof.md` §10.3): the segments merged in
/// order ([`merge_segments`], refusing as it does, none at all as
/// [`closing::RANGE`]), then the merge held to the block's closing inputs,
/// refusing with the first check that fails, in order:
///
/// - **C1**, as B2: the exit status 0 (`NonzeroExit`); one count per config
///   family and the key's circuits its config's; of step 2, the counts'
///   window rules ([`crate::check_window_counts`]) and the strings within
///   their windows; of step 3, the counts' total below `2^32` and the rows at
///   most `2^32`; the identity recomputed from the key (`docs/spec/program.md`
///   §8), which must be `vk.identity` ([`closing::KEY_IDENTITY`]), and not
///   one of `admitted` ([`closing::ADMITTED`]); `kt` the key's root; and
///   G1–G6 at layer 0, G6 over the block's `io`;
/// - **C2**, `Statement`: the merge's `identity` and `kt` are C1's
///   ([`closing::IDENTITY`], [`closing::KT`]);
/// - **C3**, `Statement`: it is `[0, n)` ([`closing::RANGE`]); its start
///   state is C1's after G6 ([`closing::START`]) and its start cursor the
///   zero one ([`closing::ZERO_CURSOR`]); its end cursor seals the counts by
///   family id with `z_n` ([`closing::END_CURSOR`]); and G7 from its end
///   state, over the boundary, then G8–G9 give its `glob`
///   ([`closing::GLOB`]);
/// - **C4**, `MemoryArgument`: it carries both strings' digests
///   ([`closing::INPUT`], [`closing::OUTPUT`]), and `io` is their
///   `io_digest` ([`closing::IO`]);
/// - **C5**, `MemoryArgument`: step 10b over its products, the boundary's
///   range and `v_10 = 0` as [`crate::verify_global_memory`] refuses them,
///   then [`closing::UNRECONCILED`].
///
/// Accepted, the answer is the block claim `(identity, io)` and the
/// **record's digest**, the global state digest of the merge's `glob`, which
/// binds every position's G6a messages, the header and the boundary
/// (`docs/spec/proof.md` §2): a caller that holds a statement compares it
/// with `derive_global_phase`'s to know the reconstructed record is its own.
/// Closing reads no proof and no position: what each segment states, that its
/// batch's shards and opening passed under its `glob`, is the node's that
/// listed it (natively, the tests' `segment_of_batch`), and its batch's
/// setup claim is the caller's to merge or check. So a block cut into
/// batches, each batch's segment made, the segments closed and every batch's
/// setup claim held, is accepted exactly when `verify_block` accepts the
/// block of that header with the reconstructed positions (§10.3), but at the
/// cut, which `verify_block` alone holds to the runs of `K`.
///
/// `vk` has passed its load; nothing `admitted`, `inputs` or `segments`
/// carries makes this panic.
#[doc(hidden)]
pub fn close_segments(
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    inputs: &ClosingInputs,
    segments: &[Segment],
) -> Result<(BlockClaim, Fp2), VerifyError> {
    // The segments merged in order, into the one segment C1 to C5 read.
    let (first, rest) = segments.split_first().ok_or(closing::RANGE)?;
    if first.a >= first.b {
        return Err(closing::EMPTY);
    }
    let sigma = rest
        .iter()
        .try_fold(first.clone(), |sigma, tau| merge_segments(&sigma, tau))?;

    // C1. The header's checks at an app's layer; the identity a node
    //     recomputes, which G5 absorbs and the node must not admit; the key
    //     root; and G1–G6.
    let (identity, kt, g_0, n) = header(admitted, vk, inputs)?;
    let io = inputs.io();

    // C2. The merge is this key's.
    if sigma.identity != identity {
        return Err(closing::IDENTITY);
    }
    if sigma.kt != kt {
        return Err(closing::KT);
    }

    // C3. Both ends: the merge covers `[0, n)`, starts where G6 left the
    //     sponge with the zero cursor, ends with the counts and a last id,
    //     and its end state's G7–G9 draw its `glob`.
    if sigma.a != 0 || u64::from(sigma.b) != n {
        return Err(closing::RANGE);
    }
    if sigma.g_a != g_0 {
        return Err(closing::START);
    }
    if sigma.w_a != Cursor::ZERO.seal() {
        return Err(closing::ZERO_CURSOR);
    }
    let mut end = Cursor {
        last_zero: inputs.last_zero_window,
        ..Cursor::ZERO
    };
    for ((f, _), c) in vk.config.families.iter().zip(&inputs.shard_counts) {
        end.counts[*f as usize] = *c;
    }
    if sigma.w_b != end.seal() {
        return Err(closing::END_CURSOR);
    }
    let t = resume(&sigma.g_b).ok_or(closing::GLOB)?;
    let tail = global_tail(t, &inputs.boundary);
    let glob = GlobalChallenges {
        memory: tail.memory,
        digest: tail.digest,
    };
    if sigma.glob != glob {
        return Err(closing::GLOB);
    }

    // C4. Both strings' digests, and `io` theirs.
    let d_in = sigma.input.ok_or(closing::INPUT)?;
    let d_out = sigma.output.ok_or(closing::OUTPUT)?;
    if io_digest_of(&d_in, &d_out) != io {
        return Err(closing::IO);
    }

    // C5. Step 10b over the merge's products.
    memory_half(
        vk,
        &glob,
        (&inputs.boundary, inputs.exit_status),
        [&[sigma.read], &[sigma.write]],
        closing::UNRECONCILED,
    )?;

    Ok((BlockClaim { identity, io }, glob.digest))
}

/// C1 (`docs/spec/proof.md` §10.3) over a block's closing inputs: steps 0
/// and 1, of step 2 what the counts decide and the strings' ceiling, of step
/// 3 the counts' total and the rows, the identity recomputed and not
/// admitted, the key root, and G1–G6 at layer 0. Answers with the identity,
/// `kt`, the global state after G6 and the counts' total `n`.
fn header(
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    inputs: &ClosingInputs,
) -> Result<(ProgramIdentity, Digest, GlobalSponge, u64), VerifyError> {
    // 0. A run that exits 0, refused first whatever else is wrong.
    if inputs.exit_status != 0 {
        return Err(VerifyError::NonzeroExit {
            status: inputs.exit_status,
        });
    }
    let statement = VerifyError::Statement;
    let config = &vk.config;

    // 1. The header is one the key describes.
    if inputs.shard_counts.len() != config.families.len() {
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

    // 2. The window rules the counts decide, and the strings' ceiling.
    check_window_counts(config, &inputs.shard_counts).map_err(statement)?;
    let payload = guest_memory::PUBLIC_PAYLOAD_BYTES as usize;
    if inputs.input.len() > payload {
        return Err(statement("the public input is longer than its window"));
    }
    if inputs.output.len() > payload {
        return Err(statement("the public output is longer than its window"));
    }

    // 3. The counts' total below `2^32`, and at most `2^32` rows.
    let n: u64 = inputs.shard_counts.iter().map(|c| u64::from(*c)).sum();
    if n >= 1 << 32 {
        return Err(statement("the statement has 2^32 positions or more"));
    }
    check_statement_rows(config, &inputs.shard_counts).map_err(statement)?;

    // The identity, the node's way, and admission.
    let identity = identity_digest(
        family::CODE_VERSION,
        config,
        vk.entry_pc,
        &vk.setup_commitments,
        &vk.circuits,
    );
    if identity != vk.identity {
        return Err(closing::KEY_IDENTITY);
    }
    if admitted.contains(&identity) {
        return Err(closing::ADMITTED);
    }

    // G1–G6 at layer 0, an app's.
    let t = global_head(config, identity, &inputs.shard_counts, &inputs.io(), 0);
    Ok((identity, key_root(vk), GlobalSponge::of(&t.snapshot()), n))
}

/// Merging's and closing's own refusals (`docs/spec/proof.md` §10.3), which
/// `merge_segments` and `close_segments` answer; C1's statement checks
/// are `derive_global_phase`'s, and C5's range and exit checks
/// [`crate::verify_global_memory`]'s. A node's `ADMIT`, its merge sink and
/// its `CLOSE` make the same checks (`docs/spec/recursion.md` §4.2–§4.4),
/// and name these classes.
pub mod closing {
    use crate::types::VerifyError;

    /// A segment of no position: every batch holds one or more.
    pub const EMPTY: VerifyError = VerifyError::Statement("a segment holds no position");
    /// Two segments that do not agree on `identity`, `kt` and `glob`.
    pub const AGREE: VerifyError =
        VerifyError::Statement("two segments do not agree on their key and challenges");
    /// Two segments that do not link: the first's end is not the second's
    /// start, in position, global state or cursor.
    pub const LINK: VerifyError = VerifyError::Statement("two segments do not link, end to start");
    /// A string's digest carried by both of two segments.
    pub const TWICE: VerifyError =
        VerifyError::MemoryArgument("two segments carry one string's digest");
    /// C1: the key's identity is not the digest of its own contents, so G5
    /// absorbs another than the one recomputed.
    pub const KEY_IDENTITY: VerifyError = VerifyError::Statement(
        "the identity is not the digest of the key's config, entry pc, setup and circuits",
    );
    /// C1: the block's identity is one the closing node admits, and no
    /// recursion program is accepted at layer 0 (`docs/spec/recursion.md`
    /// §1.4).
    pub const ADMITTED: VerifyError = VerifyError::Statement("the identity is an admitted one");
    /// C2: a segment of another program.
    pub const IDENTITY: VerifyError =
        VerifyError::Statement("the segment's identity is not the key's");
    /// C2: a segment under another key root.
    pub const KT: VerifyError = VerifyError::Statement("the segment's key root is not the key's");
    /// C3: the segments do not run from 0 to the counts' total, or there are
    /// none.
    pub const RANGE: VerifyError =
        VerifyError::Statement("the segments do not run from 0 to the statement's shard count");
    /// C3: the merge does not start where G6 leaves the global sponge.
    pub const START: VerifyError =
        VerifyError::Statement("the segments do not start at the statement's global state");
    /// C3: the merge does not start at the zero cursor.
    pub const ZERO_CURSOR: VerifyError =
        VerifyError::Statement("the segments do not start at the zero cursor");
    /// C3: the merge's end cursor is not the counts by family id with the
    /// block's last zero-window id.
    pub const END_CURSOR: VerifyError =
        VerifyError::Statement("the segments do not end at the statement's counts");
    /// C3: G7–G9 from the merge's end state do not draw its challenges.
    pub const GLOB: VerifyError =
        VerifyError::Statement("the segments' challenges are not the statement's");
    /// C4: no segment carries the input's digest.
    pub const INPUT: VerifyError =
        VerifyError::MemoryArgument("the segments do not carry the input's digest");
    /// C4: no segment carries the output's digest.
    pub const OUTPUT: VerifyError =
        VerifyError::MemoryArgument("the segments do not carry the output's digest");
    /// C4: the strings' digests carried are not the block's `io`'s.
    pub const IO: VerifyError =
        VerifyError::MemoryArgument("the strings' digests are not the statement's io");
    /// C5: the merge's products do not reconcile against the boundary.
    pub const UNRECONCILED: VerifyError =
        VerifyError::MemoryArgument("the segments' products do not reconcile");
}

// ---------------------------------------------------------------------------
// Wire forms, `docs/spec/proof.md` §10.5
// ---------------------------------------------------------------------------

fn write_digest(w: &mut Writer, d: &Digest) {
    for lane in d {
        w.fp(*lane);
    }
}

fn read_digest(r: &mut Reader) -> Read<Digest> {
    let mut d = ZERO_DIGEST;
    for lane in d.iter_mut() {
        *lane = r.fp()?;
    }
    Ok(d)
}

/// An optional digest: a presence byte, then the digest if it is 1.
fn read_string(r: &mut Reader) -> Read<Option<Digest>> {
    Ok(match r.flag()? {
        true => Some(read_digest(r)?),
        false => None,
    })
}

fn write_sponge(w: &mut Writer, g: &GlobalSponge) {
    for lane in g.lanes {
        w.fp(lane);
    }
    w.u32(g.at);
}

/// A global state: its 16 lanes, then its absorb position, at most 8.
fn read_sponge(r: &mut Reader) -> Read<GlobalSponge> {
    let mut lanes = [Fp::ZERO; WIDTH];
    for lane in lanes.iter_mut() {
        *lane = r.fp()?;
    }
    let at = r.u32()?;
    if at > 8 {
        return Err("a segment's absorb position is above 8");
    }
    Ok(GlobalSponge { lanes, at })
}

fn read_claim(r: &mut Reader) -> Read<BlockClaim> {
    Ok(BlockClaim {
        identity: ProgramIdentity(read_digest(r)?),
        io: read_digest(r)?,
    })
}

impl NodeInput {
    /// The wire form: `layer`, then [`FAM_MAX`] identities, zero past
    /// `count`, then `count`, [`NODE_INPUT_BYTES`] whatever the count. Behind
    /// the window's length word every identity's lanes lie on lane
    /// boundaries, `(length, layer)` and `(count, 0)` the lanes around them
    /// (`docs/spec/recursion.md` §1.1), so that `START` loads each as one
    /// canonical lane. More than `FAM_MAX` identities is a caller error and
    /// panics: no fixed form holds them.
    pub fn to_bytes(&self) -> Vec<u8> {
        assert!(
            self.admitted.len() <= FAM_MAX,
            "a node input holds at most FAM_MAX identities"
        );
        let mut w = Writer::new();
        w.u32(self.layer);
        for slot in 0..FAM_MAX {
            write_digest(
                &mut w,
                &self.admitted.get(slot).map_or(ZERO_DIGEST, |id| id.0),
            );
        }
        w.count(self.admitted.len());
        w.bytes
    }

    /// Decode, refusing what §9's decoders refuse — a byte short or long, a
    /// lane at or above `p` — and a `layer` outside `[1, 255]`, a `count`
    /// outside `[1, 16]` and a nonzero identity past `count`
    /// (`docs/spec/proof.md` §10.5): what `START` asserts of its window.
    pub fn from_bytes(bytes: &[u8]) -> Result<NodeInput, &'static str> {
        let mut r = Reader::new(bytes);
        let layer = r.u32()?;
        if !is_node_layer(layer) {
            return Err("a node's layer is not from 1 to 255");
        }
        let mut admitted = Vec::with_capacity(FAM_MAX);
        for _ in 0..FAM_MAX {
            admitted.push(ProgramIdentity(read_digest(&mut r)?));
        }
        let count = r.u32()? as usize;
        if !(1..=FAM_MAX).contains(&count) {
            return Err("a node's count is not from 1 to 16");
        }
        r.finish()?;
        if admitted[count..].iter().any(|id| id.0 != ZERO_DIGEST) {
            return Err("an identity past a node's count is not zero");
        }
        admitted.truncate(count);
        Ok(NodeInput { layer, admitted })
    }

    /// Its admitted digest, [`fam_digest`] of its list.
    pub fn fam(&self) -> Digest {
        fam_digest(&self.admitted)
    }
}

impl NodeJournal {
    /// The wire form: `layer`, `fam`, the setup claim's `rho` and `s`,
    /// `nblocks`, `nsegs`, `h_start`, `h_end`, `segs`,
    /// [`NODE_JOURNAL_BYTES`]. Behind the window's length word,
    /// `(length, layer)` and `(nblocks, nsegs)` are lanes and every other
    /// field's lanes lie on lane boundaries (`docs/spec/recursion.md` §1.2),
    /// so that `FINISH` stores the window's first 80 lanes, each canonical.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.u32(self.layer);
        write_digest(&mut w, &self.fam);
        for v in &self.setup.rho {
            w.fp2(*v);
        }
        w.fp2(self.setup.s);
        w.u32(self.nblocks);
        w.u32(self.nsegs);
        write_digest(&mut w, &self.h_start);
        write_digest(&mut w, &self.h_end);
        write_digest(&mut w, &self.segs);
        w.bytes
    }

    /// Decode, refusing what §9's decoders refuse, a `layer` outside
    /// `[1, 255]` and more than [`MAX_OPEN_SEGMENTS`] open segments
    /// (`docs/spec/proof.md` §10.5).
    pub fn from_bytes(bytes: &[u8]) -> Result<NodeJournal, &'static str> {
        let mut r = Reader::new(bytes);
        let layer = r.u32()?;
        if !is_node_layer(layer) {
            return Err("a node's layer is not from 1 to 255");
        }
        let fam = read_digest(&mut r)?;
        let mut rho = [Fp2::ZERO; SETUP_VARS];
        for v in rho.iter_mut() {
            *v = r.fp2()?;
        }
        let s = r.fp2()?;
        let nblocks = r.u32()?;
        let nsegs = r.u32()?;
        if nsegs > MAX_OPEN_SEGMENTS {
            return Err("a journal lists more than two open segments");
        }
        let h_start = read_digest(&mut r)?;
        let h_end = read_digest(&mut r)?;
        let segs = read_digest(&mut r)?;
        r.finish()?;
        Ok(NodeJournal {
            layer,
            fam,
            setup: SetupClaim { rho, s },
            nblocks,
            nsegs,
            h_start,
            h_end,
            segs,
        })
    }
}

/// A segment's wire form: `identity`, `kt`, `glob` as six `Fp2`s, `a`, `b`,
/// `g_a` and `at_a`, `g_b` and `at_b`, `w_a`, `w_b`, `read`, `write`, then
/// `input` and `output`, each a presence byte and the digest if present:
/// 658 to 786 bytes.
pub fn write_segment(w: &mut Writer, s: &Segment) {
    write_digest(w, &s.identity.0);
    write_digest(w, &s.kt);
    for v in s.glob.memory.iter().chain([&s.glob.digest]) {
        w.fp2(*v);
    }
    w.u32(s.a);
    w.u32(s.b);
    write_sponge(w, &s.g_a);
    write_sponge(w, &s.g_b);
    write_digest(w, &s.w_a);
    write_digest(w, &s.w_b);
    w.fp2(s.read);
    w.fp2(s.write);
    for string in [&s.input, &s.output] {
        w.flag(string.is_some());
        if let Some(d) = string {
            write_digest(w, d);
        }
    }
}

/// The inverse of [`write_segment`], refusing an absorb position above 8.
/// A segment's range, states and products are its merges' and its
/// closing's to check (`docs/spec/proof.md` §10.3), not its decoder's.
pub fn read_segment(r: &mut Reader) -> Read<Segment> {
    let identity = ProgramIdentity(read_digest(r)?);
    let kt = read_digest(r)?;
    let mut memory = [Fp2::ZERO; MEMORY_CHALLENGES];
    for v in memory.iter_mut() {
        *v = r.fp2()?;
    }
    let glob = GlobalChallenges {
        memory,
        digest: r.fp2()?,
    };
    let a = r.u32()?;
    let b = r.u32()?;
    let g_a = read_sponge(r)?;
    let g_b = read_sponge(r)?;
    let w_a = read_digest(r)?;
    let w_b = read_digest(r)?;
    let read = r.fp2()?;
    let write = r.fp2()?;
    let input = read_string(r)?;
    let output = read_string(r)?;
    Ok(Segment {
        identity,
        kt,
        glob,
        a,
        b,
        g_a,
        g_b,
        w_a,
        w_b,
        read,
        write,
        input,
        output,
    })
}

impl Segment {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_segment(&mut w, self);
        w.bytes
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Segment, &'static str> {
        let mut r = Reader::new(bytes);
        let segment = read_segment(&mut r)?;
        r.finish()?;
        Ok(segment)
    }
}

/// A list of block claims, `list<(identity Fp[8], io Fp[8])>`: a final
/// proof's `.claims` (`docs/spec/proof.md` §10.4), its count a `u32` and then
/// [`CLAIM_BYTES`] a claim. A writer or reader of many claims streams the
/// same bytes a claim at a time ([`BlockClaim::to_bytes`],
/// [`BlockClaim::from_bytes`]); these hold the list whole.
pub fn write_claims(w: &mut Writer, claims: &[BlockClaim]) {
    w.count(claims.len());
    for c in claims {
        write_digest(w, &c.identity.0);
        write_digest(w, &c.io);
    }
}

/// The inverse of [`write_claims`].
pub fn read_claims(r: &mut Reader) -> Read<Vec<BlockClaim>> {
    let n = r.count(CLAIM_BYTES)?;
    (0..n).map(|_| read_claim(r)).collect()
}

impl NodeLists {
    /// The wire form: `segments`, a list.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.segments.len());
        for s in &self.segments {
            write_segment(&mut w, s);
        }
        w.bytes
    }

    /// Decode, refusing more than [`MAX_OPEN_SEGMENTS`] segments. The list
    /// is held to a journal's count and chain by [`NodeLists::held_to`],
    /// not here.
    pub fn from_bytes(bytes: &[u8]) -> Result<NodeLists, &'static str> {
        let mut r = Reader::new(bytes);
        let n = r.count(SEGMENT_MIN_BYTES)?;
        if n > MAX_OPEN_SEGMENTS as usize {
            return Err("a node lists more than two open segments");
        }
        let segments = (0..n)
            .map(|_| read_segment(&mut r))
            .collect::<Read<Vec<_>>>()?;
        r.finish()?;
        Ok(NodeLists { segments })
    }

    /// Hold the list to `journal`: as many segments as its `nsegs`, and their
    /// chain its `segs`, each refused as `Statement`.
    pub fn held_to(&self, journal: &NodeJournal) -> Result<(), VerifyError> {
        if self.segments.len() as u64 != u64::from(journal.nsegs) {
            return Err(VerifyError::Statement(
                "the open segments are not as many as the journal's",
            ));
        }
        if segments_chain(&self.segments) != journal.segs {
            return Err(VerifyError::Statement(
                "the open segments are not the journal's chain",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    //! [`segment_of_batch`] over a real opening of one batch, on the suites'
    //! synthetic key and statement (`tests/common`): the function is
    //! test-only, so its test is here.

    use super::*;
    use alloc::vec;

    use constraints::{family_circuit, FamilyCircuit};
    use gkr_verify::{boundary_factors, GkrProof};
    use pcs::sample::setup_prefix;
    use pcs::{commit, open, setup_need, Schedule, ShardOpener, Source, GROUPING};
    use pcs_verify::Setup;
    use poly::{MultilinearPoly, PolyBacking};
    use transcript::string_digest;

    use crate::block::OpeningBatch;
    use crate::reduce::{
        check_setup_claim, derive_global_phase, verify_global_memory_roots, verify_opening_batch,
        ColumnClaims,
    };
    use crate::statement::{batch_transcript, global_commit_bounded, memory_slots};
    use crate::types::ShardProof;

    const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
    const INIT: u32 = family::INIT_TEARDOWN;
    const PIN: u32 = family::PUBLIC_INPUT;
    const POUT: u32 = family::PUBLIC_OUTPUT;
    const PUB_VARS: u32 = family::PUBLIC_WINDOW_HEIGHT.trailing_zeros();

    /// A commitment of group `g` — 0, 1, 2 for `M`, `W`, `S` — of `circuit`'s
    /// columns' shape, every lane zero.
    fn zeros(circuit: &FamilyCircuit, g: usize) -> Commitment {
        let columns = committed_groups(&circuit.artifact)[g];
        let (slices, len) = opening_shape(&circuit.artifact).commitment_shape(columns);
        Commitment(vec![vec![Fp::ZERO; len]; slices])
    }

    /// The suites' key, its circuits the registry's at the config's heights,
    /// with `prefix` as its setup, which its identity does not digest.
    fn key(prefix: &[Fp]) -> VerifyingKey {
        let config = VmConfig {
            families: vec![
                (ADD, 1 << 20),
                (INIT, 1 << 16),
                (family::ZERO_WINDOWS, 1 << 16),
                (PIN, family::PUBLIC_WINDOW_HEIGHT),
                (POUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::ADVICE_WINDOWS, 1 << 16),
            ],
            bytecode_size_words: 1 << 20,
        };
        let circuits: Vec<_> = config
            .families
            .iter()
            .map(|(f, h)| family_circuit(*f, h.trailing_zeros()).unwrap())
            .collect();
        let setup_commitments: Vec<Commitment> = circuits.iter().map(|c| zeros(c, 2)).collect();
        let entry_pc = 0x1_0000;
        VerifyingKey {
            code_version: family::CODE_VERSION,
            entry_pc,
            identity: identity_digest(
                family::CODE_VERSION,
                &config,
                entry_pc,
                &setup_commitments,
                &circuits,
            ),
            config,
            setup_commitments,
            circuits,
            pcs: Setup(prefix.into()),
        }
    }

    /// The suites' statement, its output four bytes and its input window's
    /// memory commitment `input`: an init shard, an add/sub shard and the two
    /// public windows, in that order, the run exiting 0.
    fn statement(input: Commitment) -> PublicInputs {
        let mut boundary = BoundaryFinals {
            reg_ts: [0; 32],
            pc_ts: 4 * 30,
            reg_values: [0; 31],
        };
        boundary.reg_ts[10] = 4 * 30 + 3;
        let memory = |f: u32, vars: u32| zeros(&family_circuit(f, vars).unwrap(), 0);
        PublicInputs {
            input: vec![1, 2, 3],
            output: vec![7, 7, 7, 1],
            exit_status: 0,
            shard_counts: vec![1, 1, 0, 1, 1, 0],
            order: vec![INIT, ADD, PIN, POUT],
            windows: vec![],
            boundary,
            memory_commitments: vec![
                memory(INIT, 16),
                memory(ADD, 20),
                input,
                memory(POUT, PUB_VARS),
            ],
        }
    }

    /// Roots `[2i + 1, 2i + 2]` at position `i`, the last one's write root set
    /// so that they reconcile under `vk` (`docs/spec/memory.md` §4.2).
    fn reconciled(vk: &VerifyingKey, public: &PublicInputs) -> Vec<[Fp2; 2]> {
        let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
        let n = public.order.len();
        let mut roots: Vec<[Fp2; 2]> = (0..n as u64)
            .map(|i| {
                [
                    Fp::from_u64(2 * i + 1).into(),
                    Fp::from_u64(2 * i + 2).into(),
                ]
            })
            .collect();
        let (w_b, r_b) =
            boundary_factors(&memory_slots(&glob.memory), vk.entry_pc, &public.boundary);
        let read = roots.iter().fold(r_b, |p, r| p * r[0]);
        let write = roots[..n - 1].iter().fold(w_b, |p, r| p * r[1]);
        roots[n - 1][1] = read * write.inverse().expect("a nonzero product");
        assert_eq!(
            verify_global_memory_roots(vk, &glob, public, &roots),
            Ok(())
        );
        roots
    }

    /// The boundary states at every position and at the end: the prover's one
    /// pass at `K` = 1.
    fn states(vk: &VerifyingKey, public: &PublicInputs) -> Vec<BoundaryState> {
        let (_, b) = global_commit_bounded(vk, public, 0, 1);
        b.starts.into_iter().chain([b.end]).collect()
    }

    /// The segment of `[a, b)` as an honest leaf lists it
    /// (`docs/spec/proof.md` §10.2): walked from the one pass's boundary state
    /// at `a`, which it meets at `b`.
    fn walked(
        vk: &VerifyingKey,
        public: &PublicInputs,
        roots: &[[Fp2; 2]],
        [a, b]: [u32; 2],
    ) -> Segment {
        let states = states(vk, public);
        let start = &states[a as usize];
        let end = walk_positions(&vk.config, public, start, b).expect("a state in the rate");
        assert_eq!(end, states[b as usize], "the walk meets the pass at {b}");
        let range = a as usize..b as usize;
        let holds = |f: u32| public.order[range.clone()].contains(&f);
        Segment {
            identity: vk.identity,
            kt: key_root(vk),
            glob: derive_global_phase(vk, public, 0).expect("the statement is the key's"),
            a,
            b,
            g_a: start.global,
            g_b: end.global,
            w_a: start.seal,
            w_b: end.seal,
            read: roots[range.clone()].iter().fold(Fp2::ONE, |p, r| p * r[0]),
            write: roots[range.clone()].iter().fold(Fp2::ONE, |p, r| p * r[1]),
            input: holds(PIN).then(|| string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
            output: holds(POUT).then(|| string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
        }
    }

    /// **`segment_of_batch` is step 11 and then the batch's walked segment**
    /// (`docs/spec/proof.md` §10.2). The statement's input window, position 2,
    /// gets three `M` columns of `2^12` random entries, committed over the
    /// setup prefix its batch reads, and the statement is reconciled; the
    /// batch `[2, 3)` is opened by `pcs` in the batch transcript. From the one
    /// pass's boundary state at 2, its segment is the walked one, its products
    /// its proof's roots, the input's digest and no output's, and its claim the
    /// one `verify_opening_batch` returns, which step 12 holds. With the
    /// segments of `[0, 2)` and `[3, 4)` it closes the block.
    ///
    /// Its refusals: step 11's — the merge's `s*` moved, the batch moved to
    /// `[3, 4)` — then a boundary state at another position, a cursor not its
    /// seal's, and a proof short of its roots, `Malformed`.
    #[test]
    fn segment_of_batch_is_step_11_then_the_batch_s_walked_segment() {
        let mut rng = test_support::Rng::new(0xc105e);
        let mut fp2 = || Fp2 {
            c0: Fp::from_u64(rng.next_u64()),
            c1: Fp::from_u64(rng.next_u64()),
        };
        let position = 2;
        let (start, end) = (position as u32, position as u32 + 1);
        let artifact = family_circuit(PIN, PUB_VARS)
            .expect("the public input circuit")
            .artifact;
        let shape = opening_shape(&artifact);
        let root = shape.root().expect("a root level");
        let schedule =
            Schedule::new(core::slice::from_ref(&shape), GROUPING).expect("a batch of one plans");
        let prefix = setup_prefix(setup_need(&schedule));
        let vk = key(&prefix);

        let n = shape.num_vars;
        let columns: Vec<MultilinearPoly> = (0..shape.columns[0])
            .map(|_| {
                let entries = (0..1usize << n).map(|_| fp2().c0).collect();
                MultilinearPoly::new(PolyBacking::Fp(entries))
            })
            .collect();
        let refs: Vec<&MultilinearPoly> = columns.iter().collect();
        let opener = commit(&prefix, &root, &Source::Columns(&refs));
        let public = &statement(opener.commitment.clone());
        let roots = reconciled(&vk, public);
        let global = derive_global_phase(&vk, public, 0).expect("the statement is the key's");
        let states = states(&vk, public);
        let state = states[position];

        let point: Vec<Fp2> = (0..n).map(|_| fp2()).collect();
        let values: Vec<Fp2> = columns.iter().map(|c| c.evaluate(&point)).collect();
        let digest: Digest = core::array::from_fn(|i| Fp::from_u64(0xc105e + i as u64));
        let claims = ColumnClaims {
            position,
            digest,
            point: point.clone(),
            values: values.clone(),
        };
        let proof = ShardProof {
            family: PIN,
            shard_index: 0,
            global_digest: global.digest,
            witness_commitment: Commitment(vec![]),
            outputs: roots[position].to_vec(),
            gkr: GkrProof { layers: vec![] },
        };
        let mut t = batch_transcript(global.digest, start, end, &[digest]);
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
            opening,
        };
        let shards = core::slice::from_ref(&proof);
        let local = core::slice::from_ref(&claims);

        let (segment, setup) =
            segment_of_batch(&vk, &global, public, shards, local, &batch, &state)
                .unwrap_or_else(|e| panic!("the batch's segment: {e}"));
        assert_eq!(
            verify_opening_batch(&vk, &global, public, shards, local, &batch),
            Ok(setup),
            "the claim is step 11's"
        );
        assert_eq!(check_setup_claim(&vk, &setup), Ok(()));
        assert_eq!(segment, walked(&vk, public, &roots, [start, end]));
        assert_eq!([segment.read, segment.write], roots[position]);
        assert_eq!(
            (segment.input, segment.output),
            (
                Some(string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
                None
            )
        );
        assert_eq!(
            (segment.identity, segment.kt, segment.glob),
            (vk.identity, key_root(&vk), global)
        );

        let all = [
            walked(&vk, public, &roots, [0, 2]),
            segment,
            walked(&vk, public, &roots, [3, 4]),
        ];
        let claim = BlockClaim {
            identity: vk.identity,
            io: io_digest(&public.input, &public.output),
        };
        assert_eq!(
            close_segments(&[], &vk, &ClosingInputs::of(public), &all),
            Ok((claim, global.digest))
        );

        let mut late = batch.clone();
        late.opening.terminal.merge.s += Fp2::ONE;
        assert_eq!(
            segment_of_batch(&vk, &global, public, shards, local, &late, &state),
            Err(VerifyError::Opening("the merge does not close"))
        );
        let moved = OpeningBatch {
            start: end,
            end: end + 1,
            opening: batch.opening.clone(),
        };
        assert_eq!(
            segment_of_batch(&vk, &global, public, shards, local, &moved, &state),
            Err(VerifyError::Statement(
                "an opening batch's claims are not its shards', in statement order"
            ))
        );
        let elsewhere = states[position + 1];
        assert_eq!(
            segment_of_batch(&vk, &global, public, shards, local, &batch, &elsewhere),
            Err(VerifyError::Statement(
                "the boundary state is not at the batch's first position"
            ))
        );
        let mut unsealed = state;
        unsealed.cursor.counts[INIT as usize] += 1;
        assert_eq!(
            segment_of_batch(&vk, &global, public, shards, local, &batch, &unsealed),
            Err(VerifyError::Statement(
                "the boundary state's cursor is not its seal's"
            ))
        );
        let rootless = ShardProof {
            outputs: vec![],
            ..proof.clone()
        };
        assert!(matches!(
            segment_of_batch(
                &vk,
                &global,
                public,
                core::slice::from_ref(&rootless),
                local,
                &batch,
                &state
            ),
            Err(VerifyError::Malformed(_))
        ));
    }
}
