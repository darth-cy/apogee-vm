//! A recursion node's formats and digests, `docs/spec/recursion.md` §1 and
//! §3.2, `docs/spec/proof.md` §10.
//!
//! A node reads a [`NodeInput`] and writes a [`NodeJournal`], both of fixed
//! size, and its block claims and open [`Segment`]s travel beside its proof
//! as [`NodeLists`], each list held to its count and chain in the journal.
//! Their wire forms are §9's encoding (`docs/spec/proof.md` §10.5), and every
//! decoder is total, as [`crate::wire`]'s are.
//!
//! Every digest here is `digest()` of a fresh sponge after one typed message
//! (`docs/spec/transcript.md` §3), under a tag of its own: the admitted
//! digest ([`fam_digest`]), a seal ([`seal`]), a link of the journal's chains
//! ([`blocks_link`], [`segment_link`]) or of a statement's record chain
//! ([`record_link`]), a commitment's digest and a public string's. They are
//! the native forms a node's programs are held to (`docs/spec/recursion.md`
//! §6.6), and what closing and the final verifier recompute
//! (`docs/spec/proof.md` §10.3, §10.4).

use alloc::vec::Vec;

use constants::recursion::{FAM_MAX, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};
use constants::{guest_memory, transcript_tags as tags, MAX_LAYER};
use field::{Fp, Fp2};
use pcs_verify::{Commitment, SetupClaim, SETUP_VARS};
use transcript::{Digest, Tag, Transcript};

use crate::reduce::GlobalChallenges;
use crate::statement::{
    absorb_commitment, shard_window, statement_shards, ProgramIdentity, MEMORY_CHALLENGES,
};
use crate::types::{PublicInputs, VerifyingKey};
use crate::wire::{Read, Reader, Writer};

/// The zero digest, 8 zero lanes: where every chain starts (`h_0`, `b_0`,
/// `g_0`), an identity slot past a node's `count`, and an absent string's
/// lanes in a segment.
pub const ZERO_DIGEST: Digest = [Fp::ZERO; 8];

const DIGEST_BYTES: usize = 64;
const EXT_BYTES: usize = 16;

// The fixed forms' sizes from their fields (`docs/spec/proof.md` §10.5), held
// to the numbers `constants::recursion` assigns them and to a public window's
// payload, which holds each. A setup claim is `SETUP_VARS` coordinates and its
// value, `SETUP_VARS` being the setup prefix's variables (`docs/spec/pcs.md`
// §7.3).
const _: () = assert!(4 + 4 + FAM_MAX * DIGEST_BYTES == NODE_INPUT_BYTES);
const _: () = assert!(
    DIGEST_BYTES + 4 + (SETUP_VARS + 1) * EXT_BYTES + 2 * (4 + DIGEST_BYTES) == NODE_JOURNAL_BYTES
);
const _: () = assert!(NODE_INPUT_BYTES <= guest_memory::PUBLIC_PAYLOAD_BYTES as usize);
const _: () = assert!(NODE_JOURNAL_BYTES <= guest_memory::PUBLIC_PAYLOAD_BYTES as usize);

/// A segment's least bytes on the wire, both its strings absent.
const SEGMENT_MIN_BYTES: usize = DIGEST_BYTES
    + (MEMORY_CHALLENGES + 1) * EXT_BYTES
    + 4
    + 4
    + 2 * DIGEST_BYTES
    + 2 * EXT_BYTES
    + 2;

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

/// A node's journal, `docs/spec/recursion.md` §1.2: 572 bytes whatever the
/// node verified, because a fixed `FINISH` writes it. Its lists travel beside
/// the proof ([`NodeLists`]), each held to its count and chain here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeJournal {
    /// The admitted digest of the node's public input ([`fam_digest`]).
    pub fam: Digest,
    /// `ℓ`, as in the node's public input.
    pub layer: u32,
    /// The node's setup claim `S̃(ρ) = s`, into which every opening below it
    /// merged its own (`docs/spec/recursion.md` §4.5): what the final
    /// verifier holds to the key's setup (`docs/spec/proof.md` §10.4, F5).
    pub setup: SetupClaim,
    /// The block claims' count.
    pub nblocks: u32,
    /// Their chain, [`blocks_chain`].
    pub blocks: Digest,
    /// The open segments' count.
    pub nsegs: u32,
    /// Their chain, [`segments_chain`].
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
/// `[a, b)` of a block establishes, against the key of `identity` and under
/// `glob`, which the segment states and closing checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub identity: ProgramIdentity,
    /// The five memory challenges and the global state digest the batch was
    /// verified under (`docs/spec/proof.md` §2, G8–G9).
    pub glob: GlobalChallenges,
    pub a: u32,
    pub b: u32,
    /// The record chain at `a` and at `b` ([`record_chain`]).
    pub chain_a: Digest,
    pub chain_b: Digest,
    /// The products of the range's read roots and of its write roots.
    pub read: Fp2,
    pub write: Fp2,
    /// The input's [`string_digest`], present exactly when the range holds
    /// the `PUBLIC_INPUT` shard.
    pub input: Option<Digest>,
    /// The output's, present exactly when it holds the `PUBLIC_OUTPUT` shard.
    pub output: Option<Digest>,
}

/// The lists beside a node's proof, `docs/spec/proof.md` §10.5: its block
/// claims and its open segments, in item order. Neither is complete before
/// closing (`docs/spec/recursion.md` §1.3).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeLists {
    pub claims: Vec<BlockClaim>,
    pub segments: Vec<Segment>,
}

/// Statement position `i`'s record, `docs/spec/proof.md` §10.1: 25 lanes,
/// everything the closing of a block reads of the position, so that a chain of
/// records ending at the statement's `h_n` covers each position once, in
/// order, with its family, height, index and window, its commitments and its
/// roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    /// `i`.
    pub position: u32,
    pub family: u32,
    /// `log2` of the family's height.
    pub trace_vars: u32,
    /// The shard's index in its family.
    pub index: u32,
    /// `shard_window(family, index, windows, trace_vars)` for a window
    /// family, else 0.
    pub window: u32,
    /// `d_M`: the digest of the position's memory commitment, the
    /// statement's.
    pub d_m: Digest,
    /// `d_S`: the digest of its family's setup commitment, the key's.
    pub d_s: Digest,
    /// `[read_root, write_root]`, the statement's.
    pub roots: [Fp2; 2],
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

impl BlockClaim {
    /// Its lanes as a chain's entry: the identity's 8, then `io`'s.
    pub fn lanes(&self) -> [Fp; 16] {
        let mut out = [Fp::ZERO; 16];
        out[..8].copy_from_slice(&self.identity.0);
        out[8..].copy_from_slice(&self.io);
        out
    }
}

/// A link of a journal's claims chain, `docs/spec/recursion.md` §1.2:
/// `b_{j+1} = digest()` of a fresh sponge after
/// `append_scalars(BLOCK_CLAIM, [b_j, identity, io])`.
pub fn blocks_link(b: &Digest, claim: &BlockClaim) -> Digest {
    let mut message = Vec::with_capacity(24);
    message.extend_from_slice(b);
    message.extend_from_slice(&claim.lanes());
    one_message(tags::BLOCK_CLAIM, &message)
}

/// `b_n` over `claims` from `b_0 = 0`: the `blocks` of a journal that lists
/// them. A reader holds a list to it and to its count; two lists of one chain
/// are a collision of the 512-bit digest.
pub fn blocks_chain(claims: &[BlockClaim]) -> Digest {
    claims.iter().fold(ZERO_DIGEST, |b, c| blocks_link(&b, c))
}

impl Segment {
    /// A segment's lanes as a chain's entry.
    pub const LANES: usize = 60;

    /// Its lanes, `docs/spec/proof.md` §10.2: its fields in order, `glob`'s
    /// six values, `read` and `write` two lanes each, and each string a 1 then
    /// its digest's 8 lanes, or a 0 then 8 zero lanes where it is absent.
    pub fn lanes(&self) -> [Fp; Segment::LANES] {
        let mut out = Vec::with_capacity(Segment::LANES);
        out.extend_from_slice(&self.identity.0);
        for v in self.glob.memory.iter().chain([&self.glob.digest]) {
            out.extend([v.c0, v.c1]);
        }
        out.extend([Fp::from_u64(self.a.into()), Fp::from_u64(self.b.into())]);
        out.extend_from_slice(&self.chain_a);
        out.extend_from_slice(&self.chain_b);
        out.extend([self.read.c0, self.read.c1, self.write.c0, self.write.c1]);
        for string in [self.input, self.output] {
            out.push(Fp::from_u64(string.is_some().into()));
            out.extend_from_slice(&string.unwrap_or(ZERO_DIGEST));
        }
        out.try_into().expect("a segment is 60 lanes")
    }
}

/// A link of a journal's segments chain, `docs/spec/recursion.md` §1.2:
/// `g_{j+1} = digest()` of a fresh sponge after
/// `append_scalars(SEGMENT, [g_j, the segment's 60 lanes])`.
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

/// A commitment's digest, `docs/spec/proof.md` §10.1: `digest()` of a fresh
/// sponge after `absorb_commitment(tag, c)`, `MEMORY_COMMITMENT` for `M`,
/// `WITNESS_COMMITMENT` for `W` and `SETUP_COMMITMENT` for `S`; the empty
/// commitment is an empty message. Records and a node's claim links carry
/// these 8 lanes, never the payloads.
pub fn commitment_digest(tag: Tag, c: &Commitment) -> Digest {
    let mut t = Transcript::new();
    absorb_commitment(&mut t, tag, c);
    t.digest()
}

/// A public string's digest, `docs/spec/proof.md` §10.2: `digest()` of a
/// fresh sponge after `append_bytes(tag, bytes)`, `PUBLIC_INPUT_STREAM` and
/// the input or `PUBLIC_OUTPUT_STREAM` and the output. A segment carries it
/// where its range holds that string's window shard, and closing holds it to
/// the statement's string (C4).
pub fn string_digest(tag: Tag, bytes: &[u8]) -> Digest {
    let mut t = Transcript::new();
    t.append_bytes(tag, bytes);
    t.digest()
}

impl Record {
    /// A record's lanes.
    pub const LANES: usize = 25;

    /// Its lanes, `docs/spec/proof.md` §10.1: `[i, family, trace_vars, index,
    /// window, d_M, d_S, read_root, write_root]`, a root two lanes.
    pub fn lanes(&self) -> [Fp; Record::LANES] {
        let mut out = Vec::with_capacity(Record::LANES);
        out.extend(
            [
                self.position,
                self.family,
                self.trace_vars,
                self.index,
                self.window,
            ]
            .map(|v| Fp::from_u64(v.into())),
        );
        out.extend_from_slice(&self.d_m);
        out.extend_from_slice(&self.d_s);
        for root in self.roots {
            out.extend([root.c0, root.c1]);
        }
        out.try_into().expect("a record is 25 lanes")
    }
}

/// A link of a statement's record chain, `docs/spec/proof.md` §10.1:
/// `h_{i+1} = digest()` of a fresh sponge after
/// `append_scalars(SHARD_RECORD, [h_i, record_i])`.
pub fn record_link(h: &Digest, record: &Record) -> Digest {
    let mut message = Vec::with_capacity(8 + Record::LANES);
    message.extend_from_slice(h);
    message.extend_from_slice(&record.lanes());
    one_message(tags::SHARD_RECORD, &message)
}

/// Every position's record, in statement order (`docs/spec/proof.md` §1.2,
/// §10.1): its family and index from the counts, `trace_vars` from the
/// family's height, the window [`shard_window`] gives a window family, `d_M`
/// of the statement's memory commitment, `d_S` of the key's setup commitment
/// for the family, and the statement's roots.
///
/// `public` must be a statement `derive_global_phase` accepts under `vk`, and
/// `vk` a key that loaded: one count, one setup commitment per config family,
/// one commitment and root pair per position, a window per zero window.
/// Anything else is a caller error and panics, as `statement_shards` does.
pub fn statement_records(vk: &VerifyingKey, public: &PublicInputs) -> Vec<Record> {
    let families = &vk.config.families;
    // `d_S` once a family: a statement has many shards of one.
    let setup: Vec<Digest> = vk
        .setup_commitments
        .iter()
        .map(|c| commitment_digest(tags::SETUP_COMMITMENT, c))
        .collect();
    statement_shards(&vk.config, &public.shard_counts)
        .into_iter()
        .enumerate()
        .map(|(i, (family, index))| {
            let j = families
                .iter()
                .position(|(f, _)| *f == family)
                .expect("a statement shard's family is a config family");
            let trace_vars = families[j].1.trailing_zeros();
            Record {
                position: u32::try_from(i).expect("a statement has fewer than 2^32 positions"),
                family,
                trace_vars,
                index,
                window: shard_window(family, index, &public.windows, trace_vars).unwrap_or(0),
                d_m: commitment_digest(tags::MEMORY_COMMITMENT, &public.memory_commitments[i]),
                d_s: setup[j],
                roots: public.memory_roots[i],
            }
        })
        .collect()
}

/// The record chain of statement `public` under `vk`, `docs/spec/proof.md`
/// §10.1: `h_0 = 0` and `h_{i+1} = record_link(h_i, record_i)`, all `n + 1`
/// of them, so that a batch `[a, b)`'s segment runs from `h_a` to `h_b` and
/// closing ends at `h_n`, a function of the statement and the key alone.
/// Panics as [`statement_records`] does.
pub fn record_chain(vk: &VerifyingKey, public: &PublicInputs) -> Vec<Digest> {
    let records = statement_records(vk, public);
    let mut chain = Vec::with_capacity(records.len() + 1);
    let mut h = ZERO_DIGEST;
    chain.push(h);
    for r in &records {
        h = record_link(&h, r);
        chain.push(h);
    }
    chain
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

impl NodeInput {
    /// The wire form: `layer`, `count`, then [`FAM_MAX`] identities, zero
    /// past `count`, [`NODE_INPUT_BYTES`] whatever the count. More than
    /// `FAM_MAX` identities is a caller error and panics: no fixed form holds
    /// them.
    pub fn to_bytes(&self) -> Vec<u8> {
        assert!(
            self.admitted.len() <= FAM_MAX,
            "a node input holds at most FAM_MAX identities"
        );
        let mut w = Writer::new();
        w.u32(self.layer);
        w.count(self.admitted.len());
        for slot in 0..FAM_MAX {
            write_digest(
                &mut w,
                &self.admitted.get(slot).map_or(ZERO_DIGEST, |id| id.0),
            );
        }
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
        let count = r.u32()? as usize;
        if !(1..=FAM_MAX).contains(&count) {
            return Err("a node's count is not from 1 to 16");
        }
        let mut admitted = Vec::with_capacity(FAM_MAX);
        for _ in 0..FAM_MAX {
            admitted.push(ProgramIdentity(read_digest(&mut r)?));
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
    /// The wire form: `fam`, `layer`, the setup claim's `rho` and `s`,
    /// `nblocks`, `blocks`, `nsegs`, `segs`, [`NODE_JOURNAL_BYTES`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_digest(&mut w, &self.fam);
        w.u32(self.layer);
        for v in &self.setup.rho {
            w.fp2(*v);
        }
        w.fp2(self.setup.s);
        w.u32(self.nblocks);
        write_digest(&mut w, &self.blocks);
        w.u32(self.nsegs);
        write_digest(&mut w, &self.segs);
        w.bytes
    }

    /// Decode, refusing what §9's decoders refuse and a `layer` outside
    /// `[1, 255]` (`docs/spec/proof.md` §10.5).
    pub fn from_bytes(bytes: &[u8]) -> Result<NodeJournal, &'static str> {
        let mut r = Reader::new(bytes);
        let fam = read_digest(&mut r)?;
        let layer = r.u32()?;
        if !is_node_layer(layer) {
            return Err("a node's layer is not from 1 to 255");
        }
        let mut rho = [Fp2::ZERO; SETUP_VARS];
        for v in rho.iter_mut() {
            *v = r.fp2()?;
        }
        let s = r.fp2()?;
        let nblocks = r.u32()?;
        let blocks = read_digest(&mut r)?;
        let nsegs = r.u32()?;
        let segs = read_digest(&mut r)?;
        r.finish()?;
        Ok(NodeJournal {
            fam,
            layer,
            setup: SetupClaim { rho, s },
            nblocks,
            blocks,
            nsegs,
            segs,
        })
    }
}

/// A segment's wire form: `identity`, `glob` as six `Fp2`s, `a`, `b`,
/// `chain_a`, `chain_b`, `read`, `write`, then `input` and `output`, each a
/// presence byte and the digest if present.
pub fn write_segment(w: &mut Writer, s: &Segment) {
    write_digest(w, &s.identity.0);
    for v in s.glob.memory.iter().chain([&s.glob.digest]) {
        w.fp2(*v);
    }
    w.u32(s.a);
    w.u32(s.b);
    write_digest(w, &s.chain_a);
    write_digest(w, &s.chain_b);
    w.fp2(s.read);
    w.fp2(s.write);
    for string in [&s.input, &s.output] {
        w.flag(string.is_some());
        if let Some(d) = string {
            write_digest(w, d);
        }
    }
}

/// The inverse of [`write_segment`]. A segment's range and chains are its
/// closing's to check (`docs/spec/proof.md` §10.3), not its decoder's.
pub fn read_segment(r: &mut Reader) -> Read<Segment> {
    let identity = ProgramIdentity(read_digest(r)?);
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
    let chain_a = read_digest(r)?;
    let chain_b = read_digest(r)?;
    let read = r.fp2()?;
    let write = r.fp2()?;
    let input = read_string(r)?;
    let output = read_string(r)?;
    Ok(Segment {
        identity,
        glob,
        a,
        b,
        chain_a,
        chain_b,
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

/// A list of block claims, `list<(identity Fp[8], io Fp[8])>`: the claims of
/// [`NodeLists`] and a final proof's `.claims` (`docs/spec/proof.md` §10.4).
pub fn write_claims(w: &mut Writer, claims: &[BlockClaim]) {
    w.count(claims.len());
    for c in claims {
        write_digest(w, &c.identity.0);
        write_digest(w, &c.io);
    }
}

/// The inverse of [`write_claims`].
pub fn read_claims(r: &mut Reader) -> Read<Vec<BlockClaim>> {
    let n = r.count(2 * DIGEST_BYTES)?;
    (0..n)
        .map(|_| {
            Ok(BlockClaim {
                identity: ProgramIdentity(read_digest(r)?),
                io: read_digest(r)?,
            })
        })
        .collect()
}

impl NodeLists {
    /// The wire form: `claims`, then `segments`, each a list.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_claims(&mut w, &self.claims);
        w.count(self.segments.len());
        for s in &self.segments {
            write_segment(&mut w, s);
        }
        w.bytes
    }

    /// Decode. The lists are held to a journal's counts and chains by their
    /// reader ([`blocks_chain`], [`segments_chain`]), not here.
    pub fn from_bytes(bytes: &[u8]) -> Result<NodeLists, &'static str> {
        let mut r = Reader::new(bytes);
        let claims = read_claims(&mut r)?;
        let n = r.count(SEGMENT_MIN_BYTES)?;
        let segments = (0..n)
            .map(|_| read_segment(&mut r))
            .collect::<Read<Vec<_>>>()?;
        r.finish()?;
        Ok(NodeLists { claims, segments })
    }
}
