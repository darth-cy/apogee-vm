//! Segments and the takeover, `docs/spec/recursion.md` §4.3 item 4 and
//! §4.4: a segment as values ([`Seg`]), the merge a held segment takes the
//! next one of its block with ([`merge`]), the node's `segs` a segment is
//! appended to ([`append`], [`pass`]), and a child node's takeover:
//!
//! ```text
//! CLOSE(0, NODE)        C2–C5 on the child's context; ctx0 becomes the takeover form
//! TAKE                  the child's input and journal from their words, held to d_in, d_out
//! MERGE                 the journal's setup claim into the node's; back to IDLE
//! TAKE_CLAIMS(link)     the child's link: none, the node's first claims, or the next
//! TAKE_SEGMENTS(into)*  a segment of the child's list into segs, an empty ctx1 or a held one
//! TAKE_END              the list held to the journal's count and chain; ctx0 cleared
//! PASS                  ctx1's merged segment appended to segs, ctx1 cleared
//! ```
//!
//! From `MERGE` on, `ctx0` seals the **takeover form** [`Take`] at its
//! lists and the phase is `IDLE`, so a block's `OPEN(1, BASE)`, `CLOSE(1,
//! BASE)` or `PASS` may run between a child's lists, in block order (§4.4).

use constants::recursion::{phase, seal, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use transcript::{Suite, Tag, RATE, WIDTH};
use verifier_core::node::closing;
use verifier_core::{GlobalChallenges, GlobalSponge, ProgramIdentity, Segment, VerifyError};

use super::{Blob, Left, Node, CLAIM_LANES, RECORD_BYTES};
use crate::builder::{Builder, Class, Lane, Ledger, LANE_BYTES};
use crate::programs::frame::{
    assert_is, blob, enter, leave, seal_lanes, zeros, Context, Cursor, Digest, Record, BASE, BLOB,
    ORDER,
};
use crate::programs::opening::Claim;
use crate::programs::shard::{pack, Batch, Literals};

// -- classes ------------------------------------------------------------------

/// `TAKE`: the input's words are not the child's public input, the string
/// its context holds the digest of.
pub const INPUT: Class = VerifyError::Statement("a child's public input is not its statement's");
/// `TAKE`: the child's layer is not its context's, or not from 1 to below
/// the node's.
pub const INPUT_LAYER: Class =
    VerifyError::Statement("a child's layer is not from 1 to below the node's");
/// `TAKE`: the child admits another list than the node's.
pub const INPUT_FAM: Class = VerifyError::Statement("a child's admitted list is not the node's");
/// `TAKE`: the journal's words are not the child's public output.
pub const JOURNAL: Class = VerifyError::Statement("a child's journal is not its public output");
/// `TAKE`: the child's journal names another admitted list.
pub const JOURNAL_FAM: Class = VerifyError::Statement("a child's journal fam is not the node's");
/// `TAKE`: the child's journal names another layer than its block's.
pub const JOURNAL_LAYER: Class =
    VerifyError::Statement("a child's journal layer is not its block's");
/// `TAKE_CLAIMS`: the child's claims do not continue the node's chain.
pub const CLAIMS_LINK: Class =
    VerifyError::Statement("a child's claims do not continue the node's chain");
/// `TAKE_END`: the segments taken are not the journal's.
pub const SEGMENTS_COUNT: Class =
    VerifyError::Statement("a child's segments are not as many as its journal's");
pub const SEGMENTS_CHAIN: Class =
    VerifyError::Statement("a child's segments are not its journal's chain");

/// The child's input's words: its 1,032 bytes, four a word.
pub const INPUT_WORDS: usize = NODE_INPUT_BYTES / 4;
/// The child's journal's words: its 636 bytes, four a word.
pub const JOURNAL_WORDS: usize = NODE_JOURNAL_BYTES / 4;

/// The takeover form's stage, its first lane.
pub mod stage {
    /// From `CLOSE(0, NODE)`: `TAKE`.
    pub const TAKE: u64 = 1;
    /// From `TAKE`: `MERGE`.
    pub const MERGE: u64 = 2;
    /// From `MERGE`: the lists, `TAKE_CLAIMS`, `TAKE_SEGMENTS` and `TAKE_END`.
    pub const LISTS: u64 = 3;
}

/// The child's link a `TAKE_CLAIMS` takes (§1.2, §4.4): none, the child
/// having no claim; the node's first claims; or the next, continuing them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Link {
    None,
    First,
    Next,
}

/// Where a `TAKE_SEGMENTS` sinks its segment (§4.4): the node's `segs`, an
/// empty `ctx1`, which it begins, or a held `ctx1`, which it extends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Into {
    Segs,
    First,
    Next,
}

// -- a segment ------------------------------------------------------------------

/// A segment as values (`docs/spec/proof.md` §10.2,
/// `verifier_core::Segment`): the block's `identity`, key root `kt` and
/// `glob`, `[a, b)`, the global sponge and the cursor's seal at both ends,
/// the products and the strings carried.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seg<V> {
    pub identity: Digest<V>,
    pub kt: Digest<V>,
    /// The five memory challenges, then the global state digest.
    pub glob: [V; 6],
    pub a: V,
    pub b: V,
    /// The global sponge at `a` and at `b`: its position, then its 16 lanes,
    /// as the batch blob carries it.
    pub g_a: [V; 1 + WIDTH],
    pub g_b: [V; 1 + WIDTH],
    pub w_a: Digest<V>,
    pub w_b: Digest<V>,
    /// `read`, `write`.
    pub products: [V; 2],
    /// The input's and the output's: 1 then the digest, or 0 then 8 zeros.
    pub strings: [[V; 1 + RATE]; 2],
}

impl<V: Copy> Seg<V> {
    /// Its lanes as a chain's entry, `verifier_core::Segment::LANES`.
    pub const LANES: usize = 102;

    /// The segment of a batch at its end: `g_b` and `w_b` the walk's at `b`.
    pub fn of(batch: &Batch<V>) -> Seg<V> {
        Seg {
            identity: batch.identity,
            kt: batch.kt,
            glob: batch.glob,
            a: batch.a,
            b: batch.b,
            g_a: batch.g_a,
            g_b: batch.g_s,
            w_a: batch.w_a,
            w_b: batch.w_s,
            products: batch.products,
            strings: batch.strings,
        }
    }

    /// Its 102 lanes in §10.2's order, `glob` and the products two each, a
    /// global state its 16 lanes then its position.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let base = |xs: &[V]| xs.iter().map(|&x| Lane::Base(x)).collect::<Vec<_>>();
        let mut out = base(&self.identity);
        out.extend(base(&self.kt));
        out.extend(self.glob.iter().map(|&x| Lane::Ext(x)));
        out.extend(base(&[self.a, self.b]));
        for g in [&self.g_a, &self.g_b] {
            out.extend(base(&g[1..]));
            out.push(Lane::Base(g[0]));
        }
        out.extend(base(&self.w_a));
        out.extend(base(&self.w_b));
        out.extend(self.products.iter().map(|&x| Lane::Ext(x)));
        out.extend(base(&self.strings[0]));
        out.extend(base(&self.strings[1]));
        debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), Self::LANES);
        out
    }

    /// The segment whose 102 lanes lie at the cursor, each read once.
    pub fn load<B: Builder<V = V>>(b: &mut B, cur: &mut Cursor) -> Seg<V> {
        let d = |xs: &[V]| -> Digest<V> { core::array::from_fn(|j| xs[j]) };
        let s = |xs: &[V]| -> [V; 1 + RATE] { core::array::from_fn(|j| xs[j]) };
        let g = |xs: &[V]| -> [V; 1 + WIDTH] {
            core::array::from_fn(|j| if j == 0 { xs[WIDTH] } else { xs[j - 1] })
        };
        let head = b.load(cur.take(2 * RATE), 2 * RATE);
        let glob = b.load_ext(cur.take(12), 6);
        let n = 2 + 2 * (1 + WIDTH) + 2 * RATE;
        let mid = b.load(cur.take(n), n);
        let products = b.load_ext(cur.take(4), 2);
        let strings = b.load(cur.take(2 * (1 + RATE)), 2 * (1 + RATE));
        Seg {
            identity: d(&head),
            kt: d(&head[RATE..]),
            glob: core::array::from_fn(|j| glob[j]),
            a: mid[0],
            b: mid[1],
            g_a: g(&mid[2..]),
            g_b: g(&mid[3 + WIDTH..]),
            w_a: d(&mid[4 + 2 * WIDTH..]),
            w_b: d(&mid[4 + 2 * WIDTH + RATE..]),
            products: [products[0], products[1]],
            strings: [s(&strings), s(&strings[1 + RATE..])],
        }
    }
}

impl Seg<Fp2> {
    /// The segment whose 102 lanes `r` reads next, as values.
    pub fn read(r: &mut crate::programs::frame::LaneReader) -> Seg<Fp2> {
        let identity = r.digest();
        let kt = r.digest();
        let glob = core::array::from_fn(|_| r.ext());
        let (a, b) = (r.base(), r.base());
        let g_a = r.state();
        let g_b = r.state();
        let (w_a, w_b) = (r.digest(), r.digest());
        let products = [r.ext(), r.ext()];
        let string = |r: &mut crate::programs::frame::LaneReader| -> [Fp2; 1 + RATE] {
            core::array::from_fn(|_| r.base())
        };
        let strings = [string(r), string(r)];
        Seg {
            identity,
            kt,
            glob,
            a,
            b,
            g_a,
            g_b,
            w_a,
            w_b,
            products,
            strings,
        }
    }

    /// The values of the native segment `s`.
    pub fn of_segment(s: &Segment) -> Seg<Fp2> {
        let lanes = s.lanes();
        Seg::read(&mut crate::programs::frame::LaneReader::new(&lanes))
    }

    /// The native segment of these values.
    pub fn segment(&self) -> Segment {
        let lane = |x: Fp2| x.c0;
        let digest = |xs: &Digest<Fp2>| xs.map(lane);
        let string = |s: &[Fp2; 1 + RATE]| {
            (lane(s[0]) == Fp::ONE).then(|| core::array::from_fn(|j| lane(s[1 + j])))
        };
        let sponge = |g: &[Fp2; 1 + WIDTH]| GlobalSponge {
            lanes: core::array::from_fn(|j| lane(g[1 + j])),
            at: lane(g[0]).to_u64() as u32,
        };
        Segment {
            identity: ProgramIdentity(digest(&self.identity)),
            kt: digest(&self.kt),
            glob: GlobalChallenges {
                memory: core::array::from_fn(|j| self.glob[j]),
                digest: self.glob[5],
                suite: Suite::A64,
            },
            a: lane(self.a).to_u64() as u32,
            b: lane(self.b).to_u64() as u32,
            g_a: sponge(&self.g_a),
            g_b: sponge(&self.g_b),
            w_a: digest(&self.w_a),
            w_b: digest(&self.w_b),
            read: self.products[0],
            write: self.products[1],
            input: string(&self.strings[0]),
            output: string(&self.strings[1]),
        }
    }
}

/// `digest()` of a fresh sponge after one `tag` message of `lanes`, some of
/// them values of two lanes.
fn message<B: Builder>(b: &mut B, tag: Tag, lanes: &[Lane<B::V>]) -> Digest<B::V> {
    let width: usize = lanes.iter().map(Lane::width).sum();
    let mut all = vec![
        Lane::Const(Fp::from_u64(tag)),
        Lane::Const(Fp::from_u64(width as u64)),
    ];
    all.extend_from_slice(lanes);
    let mut sp = b.fresh();
    b.absorb(&mut sp, &all);
    b.digest(sp)
}

/// A link of a segments chain (§1.2): `digest(SEGMENT: [g, the segment's
/// lanes])`, `verifier_core::segment_link`'s.
pub fn segment_link<B: Builder>(b: &mut B, g: &Digest<B::V>, seg: &Seg<B::V>) -> Digest<B::V> {
    let mut lanes: Vec<Lane<B::V>> = g.iter().map(|&x| Lane::Base(x)).collect();
    lanes.extend(seg.lanes());
    message(b, tags::SEGMENT, &lanes)
}

/// A link of a claims chain (§1.2): `digest(BLOCK_CLAIM: [b, identity,
/// io])`, `verifier_core::blocks_link`'s.
pub fn claim_link<B: Builder>(b: &mut B, chain: &Digest<B::V>, claim: &[B::V]) -> Digest<B::V> {
    let mut lanes = chain.to_vec();
    lanes.extend_from_slice(claim);
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::BLOCK_CLAIM, &lanes);
    b.digest(sp)
}

/// The merge of a held segment with the next segment of its block
/// (`docs/spec/recursion.md` §4.4, `verifier_core::merge_segments`): the
/// two agree — the same `identity`, `kt` and `glob` (C2) — and link — the
/// next one's start the held one's end: `a = b`, `g_a = g_b`, `w_a = w_b`
/// (C3) — and no string is in both (C4). The merge keeps the held one's
/// start, takes the next one's end, multiplies the products (C5) and takes
/// each string from whichever carries it.
pub fn merge_segs<B: Builder>(b: &mut B, held: &Seg<B::V>, seg: &Seg<B::V>) -> Seg<B::V> {
    b.assert_all_eq(&seg.identity, &held.identity, closing::AGREE);
    b.assert_all_eq(&seg.kt, &held.kt, closing::AGREE);
    b.assert_all_eq(&seg.glob, &held.glob, closing::AGREE);
    b.assert_eq(seg.a, held.b, closing::LINK);
    b.assert_all_eq(&seg.g_a, &held.g_b, closing::LINK);
    b.assert_all_eq(&seg.w_a, &held.w_b, closing::LINK);
    let mut strings = held.strings;
    for (j, string) in strings.iter_mut().enumerate() {
        let both = b.mul(held.strings[j][0], seg.strings[j][0]);
        b.assert_zero(both, closing::TWICE);
        for (l, lane) in string.iter_mut().enumerate() {
            *lane = b.add(held.strings[j][l], seg.strings[j][l]);
        }
    }
    Seg {
        identity: held.identity,
        kt: held.kt,
        glob: held.glob,
        a: held.a,
        b: seg.b,
        g_a: held.g_a,
        g_b: seg.g_b,
        w_a: held.w_a,
        w_b: seg.w_b,
        products: [
            b.mul(held.products[0], seg.products[0]),
            b.mul(held.products[1], seg.products[1]),
        ],
        strings,
    }
}

/// The segment appended to the node's `segs`, `nsegs` and `items` counting
/// it.
pub fn append<B: Builder>(b: &mut B, node: &mut Node<B::V>, seg: &Seg<B::V>) {
    node.segs = segment_link(b, &node.segs, seg);
    let one = b.one();
    node.nsegs = b.add(node.nsegs, one);
    node.items = b.add(node.items, one);
}

fn base<V: Copy>(xs: &[V]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Base(x)).collect()
}

/// `ctx1` held to `R.ctx1`, of kind `BASE` and not opened: a merged segment
/// a sink extends or `PASS` passes up.
fn held_ctx1<B: Builder>(b: &mut B, record: &Record<B::V>, at: u32) -> Context<B::V> {
    let ctx = Context::load(b, at);
    let sealed = seal_lanes(b, seal::CONTEXT, &ctx.lanes());
    b.assert_all_eq(&sealed, &record.ctx[1], BLOB);
    assert_is(b, ctx.kind, BASE, ORDER);
    b.assert_zero(ctx.opened, ORDER);
    ctx
}

// -- PASS ---------------------------------------------------------------------------

/// `PASS` (§4.4). Its data: `R`, `ctx1`'s lanes, the node blob.
///
/// In phase `IDLE`, `ctx1` holds a merged segment not opened: it is
/// appended to the node's `segs`, `nsegs` and `items` counting it, and
/// `ctx1` is cleared.
pub fn pass<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let e = enter(b, ledger);
    let mut r = e.record;
    assert_is(b, r.phase, phase::IDLE, ORDER);
    let ctx = held_ctx1(b, &r, RECORD_BYTES);
    let at = RECORD_BYTES + LANE_BYTES * Context::<()>::LANES as u32;
    let mut node = Node::load(b, at, &r.node);
    append(b, &mut node, &ctx.seg);
    r.node = node.seal(b);
    r.ctx[1] = zeros(b);
    leave(b, ledger, &r, e.anchor);
    Left {
        record: r,
        blobs: vec![
            (Blob::Node, base(&node.lanes())),
            (Blob::Ctx(1), Vec::new()),
        ],
    }
}

// -- the takeover form ----------------------------------------------------------

/// The takeover form `ctx0` seals from `CLOSE(0, NODE)` to `TAKE_END`, 62
/// lanes (§4.4): a stage, the child's layer, its strings' digests `d_in`
/// and `d_out`; from `TAKE`, the journal's claim seal, counts and chains;
/// whether its link is taken; and the segments' walk's count and consumer
/// chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Take<V> {
    pub stage: V,
    pub layer: V,
    pub d_in: Digest<V>,
    pub d_out: Digest<V>,
    /// From `TAKE`: `seal(CLAIM, ρ, s)` of the journal's setup claim, its
    /// counts and its chains.
    pub claim: Digest<V>,
    pub nblocks: V,
    pub h_start: Digest<V>,
    pub h_end: Digest<V>,
    pub nsegs: V,
    pub segs: Digest<V>,
    /// 1 once `TAKE_CLAIMS` has run.
    pub linked: V,
    /// The segments taken and their consumer chain.
    pub taken: V,
    pub chain: Digest<V>,
}

impl<V: Copy> Take<V> {
    pub const LANES: usize = 6 + 7 * RATE;

    /// Its lanes, every one a base value, in the struct's order.
    pub fn lanes(&self) -> Vec<V> {
        let mut out = vec![self.stage, self.layer];
        out.extend_from_slice(&self.d_in);
        out.extend_from_slice(&self.d_out);
        out.extend_from_slice(&self.claim);
        out.push(self.nblocks);
        out.extend_from_slice(&self.h_start);
        out.extend_from_slice(&self.h_end);
        out.push(self.nsegs);
        out.extend_from_slice(&self.segs);
        out.push(self.linked);
        out.push(self.taken);
        out.extend_from_slice(&self.chain);
        debug_assert_eq!(out.len(), Self::LANES);
        out
    }

    /// The form of these 62 lanes.
    pub fn from_lanes(x: &[V]) -> Take<V> {
        assert_eq!(x.len(), Self::LANES, "a takeover form is 62 lanes");
        let d = |at: usize| -> Digest<V> { core::array::from_fn(|j| x[at + j]) };
        Take {
            stage: x[0],
            layer: x[1],
            d_in: d(2),
            d_out: d(2 + RATE),
            claim: d(2 + 2 * RATE),
            nblocks: x[2 + 3 * RATE],
            h_start: d(3 + 3 * RATE),
            h_end: d(3 + 4 * RATE),
            nsegs: x[3 + 5 * RATE],
            segs: d(4 + 5 * RATE),
            linked: x[4 + 6 * RATE],
            taken: x[5 + 6 * RATE],
            chain: d(6 + 6 * RATE),
        }
    }

    /// `seal(CONTEXT, T)`, what `R.ctx0` keeps.
    pub fn seal<B: Builder<V = V>>(&self, b: &mut B) -> Digest<V> {
        b.seal(tags::NODE_SEAL, seal::CONTEXT, &self.lanes())
    }
}

/// Where the form lies past `R`, and the data past it.
const TAKE_AT: u32 = RECORD_BYTES;
const PAST_TAKE: u32 = TAKE_AT + LANE_BYTES * Take::<()>::LANES as u32;

/// Enters the ledger in phase `phase` and reads the form `ctx0` seals, of
/// stage `stage`.
fn resume<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    phase: u64,
    stage: u64,
) -> (Record<B::V>, B::V, Take<B::V>) {
    let e = enter(b, ledger);
    assert_is(b, e.record.phase, phase, ORDER);
    let lanes = blob(
        b,
        TAKE_AT,
        Take::<()>::LANES,
        seal::CONTEXT,
        &e.record.ctx[0],
    );
    let t = Take::from_lanes(&lanes);
    assert_is(b, t.stage, stage, ORDER);
    (e.record, e.anchor, t)
}

/// Seals the form `t` into `R′.ctx0`, `R′` stored; the blobs rewritten.
fn finish<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    mut record: Record<B::V>,
    anchor: B::V,
    t: &Take<B::V>,
    mut blobs: Vec<(Blob, Vec<Lane<B::V>>)>,
) -> Left<B::V> {
    record.ctx[0] = t.seal(b);
    leave(b, ledger, &record, anchor);
    blobs.push((Blob::Ctx(0), base(&t.lanes())));
    Left { record, blobs }
}

// -- CLOSE(0, NODE) ---------------------------------------------------------------

/// `CLOSE(0, NODE)` (§4.4). Its data: `R`, `ctx0`'s lanes.
///
/// The closing checks of a `NODE` context (`node::closing`, C2–C5); then
/// `ctx0` becomes the takeover form of the child's layer and its strings'
/// digests at stage `TAKE`, and the phase `TAKE`.
pub fn close<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let (mut r, anchor, ctx) = super::closing(b, ledger, 0, crate::programs::frame::NODE);
    let z = b.zero();
    let digest = |s: &[B::V; 1 + RATE]| -> Digest<B::V> { core::array::from_fn(|j| s[1 + j]) };
    let t = Take {
        stage: b.base(stage::TAKE),
        layer: ctx.layer,
        d_in: digest(&ctx.seg.strings[0]),
        d_out: digest(&ctx.seg.strings[1]),
        claim: [z; RATE],
        nblocks: z,
        h_start: [z; RATE],
        h_end: [z; RATE],
        nsegs: z,
        segs: [z; RATE],
        linked: z,
        taken: z,
        chain: [z; RATE],
    };
    r.phase = b.base(phase::TAKE);
    finish(b, ledger, r, anchor, &t, Vec::new())
}

// -- TAKE -------------------------------------------------------------------------

/// The lane `lo + 2^32·hi` of two words.
fn lane<B: Builder>(b: &mut B, k32: B::V, ws: &[B::V], at: usize) -> B::V {
    b.muladd(ws[at + 1], k32, ws[at])
}

/// The digest of a public string of `bytes` bytes, given as its words, each
/// below `2^32` (`class`): the words, a zero word past them, packed into the
/// lanes `append_bytes` absorbs, as `WORDS` packs a window, behind `tag`'s
/// frame.
fn string_digest<B: Builder>(
    b: &mut B,
    tag: Tag,
    bytes: usize,
    ws: &[B::V],
    class: Class,
) -> Digest<B::V> {
    let mut lit = Literals::new();
    let mut padded = ws.to_vec();
    padded.push(b.zero());
    let lanes = pack(b, &mut lit, &padded, class);
    debug_assert_eq!(lanes.len(), bytes.div_ceil(7));
    let mut sp = b.fresh();
    b.begin(&mut sp, tag, Lane::Const(Fp::from_u64(bytes as u64)));
    b.absorb(&mut sp, &base(&lanes));
    b.digest(sp)
}

/// `TAKE` (§4.4). Its data: `R`, the form, the node blob, then the child's
/// public input as its 258 words and its journal as its 159.
///
/// Each string's words, below `2^32`, packed and digested, held to the
/// form's `d_in` ([`INPUT`]) and `d_out` ([`JOURNAL`]). The input's layer is
/// the context's, from 1 to below the node's ([`INPUT_LAYER`]), and its
/// `ADMITTED` digest of its count and identities, a lane a pair of words,
/// the node's `fam` ([`INPUT_FAM`]): the child admits the node's list at a
/// lower layer (§1.4). The journal's layer is the context's
/// ([`JOURNAL_LAYER`]) and its `fam` the node's ([`JOURNAL_FAM`]); its setup
/// claim is sealed and its counts and chains kept, and the form moves to
/// `MERGE`.
///
/// A pair of words above `p` makes a lane another field element than the
/// bytes say, but no node writes one: its `START` and `FINISH` hold every
/// lane canonical.
pub fn take<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let (r, anchor, mut t) = resume(b, ledger, phase::TAKE, stage::TAKE);
    let mut cur = Cursor(PAST_TAKE);
    let node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    let ins = b.load(cur.take(INPUT_WORDS), INPUT_WORDS);
    let js = b.load(cur.take(JOURNAL_WORDS), JOURNAL_WORDS);

    let d_in = string_digest(b, tags::PUBLIC_INPUT_STREAM, NODE_INPUT_BYTES, &ins, INPUT);
    b.assert_all_eq(&d_in, &t.d_in, INPUT);
    let d_out = string_digest(
        b,
        tags::PUBLIC_OUTPUT_STREAM,
        NODE_JOURNAL_BYTES,
        &js,
        JOURNAL,
    );
    b.assert_all_eq(&d_out, &t.d_out, JOURNAL);

    // The input: its layer the context's, 1 to below the node's; its list
    // the node's.
    let k32 = b.base(1 << 32);
    b.assert_eq(ins[0], t.layer, INPUT_LAYER);
    let one = b.one();
    let low = b.sub(ins[0], one);
    b.bound(low, 8, INPUT_LAYER);
    let room = b.sub(node.layer, ins[0]);
    let room = b.sub(room, one);
    b.bound(room, 8, INPUT_LAYER);
    let mut message = vec![ins[INPUT_WORDS - 1]];
    for j in 0..RATE * constants::recursion::FAM_MAX {
        message.push(lane(b, k32, &ins, 1 + 2 * j));
    }
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::ADMITTED, &message);
    let fam = b.digest(sp);
    b.assert_all_eq(&fam, &node.fam, INPUT_FAM);

    // The journal: layer, fam, the claim, nblocks, nsegs, h_start, h_end,
    // segs.
    b.assert_eq(js[0], t.layer, JOURNAL_LAYER);
    let fam: Vec<B::V> = (0..RATE).map(|j| lane(b, k32, &js, 1 + 2 * j)).collect();
    b.assert_all_eq(&fam, &node.fam, JOURNAL_FAM);
    let at = 1 + 2 * RATE;
    let claim: Vec<B::V> = (0..CLAIM_LANES)
        .map(|j| lane(b, k32, &js, at + 2 * j))
        .collect();
    let at = at + 2 * CLAIM_LANES;
    let digest = |b: &mut B, from: usize| -> Digest<B::V> {
        let xs: Vec<B::V> = (0..RATE).map(|j| lane(b, k32, &js, from + 2 * j)).collect();
        core::array::from_fn(|j| xs[j])
    };
    t.claim = b.seal(tags::NODE_SEAL, seal::CLAIM, &claim);
    t.nblocks = js[at];
    t.nsegs = js[at + 1];
    t.h_start = digest(b, at + 2);
    t.h_end = digest(b, at + 2 + 2 * RATE);
    t.segs = digest(b, at + 2 + 4 * RATE);
    debug_assert_eq!(at + 2 + 6 * RATE, JOURNAL_WORDS);
    t.stage = b.base(stage::MERGE);
    finish(b, ledger, r, anchor, &t, Vec::new())
}

// -- MERGE ------------------------------------------------------------------------

/// The takeover's `MERGE(first)` (§4.5). Its data: `R`, the form, the
/// journal's setup claim (46 lanes), the node blob, then — but for the
/// node's first claim — the running claim and the merge's rounds and `s*`.
///
/// The claim held to the form's seal of it, then taken into the node's
/// running claim as the batch's `MERGE` takes an opening's
/// (`batch::take_claim`); the form moves to its lists and the phase to
/// `IDLE`.
pub fn merge<B: Builder>(b: &mut B, ledger: &Ledger, first: bool) -> Left<B::V> {
    let (mut r, anchor, mut t) = resume(b, ledger, phase::TAKE, stage::MERGE);
    let mut cur = Cursor(PAST_TAKE);
    let next = Claim::load(b, &mut cur);
    let sealed = seal_lanes(b, seal::CLAIM, &next.lanes());
    b.assert_all_eq(&sealed, &t.claim, BLOB);
    let mut node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    super::batch::take_claim(b, &mut node, next, first, &mut cur);
    r.node = node.seal(b);
    t.stage = b.base(stage::LISTS);
    r.phase = b.base(phase::IDLE);
    finish(
        b,
        ledger,
        r,
        anchor,
        &t,
        vec![(Blob::Node, base(&node.lanes()))],
    )
}

// -- the lists --------------------------------------------------------------------

/// `TAKE_CLAIMS(link)` (§1.2, §4.4), once a child. Its data: `R`, the form,
/// the node blob.
///
/// [`Link::None`]: the child has no claim. [`Link::First`]: the node has
/// none yet and the child some: the child's `h_start` and `h_end` become
/// the node's. [`Link::Next`]: both have some, and the child's `h_start` is
/// the node's `h_end` ([`CLAIMS_LINK`]), its `h_end` the node's from then
/// on. A link adds the child's count to `nblocks` and is one of `items`.
pub fn claims<B: Builder>(b: &mut B, ledger: &Ledger, link: Link) -> Left<B::V> {
    let (mut r, anchor, mut t) = resume(b, ledger, phase::IDLE, stage::LISTS);
    b.assert_zero(t.linked, ORDER);
    let mut node = Node::load(b, PAST_TAKE, &r.node);
    let one = b.one();
    match link {
        Link::None => {
            b.assert_zero(t.nblocks, ORDER);
        }
        Link::First => {
            b.assert_zero(node.nblocks, ORDER);
            b.inv(t.nblocks, ORDER);
            node.h_start = t.h_start;
        }
        Link::Next => {
            b.inv(node.nblocks, ORDER);
            b.inv(t.nblocks, ORDER);
            b.assert_all_eq(&t.h_start, &node.h_end, CLAIMS_LINK);
        }
    }
    if link != Link::None {
        node.h_end = t.h_end;
        node.nblocks = b.add(node.nblocks, t.nblocks);
        node.items = b.add(node.items, one);
    }
    t.linked = one;
    r.node = node.seal(b);
    finish(
        b,
        ledger,
        r,
        anchor,
        &t,
        vec![(Blob::Node, base(&node.lanes()))],
    )
}

/// `TAKE_SEGMENTS(into)` (§4.4), once a segment of the child's list, in
/// order. Its data: `R`, the form, then the node blob ([`Into::Segs`]),
/// nothing ([`Into::First`]) or `ctx1`'s lanes ([`Into::Next`]), then the
/// segment's 102 lanes.
///
/// The segment extends the form's consumer chain, then sinks: appended to
/// the node's `segs` ([`append`]); into an empty `ctx1`, which it begins, a
/// `BASE` context holding it; or into a held `ctx1`, not opened, which the
/// merge extends ([`merge_segs`]).
pub fn segments<B: Builder>(b: &mut B, ledger: &Ledger, into: Into) -> Left<B::V> {
    let (mut r, anchor, mut t) = resume(b, ledger, phase::IDLE, stage::LISTS);
    let mut cur = Cursor(PAST_TAKE);
    let mut blobs = Vec::new();
    match into {
        Into::Segs => {
            let mut node = Node::load(b, cur.offset(), &r.node);
            cur.take(Node::<()>::LANES);
            let seg = Seg::load(b, &mut cur);
            t.chain = segment_link(b, &t.chain, &seg);
            append(b, &mut node, &seg);
            r.node = node.seal(b);
            blobs.push((Blob::Node, base(&node.lanes())));
        }
        Into::First => {
            for &x in &r.ctx[1] {
                b.assert_zero(x, ORDER);
            }
            let seg = Seg::load(b, &mut cur);
            t.chain = segment_link(b, &t.chain, &seg);
            let kind = b.base(BASE);
            let z = b.zero();
            let lanes = Context::holding(kind, z, seg).lanes();
            r.ctx[1] = seal_lanes(b, seal::CONTEXT, &lanes);
            blobs.push((Blob::Ctx(1), lanes));
        }
        Into::Next => {
            let mut ctx = held_ctx1(b, &r, cur.offset());
            cur.take(Context::<()>::LANES);
            let seg = Seg::load(b, &mut cur);
            t.chain = segment_link(b, &t.chain, &seg);
            ctx.seg = merge_segs(b, &ctx.seg, &seg);
            let lanes = ctx.lanes();
            r.ctx[1] = seal_lanes(b, seal::CONTEXT, &lanes);
            blobs.push((Blob::Ctx(1), lanes));
        }
    }
    let one = b.one();
    t.taken = b.add(t.taken, one);
    finish(b, ledger, r, anchor, &t, blobs)
}

/// `TAKE_END` (§4.4), last. Its data: `R`, the form.
///
/// The link taken, and the segments taken the journal's count
/// ([`SEGMENTS_COUNT`]) and chain ([`SEGMENTS_CHAIN`]): the node took exactly
/// the child's lists. `ctx0` is cleared.
pub fn take_end<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let (mut r, anchor, t) = resume(b, ledger, phase::IDLE, stage::LISTS);
    assert_is(b, t.linked, 1, ORDER);
    b.assert_eq(t.taken, t.nsegs, SEGMENTS_COUNT);
    b.assert_all_eq(&t.chain, &t.segs, SEGMENTS_CHAIN);
    r.ctx[0] = zeros(b);
    leave(b, ledger, &r, anchor);
    Left {
        record: r,
        blobs: vec![(Blob::Ctx(0), Vec::new())],
    }
}
