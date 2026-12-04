//! Segments and the takeover, `docs/spec/recursion.md` §4.3 item 4 and
//! §4.4: a segment as values ([`Seg`]), the per-segment checks a context
//! takes one with ([`sink`]), the node's `segs` it is appended to
//! ([`append`]), and a child node's takeover, phase `TAKE`:
//!
//! ```text
//! CLOSE(0, NODE)            C3–C5 on the child's context; ctx0 becomes the takeover form
//! TAKE                      the journal from its words, held to d_out; its fam and layer
//! MERGE                     the journal's setup claim into the node's
//! TAKE_CLAIMS(n, last)*     the claims into blocks; the last holds the list to the journal's
//! TAKE_SEGMENTS(n, sink, last)*  the segments into ctx1 or segs; the last returns to IDLE
//! ```
//!
//! While the takeover runs, `ctx0` seals the **takeover form** [`Take`]: a
//! stage, which orders the programs, the child's layer and `d_out`, what
//! `TAKE` read of its journal, and the running walk's count and consumer
//! chain. A walk extends a chain of the child's own links over the entries
//! the advice gives (§3.5) and its last call holds it to the journal's
//! chain and count, so the node takes exactly the child's lists, in order.

use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use transcript::{Tag, RATE, WIDTH};
use verifier_core::node::legacy::{closing, NODE_JOURNAL_BYTES};
use verifier_core::{GlobalChallenges, GlobalSponge, ProgramIdentity, Segment, VerifyError};

use super::{Blob, Left, Node, Sink, CLAIM_LANES, RECORD_BYTES};
use crate::builder::{Builder, Class, Lane, Ledger, LANE_BYTES};
use crate::programs::frame::{
    assert_is, blob, enter, leave, seal_lanes, zeros, Context, Cursor, Digest, Record, BLOB, NODE,
    ORDER,
};
use crate::programs::opening::Claim;
use crate::programs::shard::{pack, Batch, Literals};

// -- classes ------------------------------------------------------------------

/// `TAKE`: the journal's words are not the child's public output, the
/// string its context holds the digest of.
pub const JOURNAL: Class = VerifyError::Statement("a child's journal is not its public output");
/// `TAKE`: the child's journal names another admitted list.
pub const JOURNAL_FAM: Class = VerifyError::Statement("a child's journal fam is not the node's");
/// `TAKE`: the child's journal names another layer than its block's.
pub const JOURNAL_LAYER: Class =
    VerifyError::Statement("a child's journal layer is not its block's");
/// `TAKE_CLAIMS`' last call: the claims taken are not the journal's.
pub const CLAIMS_COUNT: Class =
    VerifyError::Statement("a child's claims are not as many as its journal's");
pub const CLAIMS_CHAIN: Class =
    VerifyError::Statement("a child's claims are not its journal's chain");
/// `TAKE_SEGMENTS`' last call: the segments taken are not the journal's.
pub const SEGMENTS_COUNT: Class =
    VerifyError::Statement("a child's segments are not as many as its journal's");
pub const SEGMENTS_CHAIN: Class =
    VerifyError::Statement("a child's segments are not its journal's chain");

/// A walk's entries a call at most (§4.4).
pub const TAKE_MAX: usize = 32;

/// The journal's words: its 572 bytes, four a word.
pub const JOURNAL_WORDS: usize = NODE_JOURNAL_BYTES / 4;

/// The takeover form's stage, its first lane.
pub mod stage {
    /// From `CLOSE(0, NODE)`: `TAKE`.
    pub const TAKE: u64 = 1;
    /// From `TAKE`: `MERGE`.
    pub const MERGE: u64 = 2;
    /// From `MERGE`: the claims' walk.
    pub const CLAIMS: u64 = 3;
    /// From the claims' last call: the segments' walk.
    pub const SEGMENTS: u64 = 4;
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

/// The per-segment checks of a sink into the open context `ctx`
/// (`docs/spec/proof.md` §10.3), with closing's classes: the identity and
/// `glob` the context's (C2); `a` and `h_a` its cursor, which moves to
/// `(b, h_b)` (C3); each string the segment carries not seen before and the
/// context's digest (C4); the products multiplied in (C5).
pub fn sink<B: Builder>(b: &mut B, ctx: &mut Context<B::V>, seg: &Seg<B::V>) {
    // C2.
    b.assert_all_eq(&seg.identity, &ctx.identity, closing::IDENTITY);
    b.assert_all_eq(&seg.glob, &ctx.glob, closing::GLOB);
    // C3.
    // The cursor's seal stands where the record chain stood, until stage
    // 4b's context carries a merged segment (§4.1).
    b.assert_eq(seg.a, ctx.next, closing::RANGE);
    b.assert_all_eq(&seg.w_a, &ctx.chain, closing::CHAIN);
    ctx.next = seg.b;
    ctx.chain = seg.w_b;
    // C4, each string: carried at most once, as its digest.
    let wants = [ctx.d_in, ctx.d_out];
    let classes = [
        [closing::INPUT_ONCE, closing::INPUT],
        [closing::OUTPUT_ONCE, closing::OUTPUT],
    ];
    for (j, [once, wrong]) in classes.into_iter().enumerate() {
        let carried = seg.strings[j];
        let flag = carried[0];
        let both = b.mul(flag, ctx.seen[j]);
        b.assert_zero(both, once);
        for (l, &want) in wants[j].iter().enumerate() {
            let d = b.sub(carried[1 + l], want);
            let y = b.mul(flag, d);
            b.assert_zero(y, wrong);
        }
        ctx.seen[j] = b.add(ctx.seen[j], flag);
    }
    // C5's products.
    ctx.products = [
        b.mul(ctx.products[0], seg.products[0]),
        b.mul(ctx.products[1], seg.products[1]),
    ];
}

/// The segment appended to the node's `segs`, `nsegs` counting it.
pub fn append<B: Builder>(b: &mut B, node: &mut Node<B::V>, seg: &Seg<B::V>) {
    node.segs = segment_link(b, &node.segs, seg);
    let one = b.one();
    node.nsegs = b.add(node.nsegs, one);
}

// -- the takeover form ----------------------------------------------------------

/// The takeover form `ctx0` seals in phase `TAKE`, 45 lanes (§4.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Take<V> {
    pub stage: V,
    /// The child's layer and its journal's digest, from its context.
    pub layer: V,
    pub d_out: Digest<V>,
    /// From `TAKE`: `seal(CLAIM, ρ, s)` of the journal's setup claim, its
    /// counts and its chains.
    pub claim: Digest<V>,
    pub nblocks: V,
    pub blocks: Digest<V>,
    pub nsegs: V,
    pub segs: Digest<V>,
    /// The running walk's entries taken and its consumer chain.
    pub taken: V,
    pub chain: Digest<V>,
}

impl<V: Copy> Take<V> {
    pub const LANES: usize = 5 + 5 * RATE;

    /// Its lanes, every one a base value, in the struct's order.
    pub fn lanes(&self) -> Vec<V> {
        let mut out = vec![self.stage, self.layer];
        out.extend_from_slice(&self.d_out);
        out.extend_from_slice(&self.claim);
        out.push(self.nblocks);
        out.extend_from_slice(&self.blocks);
        out.push(self.nsegs);
        out.extend_from_slice(&self.segs);
        out.push(self.taken);
        out.extend_from_slice(&self.chain);
        debug_assert_eq!(out.len(), Self::LANES);
        out
    }

    /// The form of these 45 lanes.
    pub fn from_lanes(x: &[V]) -> Take<V> {
        assert_eq!(x.len(), Self::LANES, "a takeover form is 45 lanes");
        let d = |at: usize| -> Digest<V> { core::array::from_fn(|j| x[at + j]) };
        Take {
            stage: x[0],
            layer: x[1],
            d_out: d(2),
            claim: d(2 + RATE),
            nblocks: x[2 + 2 * RATE],
            blocks: d(3 + 2 * RATE),
            nsegs: x[3 + 3 * RATE],
            segs: d(4 + 3 * RATE),
            taken: x[4 + 4 * RATE],
            chain: d(5 + 4 * RATE),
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

fn base<V: Copy>(xs: &[V]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Base(x)).collect()
}

/// Enters the ledger in phase `TAKE` and reads the form `ctx0` seals, of
/// stage `stage`.
fn resume<B: Builder>(b: &mut B, ledger: &Ledger, stage: u64) -> (Record<B::V>, B::V, Take<B::V>) {
    let e = enter(b, ledger);
    assert_is(b, e.record.phase, phase::TAKE, ORDER);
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

/// `CLOSE(0, NODE)` (§4.4). Its data: `R`, `ctx0`'s 82 lanes, the node blob.
///
/// The closing checks of a `NODE` context (`node::closing`, C3–C5); then
/// `items` counts the child, `ctx0` becomes the takeover form of the
/// child's layer and `d_out` at stage `TAKE`, and the phase `TAKE`.
pub fn close<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let (mut r, anchor, ctx) = super::closing(b, ledger, 0, NODE);
    let at = RECORD_BYTES + LANE_BYTES * Context::<()>::LANES as u32;
    let mut node = Node::load(b, at, &r.node);
    let one = b.one();
    node.items = b.add(node.items, one);
    r.node = node.seal(b);
    let z = b.zero();
    let t = Take {
        stage: b.base(stage::TAKE),
        layer: ctx.layer,
        d_out: ctx.d_out,
        claim: [z; RATE],
        nblocks: z,
        blocks: [z; RATE],
        nsegs: z,
        segs: [z; RATE],
        taken: z,
        chain: [z; RATE],
    };
    r.phase = b.base(phase::TAKE);
    finish(
        b,
        ledger,
        r,
        anchor,
        &t,
        vec![(Blob::Node, base(&node.lanes()))],
    )
}

// -- TAKE -------------------------------------------------------------------------

/// The lane `lo + 2^32·hi` of two words.
fn lane<B: Builder>(b: &mut B, k32: B::V, ws: &[B::V], at: usize) -> B::V {
    b.muladd(ws[at + 1], k32, ws[at])
}

/// `TAKE` (§4.4). Its data: `R`, the form, the node blob, then the child's
/// journal as its 143 words.
///
/// The words, each below `2^32`, packed into the 82 lanes `append_bytes`
/// absorbs, as `WORDS` packs a window's (20 runs of 7 words and a last of 3,
/// padded with a zero word), and their `PUBLIC_OUTPUT_STREAM` digest held to
/// the child's `d_out` ([`JOURNAL`]). Then its fields, a lane a pair of
/// words: its layer the context's ([`JOURNAL_LAYER`]), its `fam` the node's
/// ([`JOURNAL_FAM`]); its setup claim sealed, its counts and chains kept,
/// and the form at stage `MERGE`.
///
/// A pair of words above `p` makes a lane another field element than the
/// bytes say, but no node writes one: its `FINISH` stores canonical lanes.
pub fn take<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let (r, anchor, mut t) = resume(b, ledger, stage::TAKE);
    let mut cur = Cursor(PAST_TAKE);
    let node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    let ws = b.load(cur.take(JOURNAL_WORDS), JOURNAL_WORDS);

    // Its digest, the output's.
    let mut lit = Literals::new();
    let mut padded = ws.clone();
    padded.push(b.zero());
    let lanes = pack(b, &mut lit, &padded, JOURNAL);
    debug_assert_eq!(lanes.len(), NODE_JOURNAL_BYTES.div_ceil(7));
    let mut sp = b.fresh();
    let len = Lane::Const(Fp::from_u64(NODE_JOURNAL_BYTES as u64));
    b.begin(&mut sp, tags::PUBLIC_OUTPUT_STREAM, len);
    b.absorb(&mut sp, &base(&lanes));
    let d_out = b.digest(sp);
    b.assert_all_eq(&d_out, &t.d_out, JOURNAL);

    // Its fields: layer, fam, the claim, nblocks, nsegs, blocks, segs.
    let k32 = b.base(1 << 32);
    b.assert_eq(ws[0], t.layer, JOURNAL_LAYER);
    let fam: Vec<B::V> = (0..RATE).map(|j| lane(b, k32, &ws, 1 + 2 * j)).collect();
    b.assert_all_eq(&fam, &node.fam, JOURNAL_FAM);
    let at = 1 + 2 * RATE;
    let claim: Vec<B::V> = (0..CLAIM_LANES)
        .map(|j| lane(b, k32, &ws, at + 2 * j))
        .collect();
    let at = at + 2 * CLAIM_LANES;
    let digest = |b: &mut B, from: usize| -> Digest<B::V> {
        let xs: Vec<B::V> = (0..RATE).map(|j| lane(b, k32, &ws, from + 2 * j)).collect();
        core::array::from_fn(|j| xs[j])
    };
    t.claim = b.seal(tags::NODE_SEAL, seal::CLAIM, &claim);
    t.nblocks = ws[at];
    t.nsegs = ws[at + 1];
    t.blocks = digest(b, at + 2);
    t.segs = digest(b, at + 2 + 2 * RATE);
    debug_assert_eq!(at + 2 + 4 * RATE, JOURNAL_WORDS);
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
/// (`batch::take_claim`); the form moves to the claims' walk.
pub fn merge<B: Builder>(b: &mut B, ledger: &Ledger, first: bool) -> Left<B::V> {
    let (mut r, anchor, mut t) = resume(b, ledger, stage::MERGE);
    let mut cur = Cursor(PAST_TAKE);
    let next = Claim::load(b, &mut cur);
    let sealed = seal_lanes(b, seal::CLAIM, &next.lanes());
    b.assert_all_eq(&sealed, &t.claim, BLOB);
    let mut node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    super::batch::take_claim(b, &mut node, next, first, &mut cur);
    r.node = node.seal(b);
    t.stage = b.base(stage::CLAIMS);
    finish(
        b,
        ledger,
        r,
        anchor,
        &t,
        vec![(Blob::Node, base(&node.lanes()))],
    )
}

// -- the walks --------------------------------------------------------------------

/// `TAKE_CLAIMS(n, last)` (§4.4). Its data: `R`, the form, the node blob,
/// then `n` claims of 16 lanes, `(identity, io)`.
///
/// Each claim extends the walk's consumer chain and the node's `blocks`,
/// `nblocks` counting it. The last call holds the walk to the journal's
/// count ([`CLAIMS_COUNT`]) and chain ([`CLAIMS_CHAIN`]) and moves the form
/// to the segments' walk.
pub fn claims<B: Builder>(b: &mut B, ledger: &Ledger, n: usize, last: bool) -> Left<B::V> {
    assert!(
        n <= TAKE_MAX,
        "a walk's call takes at most {TAKE_MAX} entries"
    );
    let (mut r, anchor, mut t) = resume(b, ledger, stage::CLAIMS);
    let mut cur = Cursor(PAST_TAKE);
    let mut node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    let one = b.one();
    for _ in 0..n {
        let claim = b.load(cur.take(2 * RATE), 2 * RATE);
        t.chain = claim_link(b, &t.chain, &claim);
        t.taken = b.add(t.taken, one);
        node.h_end = claim_link(b, &node.h_end, &claim);
        node.nblocks = b.add(node.nblocks, one);
    }
    if last {
        b.assert_eq(t.taken, t.nblocks, CLAIMS_COUNT);
        b.assert_all_eq(&t.chain, &t.blocks, CLAIMS_CHAIN);
        t.stage = b.base(stage::SEGMENTS);
        t.taken = b.zero();
        t.chain = zeros(b);
    }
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

/// What a `TAKE_SEGMENTS` call sinks into.
enum Dest<V> {
    Node(Node<V>),
    Ctx(Context<V>),
}

/// `TAKE_SEGMENTS(n, sink, last)` (§4.4), `sink` `ctx1` or the node's
/// `segs`. Its data: `R`, the form, the node blob (`segs`) or `ctx1`'s 82
/// lanes, then `n` segments of 60 lanes.
///
/// Each segment extends the walk's consumer chain and sinks as `BATCH_END`
/// sinks one: into `ctx1` with the per-segment checks ([`sink`]), or
/// appended to `segs` ([`append`]). The last call holds the walk to the
/// journal's count ([`SEGMENTS_COUNT`]) and chain ([`SEGMENTS_CHAIN`]),
/// clears `ctx0` and returns to `IDLE`.
pub fn segments<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    n: usize,
    to: Sink,
    last: bool,
) -> Left<B::V> {
    assert!(
        n <= TAKE_MAX,
        "a walk's call takes at most {TAKE_MAX} entries"
    );
    assert!(
        matches!(to, Sink::Ctx(1) | Sink::Segs),
        "a child's segments sink into ctx1 or the node's segs"
    );
    let (mut r, anchor, mut t) = resume(b, ledger, stage::SEGMENTS);
    let mut cur = Cursor(PAST_TAKE);
    let mut into = match to {
        Sink::Segs => {
            let node = Node::load(b, cur.offset(), &r.node);
            cur.take(Node::<()>::LANES);
            Dest::Node(node)
        }
        Sink::Ctx(k) => {
            let ctx = Context::load(b, cur.offset());
            cur.take(Context::<()>::LANES);
            let sealed = seal_lanes(b, seal::CONTEXT, &ctx.lanes());
            b.assert_all_eq(&sealed, &r.ctx[k], BLOB);
            Dest::Ctx(ctx)
        }
    };
    let one = b.one();
    for _ in 0..n {
        let seg = Seg::load(b, &mut cur);
        t.chain = segment_link(b, &t.chain, &seg);
        t.taken = b.add(t.taken, one);
        match &mut into {
            Dest::Node(node) => append(b, node, &seg),
            Dest::Ctx(ctx) => sink(b, ctx, &seg),
        }
    }
    let mut blobs = Vec::new();
    match into {
        Dest::Node(node) => {
            r.node = node.seal(b);
            blobs.push((Blob::Node, base(&node.lanes())));
        }
        Dest::Ctx(ctx) => {
            let lanes = ctx.lanes();
            r.ctx[1] = seal_lanes(b, seal::CONTEXT, &lanes);
            blobs.push((Blob::Ctx(1), lanes));
        }
    }
    if !last {
        return finish(b, ledger, r, anchor, &t, blobs);
    }
    b.assert_eq(t.taken, t.nsegs, SEGMENTS_COUNT);
    b.assert_all_eq(&t.chain, &t.segs, SEGMENTS_CHAIN);
    r.ctx[0] = zeros(b);
    r.phase = b.base(phase::IDLE);
    leave(b, ledger, &r, anchor);
    blobs.push((Blob::Ctx(0), Vec::new()));
    Left { record: r, blobs }
}
