//! The node, `docs/spec/recursion.md` §3 and §4: the programs that make the
//! pieces of `programs` one verifier — the slots the image fixes, the
//! ledger's phases and the steps that open, take and close a block — and
//! the node's run without the VM ([`run`], §6.2).
//!
//! ```text
//! START              slot 0: the public input's checks, fam, the frames, Σ_0
//! FLIP               after every phase call: LEDGER_OUT into LEDGER_IN
//! OPEN(k, BASE)      programs::open, phase OPEN_k
//! BATCH_BEGIN        a batch's range, block and h_a from the advice; O1     (batch)
//! SHARD, SHARD_END   programs::shard, while s < b: a shard, then its O2; a public
//! WORDS              window's walk after its SHARD_END
//! ROOT, PROFILE, GROUP(g)*, ROOT_END, FOLD(h)*                               (batch)
//! TERMINAL, RESPONSE*, RESPONSE_END, MERGE                                   (batch)
//! BATCH_END(sink)    the segment held to ctx_k and taken into it, or into segs (batch)
//! CLOSE(k)           a BASE context closed: C3–C5, the block claim
//! OPEN(0, NODE)      programs::open, a child's statement, its input parsed
//! CLOSE(0, NODE)     a child's context closed: C3–C5, then the takeover     (take)
//! TAKE, MERGE        the child's journal, held to its output; its claim     (take)
//! TAKE_CLAIMS*       the child's claims into blocks                         (take)
//! TAKE_SEGMENTS*     the child's segments into ctx1 or segs                 (take)
//! FINISH             slot T − 1: the journal
//! ```
//!
//! Every phase program enters and leaves the ledger as `programs::frame`
//! says; its call's data at `dp` is `R`, then the blobs it reads in the
//! order its doc lists, then its own lanes. The batch blob's later stages
//! and the opening's state between calls are [`batch`]'s.
//!
//! `ctx0` holds a block verified whole here, a base block or a child's, and
//! `ctx1` a base block this node closes from segments (§4.1): `OPEN(1,
//! BASE)`, segments sunk into it by `BATCH_END(1)` or `TAKE_SEGMENTS`, and
//! `CLOSE(1)`. A child's context closes into the takeover ([`take`]).

pub mod batch;
pub mod run;
pub mod take;
pub mod wrap;

use constants::guest_memory::{PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use constants::recursion::NODE_JOURNAL_BYTES;
use constants::recursion::{phase, seal, FAM_MAX, NODE_INPUT_BYTES};
use constants::transcript_tags as tags;
use field::Fp;
use transcript::RATE;
use verifier_core::node::closing;
use verifier_core::VerifyError;

use crate::builder::{At, Builder, Class, Lane, Ledger, LANE_BYTES};
use crate::emit::{Spec, Stores, Target};
use crate::programs::frame::{
    self, assert_is, blob, enter, leave, seal_lanes, zeros, Context, Cursor, Digest, Record, BASE,
    BLOB, ORDER,
};

// -- classes ------------------------------------------------------------------

/// `START`'s refusals of its public input: `NodeInput::from_bytes`'s
/// (`docs/spec/proof.md` §10.5). A node whose input is not one has no proof.
pub const INPUT_LENGTH: Class = VerifyError::Statement("a node's public input is not 1,032 bytes");
pub const LAYER: Class = VerifyError::Statement("a node's layer is not from 1 to 255");
pub const COUNT: Class = VerifyError::Statement("a node's count is not from 1 to 16");
pub const PAST_COUNT: Class = VerifyError::Statement("an identity past a node's count is not zero");
/// `FINISH` of a node that took nothing: no journal claims anything.
pub const NOTHING: Class = VerifyError::Statement("the node verified nothing");
/// `FINISH` of a node with more open segments than a journal lists.
pub const OPEN_SEGMENTS: Class = VerifyError::Statement("a node has more than two open segments");
/// `FINISH` of a node whose claims are not counted below `2^32`.
pub const BLOCKS: Class = VerifyError::Statement("a node's block claims are not below 2^32");

// -- where the image puts things ----------------------------------------------

/// Where a node's image puts what its programs address
/// (`docs/spec/recursion.md` §2.2): `T` frames of 16 bytes from `frames`,
/// and the ledger's two slots. The image (D8) fixes them for a class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub frames: u32,
    pub slots: u32,
    pub ledger: Ledger,
}

impl Layout {
    /// `slots` frames from `frames`, then `LEDGER_IN` and `LEDGER_OUT`, eight
    /// lanes each.
    pub fn after(frames: u32, slots: u32) -> Layout {
        assert!(slots >= 2, "slots 0 and K − 1 are the image's");
        let input = frames + 16 * slots;
        Layout {
            frames,
            slots,
            ledger: frame::ledger(input, input + LANE_BYTES * RATE as u32),
        }
    }

    /// The prover's slots' frames, `1 … T − 2`, as lanes: two a slot.
    pub fn prover_lanes(&self) -> usize {
        2 * (self.slots as usize - 2)
    }
}

/// What a program may store and what its op 0 loads (`docs/spec/recursion.md`
/// §3.2, L2–L5), for the RX back end to hold it to.
pub mod specs {
    use super::*;

    /// A phase program: `Σ` at op 0, `Σ′` at `LEDGER_OUT` its one store.
    pub fn phase(ledger: &Ledger) -> Spec {
        Spec::new(Stores::Phase(Target::anchored(ledger.output, RATE as u32))).loading(ledger.input)
    }

    /// `FLIP`: `LEDGER_OUT` at op 0, stored at `LEDGER_IN`.
    pub fn flip(ledger: &Ledger) -> Spec {
        Spec::new(Stores::Phase(Target::anchored(ledger.input, RATE as u32))).loading(ledger.output)
    }

    /// `START`: the public input at op 0; the prover's frames, exempt from
    /// L5, and `Σ_0`.
    pub fn start(layout: &Layout) -> Spec {
        let frames = Target {
            at: layout.frames + 16,
            lanes: layout.prover_lanes() as u32,
            anchored: false,
        };
        Spec::new(Stores::Last(vec![
            frames,
            Target::anchored(layout.ledger.input, RATE as u32),
        ]))
        .loading(PUBLIC_INPUT_ORIGIN)
    }

    /// `FINISH`: `Σ` at op 0; the journal and its length word.
    pub fn finish(ledger: &Ledger) -> Spec {
        Spec::new(Stores::Last(vec![Target::anchored(
            PUBLIC_OUTPUT_ORIGIN,
            JOURNAL_LANES as u32,
        )]))
        .loading(ledger.input)
    }
}

// -- the windows ----------------------------------------------------------------

/// The public input window's lanes `START` reads: `(length, layer)`, the
/// 16 identities' 128 lanes, `(count, 0)` (`docs/spec/recursion.md` §1.1).
pub const INPUT_LANES: usize = 2 + RATE * FAM_MAX;
/// The public output window's lanes `FINISH` writes: `(length, layer)`,
/// `fam`, the claim's 46, `(nblocks, nsegs)`, `h_start`, `h_end`, `segs`
/// (§1.2): 80.
pub const JOURNAL_LANES: usize = 1 + RATE + CLAIM_LANES + 1 + 3 * RATE;
/// A setup claim's lanes: `ρ`'s 22 values and `s`, two lanes each.
pub const CLAIM_LANES: usize = 2 * (pcs_verify::SETUP_VARS + 1);

// The length word, then the forms, each a whole number of lanes.
const _: () = assert!(4 + NODE_INPUT_BYTES + 4 == LANE_BYTES as usize * INPUT_LANES);
const _: () = assert!(4 + NODE_JOURNAL_BYTES == LANE_BYTES as usize * JOURNAL_LANES);

/// Where a call's data lies past `R`.
pub(crate) const RECORD_BYTES: u32 = LANE_BYTES * Record::<()>::LANES as u32;

// -- the node blob ----------------------------------------------------------------

/// The node blob `N`, 44 lanes (`docs/spec/recursion.md` §3.4), sealed in
/// `R.node`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node<V> {
    pub layer: V,
    pub fam: Digest<V>,
    /// Each `CLOSE` and each `BATCH` sunk into `segs` (§4.4).
    pub items: V,
    /// `seal(CLAIM, ρ, s)` of the running setup claim, 0 before the first.
    pub claim: Digest<V>,
    /// The block claims under the node and its piece of the claims chain,
    /// `h_start` to `h_end`, both 0 where it has none (§1.2).
    pub nblocks: V,
    pub h_start: Digest<V>,
    pub h_end: Digest<V>,
    pub nsegs: V,
    pub segs: Digest<V>,
}

impl<V: Copy> Node<V> {
    pub const LANES: usize = frame::NODE_LANES;

    /// Its lanes in §3.4's order.
    pub fn lanes(&self) -> Vec<V> {
        let mut out = Vec::with_capacity(Self::LANES);
        out.push(self.layer);
        out.extend_from_slice(&self.fam);
        out.push(self.items);
        out.extend_from_slice(&self.claim);
        out.push(self.nblocks);
        out.extend_from_slice(&self.h_start);
        out.extend_from_slice(&self.h_end);
        out.push(self.nsegs);
        out.extend_from_slice(&self.segs);
        out
    }

    /// The blob of these 44 lanes.
    pub fn from_lanes(x: &[V]) -> Node<V> {
        assert_eq!(x.len(), Self::LANES, "a node blob is 44 lanes");
        let d = |at: usize| -> Digest<V> { core::array::from_fn(|j| x[at + j]) };
        Node {
            layer: x[0],
            fam: d(1),
            items: x[1 + RATE],
            claim: d(2 + RATE),
            nblocks: x[2 + 2 * RATE],
            h_start: d(3 + 2 * RATE),
            h_end: d(3 + 3 * RATE),
            nsegs: x[3 + 4 * RATE],
            segs: d(4 + 4 * RATE),
        }
    }

    /// The blob at `dp + at`, held to `sealed`, `R.node`.
    pub fn load<B: Builder<V = V>>(b: &mut B, at: u32, sealed: &Digest<V>) -> Node<V> {
        Node::from_lanes(&blob(b, at, Self::LANES, seal::NODE, sealed))
    }

    /// `seal(NODE, N)`.
    pub fn seal<B: Builder<V = V>>(&self, b: &mut B) -> Digest<V> {
        b.seal(tags::NODE_SEAL, seal::NODE, &self.lanes())
    }
}

/// Where a segment goes (§4.3 item 4, §4.4): into the open block context
/// `ctx_k`, held by the per-segment checks, or appended to the node's
/// `segs`. A program's parameter: the advice picks the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sink {
    Ctx(usize),
    Segs,
}

/// A blob a program rewrote: the node blob, a context, the batch blob, the
/// state the batch blob seals in `B.pending`, or the side blob that state
/// seals in turn, read where it is needed and written once (§4.3): the `B`
/// profile in the stage `GROUPS`, the deferred checks in `RESPONSE`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blob {
    Node,
    Ctx(usize),
    Batch,
    Pending,
    Side,
    /// The cursor's 34 lanes, which ride beside the batch blob under its
    /// `w_s` (§4.1).
    Cursor,
}

/// What a phase program leaves: `R′`, whose seal it stored, and each blob it
/// rewrote, as its seal absorbed it, an empty one cleared. The plan lays them
/// out for the next call; the native run reads them here.
#[derive(Clone, Debug)]
pub struct Left<V> {
    pub record: Record<V>,
    pub blobs: Vec<(Blob, Vec<Lane<V>>)>,
}

fn base_lanes<V: Copy>(xs: &[V]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Base(x)).collect()
}

// -- START, FLIP, FINISH -------------------------------------------------------------

/// `START`, slot 0 (`docs/spec/recursion.md` §4.6), its data pointer
/// `ADVICE_ORIGIN + 4`, the frame list.
///
/// Op 0 loads the public input window (§1.1): `(length, layer)`, the 16
/// identity slots, `(count, 0)`. It holds the length to 1,032, `layer` to
/// `[1, 255]`, `count` to `[1, 16]` (its lane below `2^5`, so the word past
/// the input is 0) and every slot past `count` to zero — slot `j`'s
/// indicator `[j ≥ count]` read from a block of 32 at `j + 16 − count`; takes
/// `fam`; and stores the prover's frames, then `Σ_0` over `R_0`, the `IDLE`
/// phase and the node blob `(layer, fam, 0, …)`.
pub fn start<B: Builder>(b: &mut B, layout: &Layout) {
    let window = b.load(At::Abs(PUBLIC_INPUT_ORIGIN), INPUT_LANES);
    // (length, layer): the layer below 2^8, which makes it the split's high
    // part, and not 0; the length the form's.
    let layer = b.split(window[0], 32, LAYER);
    b.bound(layer, 8, LAYER);
    b.inv(layer, LAYER);
    let len = b.low(window[0], layer, 32);
    assert_is(b, len, NODE_INPUT_BYTES as u64, INPUT_LENGTH);
    // (count, 0): from 1 to 16.
    let count = window[INPUT_LANES - 1];
    b.bound(count, 5, COUNT);
    b.inv(count, COUNT);
    let most = b.base(FAM_MAX as u64);
    let room = b.sub(most, count);
    b.bound(room, 5, COUNT);
    // Every slot past `count` a zero identity.
    let ids = &window[1..1 + RATE * FAM_MAX];
    let past: Vec<B::V> = (0..2 * FAM_MAX)
        .map(|k| b.base((k >= FAM_MAX) as u64))
        .collect();
    let past = b.block(&past);
    for j in 0..FAM_MAX {
        let at = b.base((j + FAM_MAX) as u64);
        let k = b.sub(at, count);
        let beyond = b.read(&past, k, PAST_COUNT);
        for &x in &ids[RATE * j..RATE * (j + 1)] {
            let y = b.mul(beyond, x);
            b.assert_zero(y, PAST_COUNT);
        }
    }
    // fam, the admitted digest (§1.1).
    let mut sp = b.fresh();
    let mut message = vec![count];
    message.extend_from_slice(ids);
    b.append_scalars(&mut sp, tags::ADMITTED, &message);
    let fam = b.digest(sp);
    begin(b, layout, layer, fam);
}

/// `START`'s end, W's too: `R_0`, the `IDLE` phase and the node blob
/// `(layer, fam, 0, …)`; then the stores, the frames and `Σ_0`.
pub(crate) fn begin<B: Builder>(b: &mut B, layout: &Layout, layer: B::V, fam: Digest<B::V>) {
    let z = b.zero();
    let node = Node {
        layer,
        fam,
        items: z,
        claim: [z; RATE],
        nblocks: z,
        h_start: [z; RATE],
        h_end: [z; RATE],
        nsegs: z,
        segs: [z; RATE],
    };
    let record = Record {
        phase: b.base(phase::IDLE),
        node: node.seal(b),
        ctx: [[z; RATE]; 2],
        batch: [z; RATE],
    };
    let sigma = b.seal(layout.ledger.tag, layout.ledger.kind, &record.lanes());
    // The stores, last: the frames, then Σ_0.
    let frames = b.load(At::Dp(0), layout.prover_lanes());
    b.store(layout.frames + 16, &frames);
    b.store(layout.ledger.input, &sigma);
}

/// `FLIP` (`docs/spec/recursion.md` §4.6): the eight lanes at `LEDGER_OUT`,
/// loaded at op 0, stored at `LEDGER_IN`.
pub fn flip<B: Builder>(b: &mut B, ledger: &Ledger) {
    let sigma = b.load(At::Abs(ledger.output), RATE);
    b.store(ledger.input, &sigma);
}

/// `FINISH`, slot `T − 1` (`docs/spec/recursion.md` §4.6). Its data: `R`,
/// the node blob, the running claim's 46 lanes.
///
/// The ledger check; the phase `IDLE`, no context or batch open; `items`
/// nonzero and `nsegs` at most 2; `nblocks` below `2^32`, before it packs
/// it beside `nsegs` into one lane; the running claim held to `N.claim`.
/// Then the journal (§1.2) behind its length word, every lane through the
/// anchor: `(636, layer)`, `fam`, the claim, `(nblocks, nsegs)`, `h_start`,
/// `h_end`, `segs`.
pub fn finish<B: Builder>(b: &mut B, ledger: &Ledger) {
    let (e, node) = closed(b, ledger);
    let two = b.base(u64::from(verifier_core::MAX_OPEN_SEGMENTS));
    let room = b.sub(two, node.nsegs);
    b.bound(room, 2, OPEN_SEGMENTS);
    b.range(node.nblocks, 32, BLOCKS);
    let claim = running_claim(b, &node);

    let k32 = b.base(1 << 32);
    let len = b.base(NODE_JOURNAL_BYTES as u64);
    let mut lanes = vec![b.muladd(node.layer, k32, len)];
    lanes.extend_from_slice(&node.fam);
    lanes.extend_from_slice(&claim);
    lanes.push(b.muladd(node.nsegs, k32, node.nblocks));
    lanes.extend_from_slice(&node.h_start);
    lanes.extend_from_slice(&node.h_end);
    lanes.extend_from_slice(&node.segs);
    debug_assert_eq!(lanes.len(), JOURNAL_LANES);
    let stored: Vec<B::V> = lanes.iter().map(|&x| b.add(x, e.anchor)).collect();
    b.store(PUBLIC_OUTPUT_ORIGIN, &stored);
}

/// `FINISH`'s start, W's too: the ledger check; the phase `IDLE`, no context
/// or batch open; the node blob past `R`, `items` nonzero.
pub(crate) fn closed<B: Builder>(b: &mut B, ledger: &Ledger) -> (frame::Entered<B::V>, Node<B::V>) {
    let e = enter(b, ledger);
    let r = e.record;
    assert_is(b, r.phase, phase::IDLE, ORDER);
    for &x in r.ctx[0].iter().chain(&r.ctx[1]).chain(&r.batch) {
        b.assert_zero(x, ORDER);
    }
    let node = Node::load(b, RECORD_BYTES, &r.node);
    b.inv(node.items, NOTHING);
    (e, node)
}

/// The running claim's lanes past the node blob, sealed as `seal_lanes`
/// seals its values and held to `N.claim`.
pub(crate) fn running_claim<B: Builder>(b: &mut B, node: &Node<B::V>) -> Vec<B::V> {
    let at = RECORD_BYTES + LANE_BYTES * Node::<()>::LANES as u32;
    let claim = b.load(At::Dp(at), CLAIM_LANES);
    let sealed = b.seal(tags::NODE_SEAL, seal::CLAIM, &claim);
    b.assert_all_eq(&sealed, &node.claim, BLOB);
    claim
}

// -- CLOSE ---------------------------------------------------------------------------

/// The empty cursor's seal, `w_0` (`docs/spec/proof.md` §10.1): what a
/// block's merged segment starts from.
pub fn zero_cursor_seal() -> transcript::Digest {
    verifier_core::Cursor::ZERO.seal()
}

/// `CLOSE(1, BASE, first)` (`docs/spec/recursion.md` §4.4,
/// `docs/spec/proof.md` §10.3). Its data: `R`, `ctx1`'s lanes, the node
/// blob, then — for the node's first claim — `h_start`, the claims chain
/// before it.
///
/// The closing checks ([`closing`]); then `(identity, io)` extends the
/// node's claims chain, `h_end ← digest(BLOCK_CLAIM: [h_end, identity,
/// io])`: from the advice's `h_start` where the node has no claim yet
/// (`first`), from its `h_end` where it has some; `nblocks` and `items`
/// count it, and `ctx1` is cleared.
pub fn close<B: Builder>(b: &mut B, ledger: &Ledger, first: bool) -> Left<B::V> {
    let (mut r, anchor, ctx) = closing(b, ledger, 1, BASE);
    let mut cur = Cursor(RECORD_BYTES + LANE_BYTES * Context::<()>::LANES as u32);
    let mut node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    if first {
        b.assert_zero(node.nblocks, ORDER);
        let h = b.load(cur.take(RATE), RATE);
        node.h_start = core::array::from_fn(|j| h[j]);
        node.h_end = node.h_start;
    } else {
        b.inv(node.nblocks, ORDER);
    }
    let mut claim = ctx.identity.to_vec();
    claim.extend_from_slice(&ctx.io);
    node.h_end = take::claim_link(b, &node.h_end, &claim);
    let one = b.one();
    node.nblocks = b.add(node.nblocks, one);
    node.items = b.add(node.items, one);
    r.node = node.seal(b);
    r.ctx[1] = zeros(b);
    leave(b, ledger, &r, anchor);
    Left {
        record: r,
        blobs: vec![
            (Blob::Node, base_lanes(&node.lanes())),
            (Blob::Ctx(1), Vec::new()),
        ],
    }
}

/// `CLOSE(k, kind)`'s entry and its closing checks (`docs/spec/proof.md`
/// §10.3): in phase `IDLE`, the context `ctx_k` seals at `dp + |R|`, of kind
/// `kind`, opened; its merged segment held to the statement's values `OPEN`
/// sealed beside it, with closing's classes — C2, its `identity` and `kt`
/// the recomputed ones; C3, `[0, n)`, starting at `g_0` with the empty
/// cursor and ending at `w_n`, its `glob` the statement's; C4 `GLOBAL` held
/// when it took `io` from the segment's strings; C5, `R_b·P_read =
/// W_b·P_write`, not 0. `R`, the anchor and the context, for the close to
/// finish.
pub(crate) fn closing<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    k: usize,
    kind: u64,
) -> (Record<B::V>, B::V, Context<B::V>) {
    assert!(k < 2, "a node has two block contexts");
    let e = enter(b, ledger);
    let r = e.record;
    assert_is(b, r.phase, phase::IDLE, ORDER);
    let ctx = Context::load(b, RECORD_BYTES);
    let sealed = seal_lanes(b, seal::CONTEXT, &ctx.lanes());
    b.assert_all_eq(&sealed, &r.ctx[k], BLOB);
    assert_is(b, ctx.kind, kind, ORDER);
    assert_is(b, ctx.opened, 1, ORDER);
    let seg = &ctx.seg;

    // C2: the merge is this key's.
    b.assert_all_eq(&seg.identity, &ctx.identity, closing::IDENTITY);
    b.assert_all_eq(&seg.kt, &ctx.kt, closing::KT);
    // C3: [0, n), from g_0 and the empty cursor to w_n, under the
    // statement's glob.
    b.assert_zero(seg.a, closing::RANGE);
    b.assert_eq(seg.b, ctx.n, closing::RANGE);
    b.assert_all_eq(&seg.g_a, &ctx.g_0, closing::START);
    let w_0: Vec<B::V> = zero_cursor_seal()
        .iter()
        .map(|x| b.base(x.to_u64()))
        .collect();
    b.assert_all_eq(&seg.w_a, &w_0, closing::ZERO_CURSOR);
    b.assert_all_eq(&seg.w_b, &ctx.w_n, closing::END_CURSOR);
    b.assert_all_eq(&seg.glob, &ctx.glob, closing::GLOB);
    // C5: `R_b·P_read = W_b·P_write`, not 0.
    let read = b.mul(ctx.factors[1], seg.products[0]);
    let write = b.mul(ctx.factors[0], seg.products[1]);
    b.assert_eq(read, write, closing::UNRECONCILED);
    b.inv(read, closing::UNRECONCILED);
    (r, e.anchor, ctx)
}

/// The running claim's lanes as `FINISH` and `MERGE` read them: `ρ` then
/// `s`, `c0` then `c1` of each.
pub fn claim_lanes(c: &pcs_verify::SetupClaim) -> Vec<Fp> {
    c.rho
        .iter()
        .chain([&c.s])
        .flat_map(|x| [x.c0, x.c1])
        .collect()
}
