//! `BATCH(sink)`, `docs/spec/recursion.md` §4.3: one opening batch `[a, b)`
//! verified as phase programs of the `BATCH` phase, and its segment taken
//! into a block context.
//!
//! The batch blob `B` (`programs::shard::Batch`) is sealed in `R.batch` from
//! `BATCH_BEGIN` to `BATCH_END`. Its stage orders the programs, `B.s` counts
//! within a stage, and `B.pending` seals the state a stage carries between
//! calls, `P`, whose lanes ride beside `B` in the next call's data:
//!
//! ```text
//! stage      programs                  B.s     P                                       side
//! SHARDS     SHARD, WORDS, ROOT        a … b   a public window's walk (programs::shard)
//! SHARD_END  SHARD_END                 a … b   the shard's digest | the walk's seal
//! PROFILE    PROFILE                   a       shape | Positions | the root fold's Pending | χ
//! GROUPS     GROUP(g)*, ROOT_END       a + m   shape | Positions | Pending | consumer χ   F
//!                                              | F's seal
//! FOLDS      FOLD(h)*, TERMINAL        h       class | Passed | the folds' claims so far
//! RESPONSE   RESPONSE*, RESPONSE_END   —       k | the walk (programs::response)        D
//! MERGE      MERGE                     —       the opening's claim (ρ*, s*)
//! END        BATCH_END                 —       none
//! ```
//!
//! In `GROUPS`, `m` counts the marked positions before `g`, and
//! [`Positions`] are `g`, the mask's lanes `ROOT` absorbed as O2a's and the
//! bits the `GROUP`s took, packed alike.
//!
//! `SHARD` moves `SHARDS` to `SHARD_END` and `SHARD_END` back; `ROOT` moves
//! `SHARDS` to `PROFILE`, `PROFILE` to `GROUPS`, `ROOT_END` to `FOLDS`,
//! `TERMINAL` to `RESPONSE`, `RESPONSE_END` to `MERGE` and `MERGE` to `END`.
//! `shape` (the batch shape's digest, of the programs `ROOT`, `PROFILE`,
//! `GROUP` and `ROOT_END` are compiled for), `class` (the root's class, of
//! which the tail is a function, R10) and `k` (the response's fields a lane,
//! which the walk's programs are compiled for) are not lanes of the data:
//! each program seals `P` with its own as constants, so a program of another
//! shape, class or `k` than the one that sealed `P` cannot read it. The
//! mask is data, held to O2a: `ROOT_END` asserts that every position ran,
//! that the bits taken are the lanes `ROOT` absorbed and that `B.s = b`, and
//! holds the chain the `GROUP`s extended to the one the `SHARD`s did (§3.5),
//! each link carrying its shard's kind, so the shards `a … b − 1` are the
//! marked positions, in order, kind by kind (§5.1).
//!
//! The **side** blob rides beside `P`, held to a seal among `P`'s lanes:
//! written once and read unchanged, or read once, it is not sealed again
//! each call (`docs/spec/recursion.md` §6.4). In `GROUPS` it is `F`, the
//! `B` view's run profile `PROFILE` computed, which each `GROUP` reads; in
//! `RESPONSE` it is `D`, the deferred checks `TERMINAL` computed, which
//! `RESPONSE_END` makes.
//!
//! Every batch is grouped by shard (`Grouping::Shard`), a group a position
//! of its shape, so `GROUP(g)` takes the shard at `B.s` where `g` is marked
//! and a padding shard, zeros, where it is not (`docs/spec/proof.md` §5.3).

use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use field::Fp;
use pcs_verify::params::{Grouping, Schedule};
use pcs_verify::relation::Layout;
use transcript::{Digest as LaneDigest, RATE, WIDTH};
use verifier_core::VerifyError;

use super::take::{self, Seg};
use super::{Blob, Left, Node, Sink, RECORD_BYTES};
use crate::builder::{Builder, Class, Lane, Ledger, LANE_BYTES};
use crate::programs::frame::{
    assert_is, enter, leave, seal_lanes, zeros, Context, Cursor, Digest, Record, BLOB, ORDER,
};
use crate::programs::opening::terms::profile_len;
use crate::programs::opening::{self, Claim, Passed, Pending, Plan, Root};
use crate::programs::response::{self, Walk};
use crate::programs::shard::{self, Batch};
use crate::programs::terminal::{self, Term};

/// The batch blob's stages (`docs/spec/recursion.md` §4.3), its first lane.
pub mod stage {
    pub use crate::programs::shard::stage::{SHARDS, SHARD_END};
    /// After `ROOT`: the groups, then `ROOT_END`.
    pub const GROUPS: u64 = 2;
    /// After `ROOT_END`: the tail's levels, then `TERMINAL`.
    pub const FOLDS: u64 = 3;
    /// After `TERMINAL`: the opening's claim, which `MERGE` takes.
    pub const MERGE: u64 = 4;
    /// After `MERGE`: `BATCH_END`.
    pub const END: u64 = 5;
    /// After `ROOT`: the `B` profile, `PROFILE`, then the groups.
    pub const PROFILE: u64 = 7;
    /// After `TERMINAL`: the response's walk, then the merge.
    pub const RESPONSE: u64 = 8;
    /// After an `OPENINGS`: the opening payloads absorbed so far.
    pub const OPENINGS: u64 = 10;
    /// After an `OPENSLICE`: the opening slices, then `ROOT_END(μ)`.
    pub const SLICES: u64 = 11;
}

/// `BATCH_BEGIN`'s refusal of a range no partition makes, `BlockProof::shape`'s
/// and `verify_opening_batch`'s (B3, `Statement`).
pub const BATCH_LEN: Class =
    VerifyError::Statement("an opening batch is empty or longer than MAX_BATCH_SHARDS");
/// `ROOT_END`'s: the claims the groups opened are not the ones the shards
/// left. A native verifier hands the claims over; no step of it refuses this.
pub const CLAIMS: Class = VerifyError::Malformed("the groups' claims are not the shards'");
/// `GROUP`'s, a mask bit not boolean, and `ROOT_END`'s, the bits the groups
/// took not the lanes O2a absorbed. A native verifier reads the mask once;
/// no step of it refuses this.
pub const MASK: Class =
    VerifyError::Malformed("the mask bits the groups took are not the lanes O2a absorbed");
/// `ROOT_END`'s: the mask does not mark `b − a` positions, `B.s ≠ b`.
/// `BatchShape::holds`'s refusal at B3 (`docs/spec/proof.md` §5.3).
pub const MARKED: Class =
    VerifyError::Statement("a batch shape's mask has not one bit set a shard of its batch");

/// Where `B` lies past `R`, and `P` and the data past `B`.
const BATCH_AT: u32 = RECORD_BYTES;
const P_AT: u32 = BATCH_AT + LANE_BYTES * Batch::<()>::LANES as u32;

// -- the constants a stage's programs seal P with ----------------------------------

/// The digest of a batch shape, which `ROOT`, `GROUP` and `ROOT_END` are
/// compiled for: one link of a list over the grouping, the shard count and
/// each shard's kind, `(num_vars, M, W, S)` (§3.5's `LIST`).
pub fn shape_digest(root: &Root) -> LaneDigest {
    let u = |x: u64| Fp::from_u64(x);
    let mut lanes = vec![
        u(match root.grouping {
            Grouping::Shard => 0,
            Grouping::Commitment => 1,
        }),
        u(root.kinds.len() as u64),
    ];
    for k in &root.kinds {
        lanes.push(u(k.num_vars.into()));
        lanes.extend(k.columns.iter().map(|&c| u(c as u64)));
    }
    opening::chain_native(&lanes)
}

/// The root's class `2^μ` of `schedule`, of which every later level and the
/// terminal are functions (`docs/spec/pcs.md` §5, R10).
pub fn root_class(schedule: &Schedule) -> usize {
    Layout::new(&schedule.parts(0)).class()
}

fn consts<V>(xs: &[Fp]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Const(x)).collect()
}

/// What `PROFILE` and `GROUPS` carry of a shape's positions
/// (`docs/spec/recursion.md` §4.3's table): `g`, the next position; the
/// mask's lanes `ROOT` absorbed as O2a's (`BatchShape::mask_lanes`); and the
/// bits the `GROUP`s took, packed alike, position `g` at lane `g / 32`, bit
/// `g mod 32`. `ROOT_END` holds the one to the other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Positions<V> {
    pub g: V,
    pub mask: Vec<V>,
    pub taken: Vec<V>,
}

impl<V: Copy> Positions<V> {
    /// Its lanes: `g`, the mask's, the bits taken; base lanes.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out = vec![Lane::Base(self.g)];
        out.extend(self.mask.iter().chain(&self.taken).map(|&x| Lane::Base(x)));
        out
    }

    /// The positions of `root`'s shape whose lanes lie at the cursor.
    pub fn load<B: Builder<V = V>>(b: &mut B, root: &Root, cur: &mut Cursor) -> Positions<V> {
        let n = opening::mask_lanes(root.kinds.len());
        let xs = b.load(cur.take(1 + 2 * n), 1 + 2 * n);
        Positions {
            g: xs[0],
            mask: xs[1..1 + n].to_vec(),
            taken: xs[1 + n..].to_vec(),
        }
    }
}

/// `P` in `PROFILE` and `GROUPS`: the shape, the positions, the root fold's
/// state, the consumer chain, and in `GROUPS` the seal of `F`, the `B`
/// profile beside it.
fn groups_p<V: Copy>(
    shape: &LaneDigest,
    at: &Positions<V>,
    p: &Pending<V>,
    chi: &Digest<V>,
    profile: Option<&Digest<V>>,
) -> Vec<Lane<V>> {
    let mut out = consts(shape);
    out.extend(at.lanes());
    out.extend(p.lanes());
    out.extend(chi.iter().map(|&x| Lane::Base(x)));
    if let Some(f) = profile {
        out.extend(f.iter().map(|&x| Lane::Base(x)));
    }
    out
}

/// A digest's eight lanes at the cursor.
fn digest_at<B: Builder>(b: &mut B, cur: &mut Cursor) -> Digest<B::V> {
    let xs = b.load(cur.take(RATE), RATE);
    core::array::from_fn(|j| xs[j])
}

/// The side blob's `n` values at the cursor, two lanes each, held to
/// `sealed = seal(BATCH, ·)` of their lanes: absorbed where they lie, each
/// word touched once.
fn side_ext<B: Builder>(b: &mut B, cur: &mut Cursor, n: usize, sealed: &Digest<B::V>) -> Vec<B::V> {
    let mut sp = b.fresh();
    b.absorb(
        &mut sp,
        &[
            Lane::Const(Fp::from_u64(tags::NODE_SEAL)),
            Lane::Const(Fp::from_u64(1 + 2 * n as u64)),
            Lane::Const(Fp::from_u64(seal::BATCH)),
        ],
    );
    let xs = b.absorb_load_ext(&mut sp, cur.take(2 * n), n);
    let d = b.digest(sp);
    b.assert_all_eq(&d, sealed, BLOB);
    xs
}

/// `P` in `RESPONSE`: `w`, a field's bits, then the walk. A walk program
/// of another `w` reads no state this one sealed.
fn response_p<V: Copy>(bits: u32, w: &Walk<V>) -> Vec<Lane<V>> {
    let mut out = consts(&[Fp::from_u64(bits.into())]);
    out.extend(w.lanes());
    out
}

/// `P` in `FOLDS`: the class, what the last fold passed on, the folds'
/// setup claims in transcript order.
fn folds_p<V: Copy>(class: usize, passed: &Passed<V>, claims: &[Claim<V>]) -> Vec<Lane<V>> {
    let mut out = consts(&[Fp::from_u64(class as u64)]);
    out.extend(passed.lanes());
    for c in claims {
        out.extend(c.lanes());
    }
    out
}

/// The lanes `P` lies in, past its constants: what the plan lays out.
fn data_of<V: Copy>(p: Vec<Lane<V>>) -> Vec<Lane<V>> {
    p.into_iter()
        .filter(|l| !matches!(l, Lane::Const(_)))
        .collect()
}

// -- entry and exit ------------------------------------------------------------------

/// Enters the ledger in phase `BATCH` and reads `B` past `R`, held to
/// `R.batch`, its stage `stage` where given.
fn resume<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    stage: Option<u64>,
) -> (Record<B::V>, B::V, Batch<B::V>) {
    let e = enter(b, ledger);
    assert_is(b, e.record.phase, phase::BATCH, ORDER);
    let batch = Batch::load_held(b, BATCH_AT, &e.record.batch, BLOB);
    if let Some(s) = stage {
        assert_is(b, batch.stage, s, ORDER);
    }
    (e.record, e.anchor, batch)
}

/// Holds the lanes `p` to `B.pending`.
fn held<B: Builder>(b: &mut B, p: &[Lane<B::V>], batch: &Batch<B::V>) {
    let sealed = seal_lanes(b, seal::BATCH, p);
    b.assert_all_eq(&sealed, &batch.pending, BLOB);
}

/// Seals `P′` into `B′.pending`, or clears it for `None`.
fn pend<B: Builder>(
    b: &mut B,
    batch: &mut Batch<B::V>,
    p: Option<Vec<Lane<B::V>>>,
) -> (Blob, Vec<Lane<B::V>>) {
    match p {
        Some(p) => {
            batch.pending = seal_lanes(b, seal::BATCH, &p);
            (Blob::Pending, data_of(p))
        }
        None => {
            batch.pending = zeros(b);
            (Blob::Pending, Vec::new())
        }
    }
}

/// Seals `B′` into `R′.batch` and leaves the ledger.
fn finish<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    mut record: Record<B::V>,
    anchor: B::V,
    batch: &Batch<B::V>,
    mut blobs: Vec<(Blob, Vec<Lane<B::V>>)>,
) -> Left<B::V> {
    let lanes = batch.lanes();
    record.batch = seal_lanes(b, seal::BATCH, &lanes);
    leave(b, ledger, &record, anchor);
    blobs.push((Blob::Batch, lanes));
    Left { record, blobs }
}

fn set<B: Builder>(b: &mut B, x: u64) -> B::V {
    b.base(x)
}

// -- BATCH_BEGIN ---------------------------------------------------------------------

/// `BATCH_BEGIN(K)` (§4.3 item 1), `K` the table's batch bound. Its data:
/// `R`, then the block's `identity` and key root `kt`, `glob` (six values,
/// two lanes each), `a` and `b`, the global sponge at `a` (its position,
/// then its 16 lanes) and the cursor's 34 lanes at `a`.
///
/// In phase `IDLE` with no batch open: `a` and `b` below `2^32` and
/// `0 < b − a ≤ K`; `w_a`, the cursor's seal; O1 into a fresh batch
/// transcript; the batch blob of the shards' stage at `s = a`, the walk's
/// state at `a` both its start and its own, products 1, nothing else; the
/// cursor's lanes beside it. Nothing it reads is held here: closing holds
/// the segment (§4.4).
pub fn batch_begin<B: Builder>(b: &mut B, ledger: &Ledger, k: usize) -> Left<B::V> {
    let e = enter(b, ledger);
    let mut r = e.record;
    assert_is(b, r.phase, phase::IDLE, ORDER);
    for &x in &r.batch {
        b.assert_zero(x, ORDER);
    }
    let mut cur = Cursor(RECORD_BYTES);
    let head = b.load(cur.take(2 * RATE), 2 * RATE);
    let glob = b.load_ext(cur.take(12), 6);
    let ends = b.load(cur.take(2), 2);
    let g_a = b.load(cur.take(1 + WIDTH), 1 + WIDTH);
    let cursor = b.load(cur.take(shard::CURSOR_LANES), shard::CURSOR_LANES);
    let (a, end) = (ends[0], ends[1]);
    b.range(a, 32, BATCH_LEN);
    b.range(end, 32, BATCH_LEN);
    let one = b.one();
    let n = b.sub(end, a);
    let short = b.sub(n, one);
    b.bound(short, 32, BATCH_LEN);
    let most = b.base(k as u64);
    let room = b.sub(most, n);
    b.bound(room, 32, BATCH_LEN);
    let lanes: Vec<Lane<B::V>> = cursor.iter().map(|&x| Lane::Base(x)).collect();
    let w_a = seal_lanes(b, seal::CURSOR, &lanes);

    let mut sp = b.fresh();
    opening::o1(b, &mut sp, glob[5], a, end);
    let sponge = shard::park(b, sp);
    let z = b.zero();
    let digest = |xs: &[B::V]| -> Digest<B::V> { core::array::from_fn(|j| xs[j]) };
    let g_a: [B::V; 1 + WIDTH] = core::array::from_fn(|j| g_a[j]);
    let batch = Batch {
        stage: set(b, stage::SHARDS),
        a,
        b: end,
        s: a,
        identity: digest(&head),
        kt: digest(&head[RATE..]),
        glob: core::array::from_fn(|j| glob[j]),
        g_a,
        g_s: g_a,
        w_a,
        w_s: w_a,
        products: [one, one],
        claims: [z; RATE],
        totals: [z; crate::programs::opening::generic::RUNNING_LANES],
        strings: [[z; 1 + RATE]; 2],
        pending: [z; RATE],
        sponge,
    };
    r.phase = set(b, phase::BATCH);
    finish(b, ledger, r, e.anchor, &batch, vec![(Blob::Cursor, lanes)])
}

// -- the opening ---------------------------------------------------------------------

/// `ROOT(𝔰)` of the batch shape `root`, the batch transcript at `at`. Its
/// data: `R`, `B`, the mask's `⌈G/32⌉` lanes, then the root fold's messages
/// (`opening::root`).
///
/// `opening::root_entry` holds `B` at the shards' end; O2a, `G` and the
/// kinds constants and the mask's lanes the data's (`opening::o2a`); then
/// the root fold's messages; the transcript is parked in `B`, `B.s` set to
/// `a`, and `P` is the positions from `g = 0`, the mask's lanes, no bit
/// taken, and the root fold's state with an empty consumer chain, for
/// `PROFILE`.
pub fn root<B: Builder>(b: &mut B, ledger: &Ledger, root: &Root, at: u8) -> Left<B::V> {
    assert_eq!(
        root.grouping,
        Grouping::Shard,
        "a node's batches are grouped by shard"
    );
    let (r, anchor, mut batch) = resume(b, ledger, None);
    let mut sp = opening::root_entry(b, &batch, at);
    let mut cur = Cursor(P_AT);
    let mask = opening::o2a(b, root, &mut sp, &mut cur);
    let p = opening::root(b, root, &mut sp, &mut cur);
    batch.sponge = shard::park(b, sp);
    batch.stage = set(b, stage::PROFILE);
    batch.s = batch.a;
    let zero = b.zero();
    let positions = Positions {
        g: zero,
        taken: vec![zero; mask.len()],
        mask,
    };
    let chi = zeros(b);
    let pending = pend(
        b,
        &mut batch,
        Some(groups_p(&shape_digest(root), &positions, &p, &chi, None)),
    );
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `PROFILE(𝔰)` of the batch shape `root` (§6.4 item 3). Its data: `R`,
/// `B`, `P` (the positions, the root fold's state, then the consumer chain).
///
/// After `ROOT`: `F`, the `B` view's run profile at the root's `ρ` and `r₂`
/// (`opening::profile`), as long as the shape's longest group view; its
/// seal joins `P` and its lanes ride beside it, the stage `GROUPS`.
pub fn profile<B: Builder>(b: &mut B, ledger: &Ledger, root: &Root) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::PROFILE));
    let shape = shape_digest(root);
    let mut cur = Cursor(P_AT);
    let positions = Positions::load(b, root, &mut cur);
    let p = Pending::load(b, &root.plan, &mut cur);
    let chi = digest_at(b, &mut cur);
    held(b, &groups_p(&shape, &positions, &p, &chi, None), &batch);

    let f = opening::profile(b, root, &p);
    let side: Vec<Lane<B::V>> = f.iter().map(|&x| Lane::Ext(x)).collect();
    let sealed = seal_lanes(b, seal::BATCH, &side);
    batch.stage = set(b, stage::GROUPS);
    let pending = pend(
        b,
        &mut batch,
        Some(groups_p(&shape, &positions, &p, &chi, Some(&sealed))),
    );
    finish(
        b,
        ledger,
        r,
        anchor,
        &batch,
        vec![pending, (Blob::Side, side)],
    )
}

/// `GROUP(𝔰, g)`, position `g` of the batch shape `root`. Its data: `R`,
/// `B`, `P` (the positions, the root fold's state, the consumer chain, `F`'s
/// seal), `F`, then the mask bit `m_g`, the position's point, values and
/// commitments' payloads (`opening::group_with`).
///
/// At `P.g = g`, which moves to `g + 1`: `m_g` boolean, added to the bits
/// taken at lane `g / 32` as `m_g·2^(g mod 32)`; the position's terms added
/// to the root fold's sums, its `B` view's run profile read from `F`, held
/// to its seal. A marked position is the shard at `B.s`: its link, `κ_g`
/// its kind, extends the consumer chain (§3.5) and `B.s` moves on. A padding
/// position's point, values and payloads are held to zero
/// (`opening::hold_padding`), and it extends no link and leaves `B.s`.
pub fn group<B: Builder>(b: &mut B, ledger: &Ledger, root: &Root, g: usize) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::GROUPS));
    let shape = shape_digest(root);
    let mut cur = Cursor(P_AT);
    let mut positions = Positions::load(b, root, &mut cur);
    let mut p = Pending::load(b, &root.plan, &mut cur);
    let chi = digest_at(b, &mut cur);
    let sealed = digest_at(b, &mut cur);
    held(
        b,
        &groups_p(&shape, &positions, &p, &chi, Some(&sealed)),
        &batch,
    );
    let f = side_ext(b, &mut cur, profile_len(&root.plan), &sealed);
    assert_is(b, positions.g, g as u64, ORDER);
    let one = b.one();
    positions.g = b.add(positions.g, one);

    // The mask bit, boolean, taken at its lane.
    let m = b.load(cur.take(1), 1)[0];
    let mm = b.mul(m, m);
    b.assert_eq(mm, m, MASK);
    let weight = b.base(1 << (g % 32));
    positions.taken[g / 32] = b.muladd(m, weight, positions.taken[g / 32]);

    let (shard_of, _) = root.commitments(g);
    let read = opening::group_with(b, root, g, &mut p, Some(&f), &mut cur);
    opening::hold_padding(b, root, g, m, &read);
    // χ′ = χ + m·(link − χ) and s′ = s + m: a marked position's link and
    // its shard counted, a padding position's neither.
    let link = opening::claim_link(b, &chi, batch.s, &root.kinds[shard_of], &read);
    let chi: Digest<B::V> = core::array::from_fn(|j| {
        let d = b.sub(link[j], chi[j]);
        b.muladd(m, d, chi[j])
    });
    batch.s = b.add(batch.s, m);
    let pending = pend(
        b,
        &mut batch,
        Some(groups_p(&shape, &positions, &p, &chi, Some(&sealed))),
    );
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `ROOT_END(𝔰)` of the batch shape `root`. Its data: `R`, `B`, `P`.
///
/// Every position ran (`P.g = G`), the bits taken are the mask's lanes O2a
/// absorbed, and the mask marked `b − a` of them (`B.s = b`); the root
/// fold's last checks (`opening::root_end`); the consumer chain is the
/// producer's, `B.claims` (§3.5): the shards `a … b − 1` are the marked
/// positions, in order, kind by kind. `P` becomes the class, the root's pass
/// and its setup claim, `B.s` the next level, 1, and the side blob `F` is
/// done with.
pub fn root_end<B: Builder>(b: &mut B, ledger: &Ledger, root: &Root) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::GROUPS));
    let mut cur = Cursor(P_AT);
    let positions = Positions::load(b, root, &mut cur);
    let p = Pending::load(b, &root.plan, &mut cur);
    let chi = digest_at(b, &mut cur);
    let sealed = digest_at(b, &mut cur);
    held(
        b,
        &groups_p(&shape_digest(root), &positions, &p, &chi, Some(&sealed)),
        &batch,
    );
    assert_is(b, positions.g, root.kinds.len() as u64, ORDER);
    b.assert_all_eq(&positions.taken, &positions.mask, MASK);
    b.assert_eq(batch.s, batch.b, MARKED);

    let (passed, claim) = opening::root_end(b, root, &p);
    b.assert_all_eq(&chi, &batch.claims, CLAIMS);
    batch.stage = set(b, stage::FOLDS);
    batch.s = set(b, 1);
    let class = root_class(&root.plan.schedule);
    let pending = pend(b, &mut batch, Some(folds_p(class, &passed, &[claim])));
    finish(
        b,
        ledger,
        r,
        anchor,
        &batch,
        vec![pending, (Blob::Side, Vec::new())],
    )
}

/// `FOLD(h)`, level `h ≥ 1` of `schedule`'s tail, the batch transcript at
/// `at`. Its data: `R`, `B`, `P` (the last fold's pass, then the `h` claims
/// so far), then the level's input payloads and messages (`opening::fold`).
pub fn fold<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    schedule: &Schedule,
    h: usize,
    at: u8,
) -> Left<B::V> {
    assert!(h >= 1, "FOLD is a later level's");
    let plan = Plan::new(schedule.clone(), h);
    let vars = Plan::new(schedule.clone(), h - 1).mu();
    let class = root_class(schedule);
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::FOLDS));
    let mut cur = Cursor(P_AT);
    let prev = Passed::load(b, vars, false, &mut cur);
    let mut claims: Vec<Claim<B::V>> = (0..h).map(|_| Claim::load(b, &mut cur)).collect();
    held(b, &folds_p(class, &prev, &claims), &batch);
    assert_is(b, batch.s, h as u64, ORDER);

    let mut sp = shard::resume(b, &batch.sponge, at);
    let (passed, claim) = opening::fold(b, &plan, &mut sp, &prev, &mut cur);
    batch.sponge = shard::park(b, sp);
    claims.push(claim);
    batch.s = set(b, h as u64 + 1);
    let pending = pend(b, &mut batch, Some(folds_p(class, &passed, &claims)));
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `TERMINAL` of `schedule`'s terminal class, the batch transcript at `at`.
/// Its data: `R`, `B`, `P` (the last fold's pass and every fold's claim),
/// then the terminal's images and messages, its response's lanes but not
/// their fields, and the merge's (`terminal::split`,
/// `terminal::merge_split`).
///
/// After every level (`B.s` the folds' count): the terminal, its response's
/// lanes absorbed and left to the walk (§6.4 item 2), then the merge of the
/// proof's claims, every fold's and the terminal's, to `(ρ*, s*)`. Every
/// check after the response, the merge's among them, is deferred: `D`, the
/// side blob, holds them and the merged claim, `P` the walk's state at its
/// start, sealed with the response's `k`; the stage `RESPONSE`. The batch
/// transcript ends here.
pub fn terminal<B: Builder>(b: &mut B, ledger: &Ledger, schedule: &Schedule, at: u8) -> Left<B::V> {
    let term = Term::new(schedule);
    let class = root_class(schedule);
    let (bits, _, _) = term.lanes();
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::FOLDS));
    let mut cur = Cursor(P_AT);
    assert_eq!(
        Plan::new(schedule.clone(), term.folds - 1).successor(),
        (term.blocks(), term.tm.n_a * term.tm.d_a),
        "the terminal's images are the final fold's successor's payloads"
    );
    let last = Passed::load(b, term.vars(), true, &mut cur);
    let mut claims: Vec<Claim<B::V>> = (0..term.folds).map(|_| Claim::load(b, &mut cur)).collect();
    held(b, &folds_p(class, &last, &claims), &batch);
    assert_is(b, batch.s, term.folds as u64, ORDER);

    let sp = shard::resume(b, &batch.sponge, at);
    let (split, mut sp) = terminal::split(b, &term, sp, &last, &mut cur);
    claims.push(split.claim.clone());
    let (merged, closes) = terminal::merge_split(b, &mut sp, &claims, &mut cur);
    drop(sp);
    let mut deferred = split.deferred;
    deferred.merge = closes;
    deferred.claim = merged;
    let mut walk = split.walk;
    walk.deferred = deferred.seal(b);
    let z = b.zero();
    batch.sponge = [z; 1 + WIDTH];
    batch.stage = set(b, stage::RESPONSE);
    let pending = pend(b, &mut batch, Some(response_p(bits, &walk)));
    finish(
        b,
        ledger,
        r,
        anchor,
        &batch,
        vec![pending, (Blob::Side, deferred.lanes())],
    )
}

/// `RESPONSE(w, n)`, a piece of the response's walk (§6.4 item 2). Its
/// data: `R`, `B`, `P` (the walk's state), then the piece's `n` lanes and,
/// for a field below 16 bits, their `k` fields each (`response::piece`).
///
/// In the stage `RESPONSE`, `P` sealed with `w`: the lanes absorbed into the
/// transcript the walk carries, each taken apart into its fields, their
/// chunks weighed into the walk's sums.
pub fn response<B: Builder>(b: &mut B, ledger: &Ledger, bits: u32, n: usize) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::RESPONSE));
    let mut cur = Cursor(P_AT);
    let mut walk = Walk::load(b, &mut cur);
    held(b, &response_p(bits, &walk), &batch);
    response::piece(b, bits, n, &mut walk, &mut cur);
    let pending = pend(b, &mut batch, Some(response_p(bits, &walk)));
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `RESPONSE_END(w, r)`, the walk's end (§6.4 item 2). Its data: `R`, `B`,
/// `P` (the walk's state), `D` (the deferred checks, held to their seal in
/// `P`), then the last lanes and, for a field below 16 bits, their fields
/// (`response::end`).
///
/// The last `r` chunks and the tail; the walk's transcript held to the one
/// `TERMINAL` absorbed; then the deferred checks in `verify`'s order. `P`
/// becomes the merged claim `(ρ*, s*)`, the stage `MERGE`, and the side blob
/// is done with.
pub fn response_end<B: Builder>(b: &mut B, ledger: &Ledger, bits: u32, r: usize) -> Left<B::V> {
    let (rec, anchor, mut batch) = resume(b, ledger, Some(stage::RESPONSE));
    let mut cur = Cursor(P_AT);
    let mut walk = Walk::load(b, &mut cur);
    held(b, &response_p(bits, &walk), &batch);
    let claim = response::end(b, bits, r, &mut walk, &mut cur);
    batch.stage = set(b, stage::MERGE);
    let pending = pend(b, &mut batch, Some(claim.lanes()));
    finish(
        b,
        ledger,
        rec,
        anchor,
        &batch,
        vec![pending, (Blob::Side, Vec::new())],
    )
}

/// `MERGE(first)` (§4.5). Its data: `R`, `B`, `P` (the opening's claim
/// `(ρ*, s*)`), the node blob, then — but for the node's first claim — the
/// running claim and the merge's rounds and `s*` (`terminal::merge_pair`).
///
/// The node's first claim (`first`, the node blob holding none) becomes its
/// running claim with no merge; any later one is merged into it, a false
/// close refused as `terminal::MERGE`, "the merge does not close". The batch
/// moves to its end.
pub fn merge<B: Builder>(b: &mut B, ledger: &Ledger, first: bool) -> Left<B::V> {
    let (mut r, anchor, mut batch) = resume(b, ledger, Some(stage::MERGE));
    let mut cur = Cursor(P_AT);
    let next = Claim::load(b, &mut cur);
    held(b, &next.lanes(), &batch);
    let mut node = Node::load(b, cur.offset(), &r.node);
    cur.take(Node::<()>::LANES);
    take_claim(b, &mut node, next, first, &mut cur);
    r.node = node.seal(b);
    batch.stage = set(b, stage::END);
    let pending = pend(b, &mut batch, None);
    let lanes = node.lanes().iter().map(|&x| Lane::Base(x)).collect();
    finish(
        b,
        ledger,
        r,
        anchor,
        &batch,
        vec![pending, (Blob::Node, lanes)],
    )
}

/// `MERGE`'s core (§4.5), the batch's and the takeover's: `next` becomes
/// the node blob's running claim, as its first (`first`, `N.claim` held 0)
/// or merged into the running one at the cursor — its lanes, held to
/// `N.claim`, then the merge's rounds and `s*` (`terminal::merge_pair`).
pub(crate) fn take_claim<B: Builder>(
    b: &mut B,
    node: &mut Node<B::V>,
    next: Claim<B::V>,
    first: bool,
    cur: &mut Cursor,
) {
    let merged = if first {
        for &x in &node.claim {
            b.assert_zero(x, ORDER);
        }
        next
    } else {
        let running = Claim::load(b, cur);
        let sealed = seal_lanes(b, seal::CLAIM, &running.lanes());
        b.assert_all_eq(&sealed, &node.claim, BLOB);
        terminal::merge_pair(b, &running, &next, cur)
    };
    node.claim = seal_lanes(b, seal::CLAIM, &merged.lanes());
}

// -- BATCH_END -----------------------------------------------------------------------

/// `BATCH_END(k)`, the sink `ctx_k` (§4.3 item 4, `docs/spec/proof.md`
/// §10.3's per-segment checks). Its data: `R`, `B`, `ctx_k`'s 82 lanes.
///
/// The batch at its end; its segment — the block's `identity` and `glob`,
/// `[a, b)`, `h_a` to `h_b`, the products, the strings — taken into the open
/// context: the identity and `glob` the context's (C2); `a` and `h_a` its
/// cursor, which moves to `(b, h_b)` (C3); each string the segment carries
/// not seen before and the context's digest (C4); the products multiplied
/// in (C5). The batch closes and the phase returns to `IDLE`.
pub fn batch_end<B: Builder>(b: &mut B, ledger: &Ledger, k: usize) -> Left<B::V> {
    assert!(k < 2, "a node has two block contexts");
    let (mut r, anchor, batch) = resume(b, ledger, Some(stage::END));
    let mut ctx = Context::load(b, P_AT);
    let sealed = seal_lanes(b, seal::CONTEXT, &ctx.lanes());
    b.assert_all_eq(&sealed, &r.ctx[k], BLOB);
    // C2 to C5's per-segment checks.
    take::sink(b, &mut ctx, &Seg::of(&batch));

    let lanes = ctx.lanes();
    r.ctx[k] = seal_lanes(b, seal::CONTEXT, &lanes);
    r.batch = zeros(b);
    r.phase = set(b, phase::IDLE);
    leave(b, ledger, &r, anchor);
    Left {
        record: r,
        blobs: vec![
            (Blob::Ctx(k), lanes),
            (Blob::Batch, Vec::new()),
            (Blob::Pending, Vec::new()),
        ],
    }
}

/// `BATCH_END(segs)` (§4.3 item 4). Its data: `R`, `B`, the node blob.
///
/// The batch at its end; its segment — the block's `identity` and `glob`,
/// `[a, b)`, `h_a` to `h_b`, the products, the strings — appended to the
/// node's `segs` as its 60 lanes (`docs/spec/proof.md` §10.2), `nsegs` and
/// `items` counting it. Nothing holds it here: a closing holds it later
/// (§4.4). The batch closes and the phase returns to `IDLE`.
pub fn batch_end_segs<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let (mut r, anchor, batch) = resume(b, ledger, Some(stage::END));
    let mut node = Node::load(b, P_AT, &r.node);
    take::append(b, &mut node, &Seg::of(&batch));
    let one = b.one();
    node.items = b.add(node.items, one);
    r.node = node.seal(b);
    r.batch = zeros(b);
    r.phase = set(b, phase::IDLE);
    leave(b, ledger, &r, anchor);
    Left {
        record: r,
        blobs: vec![
            (
                Blob::Node,
                node.lanes().into_iter().map(Lane::Base).collect(),
            ),
            (Blob::Batch, Vec::new()),
            (Blob::Pending, Vec::new()),
        ],
    }
}

/// `BATCH_END(sink)`: [`batch_end`] into `ctx_k`, or [`batch_end_segs`].
pub fn batch_end_to<B: Builder>(b: &mut B, ledger: &Ledger, sink: Sink) -> Left<B::V> {
    match sink {
        Sink::Ctx(k) => batch_end(b, ledger, k),
        Sink::Segs => batch_end_segs(b, ledger),
    }
}

// -- the generic opening (docs/spec/recursion.md §4.3 item 3, §5.1) --------------------

use crate::programs::opening::generic::{
    self as gen, group_kappa, open_slice, root_end_mu, root_mu, GPending, Gen, KindAt, Running,
};
use pcs_verify::params::{Level, D_F2};

/// What every generic root program of a table is fixed at: a root level
/// (any supported kind's), the table's longest `μ` and `ρ`, its longest fold
/// digits, its `B` profile's length, its largest rank's `D` profile length,
/// and the plan whose level `PROFILE` reads (any root's).
#[derive(Clone, Debug)]
pub struct Generic {
    pub root: Level,
    pub mu_max: usize,
    pub rho_max: usize,
    pub fold_digits: usize,
    pub profile: usize,
    pub fd: usize,
    pub plan: Plan,
}

impl Generic {
    fn gen<B: Builder>(&self, b: &mut B, p: &GPending<B::V>) -> Gen<B::V, B::Block> {
        Gen::new(
            b,
            &self.root,
            self.mu_max,
            self.rho_max,
            self.fold_digits,
            p.alpha,
            &p.r2,
            &p.tau1,
            &p.claim.rho,
        )
    }
}

/// `P` in `OPENINGS`: the payloads absorbed and their chain.
fn openings_p<V: Copy>(count: V, chi: &Digest<V>) -> Vec<Lane<V>> {
    let mut out = vec![Lane::Base(count)];
    out.extend(chi.iter().map(|&x| Lane::Base(x)));
    out
}

/// `P` in `PROFILE`, `GROUPS` and `SLICES`: `μ`, the root's state, the
/// consumer chain and, from `GROUPS` on, the seals of `F` and `F_D`, the
/// side blob's two profiles.
fn gen_p<V: Copy>(
    mu: V,
    p: &GPending<V>,
    chi: &Digest<V>,
    seals: Option<&(Digest<V>, Digest<V>)>,
) -> Vec<Lane<V>> {
    let mut out = vec![Lane::Base(mu)];
    out.extend(p.lanes());
    out.extend(chi.iter().map(|&x| Lane::Base(x)));
    if let Some((f, fd)) = seals {
        out.extend(f.iter().chain(fd).map(|&x| Lane::Base(x)));
    }
    out
}

/// [`gen_p`]'s lanes at the cursor.
type GenP<V> = (V, GPending<V>, Digest<V>, Option<(Digest<V>, Digest<V>)>);

fn load_gen_p<B: Builder>(b: &mut B, g: &Generic, cur: &mut Cursor, seals: bool) -> GenP<B::V> {
    let mu = b.load(cur.take(1), 1)[0];
    let p = GPending::load(b, cur, g.mu_max, g.rho_max);
    let chi = digest_at(b, cur);
    let seals = seals.then(|| (digest_at(b, cur), digest_at(b, cur)));
    (mu, p, chi, seals)
}

/// `OPENINGS(at, n)`: `n` opening payloads into the batch transcript at
/// `at`, linked into their chain; the first from the shards' end, `B.s = b`
/// and no walk pending, the rest from `OPENINGS`. Its data: `R`, `B`, `P`
/// but in the first, then the payloads.
pub fn openings<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    at: u8,
    n: usize,
    first: bool,
) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, None);
    let mut cur = Cursor(P_AT);
    let (count, chi) = match first {
        true => {
            assert_is(b, batch.stage, stage::SHARDS, ORDER);
            b.assert_eq(batch.s, batch.b, ORDER);
            let none = zeros(b);
            b.assert_all_eq(&batch.pending, &none, ORDER);
            (b.zero(), zeros(b))
        }
        false => {
            assert_is(b, batch.stage, stage::OPENINGS, ORDER);
            let count = b.load(cur.take(1), 1)[0];
            let chi = digest_at(b, &mut cur);
            held(b, &openings_p(count, &chi), &batch);
            (count, chi)
        }
    };
    let mut sp = shard::resume(b, &batch.sponge, at);
    let chi = gen::openings(b, &mut sp, &mut cur, chi, n, D_F2);
    batch.sponge = shard::park(b, sp);
    let k = b.base(n as u64);
    let count = b.add(count, k);
    batch.stage = set(b, stage::OPENINGS);
    let pending = pend(b, &mut batch, Some(openings_p(count, &chi)));
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `ROOT(μ, at)`, `plan` any batch's root at `μ`, `band` the class set's
/// `ρ` at `μ`: the root fold's messages after its payloads, the layout from
/// `B`'s totals, every payload absorbed (the count `OPENINGS` kept is the
/// opening's slices); `P` the root's state, for `PROFILE`.
pub fn root_mu_phase<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    g: &Generic,
    plan: &Plan,
    at: u8,
    band: (usize, usize),
) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::OPENINGS));
    let mut cur = Cursor(P_AT);
    let count = b.load(cur.take(1), 1)[0];
    let chi = digest_at(b, &mut cur);
    held(b, &openings_p(count, &chi), &batch);
    let mut sp = shard::resume(b, &batch.sponge, at);
    let totals = Running::of_lanes(&batch.totals);
    let mut p = root_mu(
        b, plan, &mut sp, &mut cur, &totals, band, g.mu_max, g.rho_max,
    );
    b.assert_eq(count, p.starts.matrix.slices, ORDER);
    p.opens = chi;
    batch.sponge = shard::park(b, sp);
    batch.stage = set(b, stage::PROFILE);
    batch.s = batch.a;
    let mu = b.base(plan.mu() as u64);
    let none = zeros(b);
    let pending = pend(b, &mut batch, Some(gen_p(mu, &p, &none, None)));
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `PROFILE`: the `B` and `D` profiles at the root's `ρ` and `r₂`, once a
/// root, sealed in `P` and laid beside it, `F` then `F_D`, as the side blob.
pub fn profile_generic<B: Builder>(b: &mut B, ledger: &Ledger, g: &Generic) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::PROFILE));
    let mut cur = Cursor(P_AT);
    let (mu, p, chi, _) = load_gen_p(b, g, &mut cur, false);
    held(b, &gen_p(mu, &p, &chi, None), &batch);
    let f = crate::programs::opening::terms::profile(b, &g.plan, &p.claim.rho, &p.r2, g.profile);
    let fd = g.gen(b, &p).profile_d(b);
    assert_eq!(fd.len(), g.fd, "the D profile's length is the table's");
    let side: Vec<Lane<B::V>> = f.iter().chain(&fd).map(|&x| Lane::Ext(x)).collect();
    let f_seal = seal_lanes(b, seal::BATCH, &side[..f.len()]);
    let fd_seal = seal_lanes(b, seal::BATCH, &side[f.len()..]);
    batch.stage = set(b, stage::GROUPS);
    batch.s = batch.a;
    let pending = pend(
        b,
        &mut batch,
        Some(gen_p(mu, &p, &chi, Some(&(f_seal, fd_seal)))),
    );
    finish(
        b,
        ledger,
        r,
        anchor,
        &batch,
        vec![pending, (Blob::Side, side)],
    )
}

/// `GROUP(κ)`: the shard at `B.s < b`, of kind `k`, its group's terms added
/// and its consumer link taken. Its data: `R`, `B`, `P`, `F` and `F_D` (the
/// side blob; `F` read and held to its seal), then the group's point,
/// values and payloads.
pub fn group_generic<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    g: &Generic,
    k: &KindAt,
) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::GROUPS));
    let mut cur = Cursor(P_AT);
    let (mu, mut p, chi, seals) = load_gen_p(b, g, &mut cur, true);
    let seals = seals.expect("GROUPS' state holds the profiles' seals");
    held(b, &gen_p(mu, &p, &chi, Some(&seals)), &batch);
    let one = b.one();
    let left = b.sub(batch.b, batch.s);
    let left = b.sub(left, one);
    b.bound(left, 32, ORDER);
    let f = side_ext(b, &mut cur, g.profile, &seals.0);
    let _ = cur.take(2 * g.fd);
    let mut gn = g.gen(b, &p);
    let read = group_kappa(b, k, &mut gn, &mut p, &f, &mut cur);
    let chi = opening::claim_link(b, &chi, batch.s, &k.kind, &read);
    batch.s = b.add(batch.s, one);
    let pending = pend(b, &mut batch, Some(gen_p(mu, &p, &chi, Some(&seals))));
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `OPENSLICE`: the next opening slice, the first once every group ran
/// (`B.s = b` in `GROUPS`), the rest from `SLICES`. Its data: `R`, `B`, `P`,
/// `F` and `F_D` (`F_D` read and held to its seal), then the slice's
/// payload.
pub fn slice_generic<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    g: &Generic,
    first: bool,
) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, None);
    match first {
        true => {
            assert_is(b, batch.stage, stage::GROUPS, ORDER);
            b.assert_eq(batch.s, batch.b, ORDER);
        }
        false => assert_is(b, batch.stage, stage::SLICES, ORDER),
    }
    let mut cur = Cursor(P_AT);
    let (mu, mut p, chi, seals) = load_gen_p(b, g, &mut cur, true);
    let seals = seals.expect("the slices' state holds the profiles' seals");
    held(b, &gen_p(mu, &p, &chi, Some(&seals)), &batch);
    let _ = cur.take(2 * g.profile);
    let fd = side_ext(b, &mut cur, g.fd, &seals.1);
    let mut gn = g.gen(b, &p);
    open_slice(b, &mut gn, &mut p, &fd, D_F2, &mut cur);
    batch.stage = set(b, stage::SLICES);
    let pending = pend(b, &mut batch, Some(gen_p(mu, &p, &chi, Some(&seals))));
    finish(b, ledger, r, anchor, &batch, vec![pending])
}

/// `ROOT_END(μ)`: from `SLICES`, `μ` the state's, every shard grouped
/// (`B.s = b`) and the consumer chain the producer's; the root's last
/// checks; `P` the folds' first state for the tail of `μ`. `terminal` where
/// the root's successor is the terminal's.
pub fn root_end_generic<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    g: &Generic,
    mu: usize,
    terminal: bool,
) -> Left<B::V> {
    let (r, anchor, mut batch) = resume(b, ledger, Some(stage::SLICES));
    let mut cur = Cursor(P_AT);
    let (mu_lane, p, chi, seals) = load_gen_p(b, g, &mut cur, true);
    let seals = seals.expect("the slices' state holds the profiles' seals");
    held(b, &gen_p(mu_lane, &p, &chi, Some(&seals)), &batch);
    assert_is(b, mu_lane, mu as u64, ORDER);
    b.assert_eq(batch.s, batch.b, ORDER);
    b.assert_all_eq(&chi, &batch.claims, CLAIMS);
    let (passed, claim) = root_end_mu(b, &p, mu, terminal);
    batch.stage = set(b, stage::FOLDS);
    batch.s = set(b, 1);
    let pending = pend(b, &mut batch, Some(folds_p(1 << mu, &passed, &[claim])));
    finish(
        b,
        ledger,
        r,
        anchor,
        &batch,
        vec![pending, (Blob::Side, Vec::new())],
    )
}
