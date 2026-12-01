//! The terminal response's walk, `docs/spec/recursion.md` §6.4 item 2: the
//! response (`docs/spec/pcs.md` §7.2, R7) checked by fixed programs that
//! every tail of `k` fields a lane shares, as `WORDS` reads a window.
//!
//! ```text
//! TERMINAL          the terminal's messages, the response's lanes absorbed where they lie;
//!                   every check after the response computed to a value, the walk begun
//! RESPONSE(k, n)*   n lanes, 64, 128 or 256, from a chunk's start: k·n/64 whole chunks
//! RESPONSE_END(k, r) the last ⌈64r/k⌉ lanes, r chunks and the tail; then the checks, in order
//! ```
//!
//! The response's `N_z = 64·m` coefficients are `m` chunks of `d = 64`, one
//! `z̃_x(α_T)` each, and 64 lanes of `k` fields hold `k` whole chunks: so a
//! piece of `64·2^j` lanes reads whole chunks from a chunk's start, at the
//! same places whatever the tail. Each piece holds each lane to its fields'
//! recomposition `Σ_i f_i·2^{w·i}` (`LANE`), each field to `[0, 2Z]`
//! (`FIELD`) — two 32-bit ranges, `2Z < 2^32` — or to 0 past `N_z` (`TAIL`),
//! so the fields are the lane's one decomposition (`k·w ≤ 63`); sums
//! `‖z‖²`, `z = f − Z`; and adds each chunk's `z̃_x(α_T)`, by Horner, into
//! three sums `Σ_x eq(ρ, x)·z̃_x(α_T)`: at `ρ_pos` and its conjugate, which
//! (160) weighs, and at the scan's columns' coordinates, which its last check
//! weighs. `eq(ρ, x)` is `E_hi[x >> 6]·E_lo[x & 63]`, two 64-entry tables of
//! `ρ`'s six low and six high coordinates, `ρ` padded with zeros to
//! [`BITS`]: every terminal's `m` is at most `2^12`.
//!
//! The walk's lanes are the transcript's: `TERMINAL` hands it the batch
//! transcript's state before the lanes, after their message's frame, and the
//! state after them; the walk absorbs its lanes from the first, and its
//! end holds its state to the second. Its end then makes, in
//! `verify::terminal`'s order, the checks `TERMINAL` deferred: the norm
//! (`BOUND`), (159), (160), (161), the scan's last check, then the proof's
//! merge's, and returns the merged claim.
//!
//! Each is a body over the walk's state ([`Walk`]) and the deferred checks
//! ([`Deferred`]); the node's phase programs hold them in the batch blob.

use constants::recursion::seal;
use field::Fp;
use transcript::{RATE, WIDTH};
use verifier_core::VerifyError;

use super::frame::{seal_lanes, Cursor, Digest, ORDER};
use super::opening::arith::{eq_table, horner, konst, one_minus};
use super::opening::Claim;
use super::shard::{park, resume};
use super::terminal::{BOUND, EVALUATION, FIELD, IMAGES, LANE, MERGE, PARTIALS, SCAN, TAIL};
use crate::builder::{Builder, Class, Lane};

/// A chunk: the terminal's ring dimension `d`, whose `d` coefficients one
/// `z̃_x(α_T)` evaluates.
pub const CHUNK: usize = 64;

/// A chunk's index's bits: every terminal has at most `2^12` chunks.
pub const BITS: usize = 12;

/// The three points the walk's sums weigh by: `ρ_pos`, its conjugate, the
/// scan's columns' coordinates.
pub const FORMS: usize = 3;

/// A bulk piece's lanes, largest first: 64 lanes hold `k` chunks.
pub const PIECES: [usize; 3] = [256, 128, 64];

/// The position of the walk's sponge between calls: after the response
/// message's frame, whole rate blocks.
pub const AT: u8 = 2;

/// The walk's end found its state not the transcript's after the response:
/// its lanes are not the ones `TERMINAL` absorbed. A native verifier reads
/// them once, so no step of it refuses this.
pub const LANES: Class =
    VerifyError::Malformed("the response's lanes are not the ones the terminal absorbed");

/// The walk's state between calls, sealed in `B.pending` with its `k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Walk<V> {
    /// The next chunk's index.
    pub chunk: V,
    /// The batch transcript as it absorbs the lanes: its position, then its
    /// 16 lanes.
    pub sponge: [V; 1 + WIDTH],
    pub alpha: V,
    /// `Z`, the fields' centre, and `2^w`, a field's place.
    pub centre: V,
    pub place: V,
    /// The sums' points, each padded with zeros to [`BITS`].
    pub points: [[V; BITS]; FORMS],
    pub sums: [V; FORMS],
    /// `‖z‖²` so far.
    pub norm: V,
    /// `seal(BATCH, D)` of the deferred checks.
    pub deferred: Digest<V>,
}

impl<V: Copy> Walk<V> {
    pub const LANES: usize = 1 + 1 + WIDTH + 2 + 2 + 2 * BITS * FORMS + 2 * FORMS + 1 + RATE;

    /// Its lanes as a seal absorbs them.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out = vec![Lane::Base(self.chunk)];
        out.extend(self.sponge.iter().map(|&x| Lane::Base(x)));
        out.push(Lane::Ext(self.alpha));
        out.extend([Lane::Base(self.centre), Lane::Base(self.place)]);
        for p in &self.points {
            out.extend(p.iter().map(|&x| Lane::Ext(x)));
        }
        out.extend(self.sums.iter().map(|&x| Lane::Ext(x)));
        out.push(Lane::Base(self.norm));
        out.extend(self.deferred.iter().map(|&x| Lane::Base(x)));
        debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), Self::LANES);
        out
    }

    /// The state whose lanes lie at the cursor, each read once. Its seal is
    /// the caller's to check, over [`Walk::lanes`].
    pub fn load<B: Builder<V = V>>(b: &mut B, cur: &mut Cursor) -> Walk<V> {
        let head = b.load(cur.take(2 + WIDTH), 2 + WIDTH);
        let alpha = b.load_ext(cur.take(2), 1)[0];
        let cp = b.load(cur.take(2), 2);
        let pts = b.load_ext(cur.take(2 * BITS * FORMS), BITS * FORMS);
        let sums = b.load_ext(cur.take(2 * FORMS), FORMS);
        let tail = b.load(cur.take(1 + RATE), 1 + RATE);
        Walk {
            chunk: head[0],
            sponge: core::array::from_fn(|j| head[1 + j]),
            alpha,
            centre: cp[0],
            place: cp[1],
            points: core::array::from_fn(|f| core::array::from_fn(|j| pts[BITS * f + j])),
            sums: core::array::from_fn(|f| sums[f]),
            norm: tail[0],
            deferred: core::array::from_fn(|j| tail[1 + j]),
        }
    }
}

/// The checks `TERMINAL` defers to the walk's end, each a value it computed,
/// and what the end returns: the side blob of the stage `RESPONSE`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deferred<V> {
    /// The batch transcript's state after the response's lanes.
    pub after: [V; WIDTH],
    pub s_max: V,
    /// (159): `σ_T − rows`, held to 0.
    pub images: V,
    /// (160): `Σ_i c̃_i·ẽ_i − (α_T^d + 1)·r̃_e`, held to the embedded sum,
    /// `plus·Σ eq(ρ_pos, x)·z̃_x + minus·Σ eq(ρ̄_pos, x)·z̃_x`.
    pub partials: V,
    pub plus: V,
    pub minus: V,
    /// (161): `θ·Σ_i eq(ρ_blk, i)·T(e_i) − value`, held to 0.
    pub evaluation: V,
    /// The scan's last value, held to `scale·Σ eq(ρ_cols, x)·z̃_x`,
    /// `scale = s_T·coef·rows`.
    pub fin: V,
    pub scale: V,
    /// The proof's merge's last check, `fin − expect`, held to 0.
    pub merge: V,
    /// The merged claim `(ρ*, s*)`, the end's answer.
    pub claim: Claim<V>,
}

impl<V: Copy> Deferred<V> {
    pub const LANES: usize = WIDTH + 1 + 2 * 8 + 2 * (pcs_verify::SETUP_VARS + 1);

    /// Its lanes as a seal absorbs them.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out: Vec<Lane<V>> = self.after.iter().map(|&x| Lane::Base(x)).collect();
        out.push(Lane::Base(self.s_max));
        out.extend(
            [
                self.images,
                self.partials,
                self.plus,
                self.minus,
                self.evaluation,
                self.fin,
                self.scale,
                self.merge,
            ]
            .map(Lane::Ext),
        );
        out.extend(self.claim.lanes());
        debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), Self::LANES);
        out
    }

    /// The checks whose lanes lie at the cursor, held to `sealed =
    /// seal(BATCH, ·)` of them.
    pub fn load<B: Builder<V = V>>(b: &mut B, cur: &mut Cursor, sealed: &Digest<V>) -> Deferred<V> {
        let head = b.load(cur.take(WIDTH + 1), WIDTH + 1);
        let xs = b.load_ext(cur.take(16), 8);
        let claim = Claim::load(b, cur);
        let d = Deferred {
            after: core::array::from_fn(|j| head[j]),
            s_max: head[WIDTH],
            images: xs[0],
            partials: xs[1],
            plus: xs[2],
            minus: xs[3],
            evaluation: xs[4],
            fin: xs[5],
            scale: xs[6],
            merge: xs[7],
            claim,
        };
        let s = d.seal(b);
        b.assert_all_eq(&s, sealed, super::frame::BLOB);
        d
    }

    /// `seal(BATCH, D)`, which the walk's state holds.
    pub fn seal<B: Builder<V = V>>(&self, b: &mut B) -> Digest<V> {
        seal_lanes(b, seal::BATCH, &self.lanes())
    }
}

// -- the plan ---------------------------------------------------------------------

/// The walk's calls over `m` chunks of a response of `k` fields a lane: its
/// bulk pieces' lanes, largest first, and `r`, the chunks its end reads.
pub fn pieces(m: usize, k: usize) -> (Vec<usize>, usize) {
    assert!(
        (1..CHUNK).contains(&k),
        "a lane holds 1 to 63 fields of at least a bit"
    );
    let mut units = m / k;
    let mut out = Vec::new();
    for &n in &PIECES {
        while units >= n / CHUNK {
            out.push(n);
            units -= n / CHUNK;
        }
    }
    (out, m % k)
}

/// The lanes the walk's end reads: `⌈64r/k⌉`, `r` chunks of `k` fields a
/// lane.
pub fn last_lanes(k: usize, r: usize) -> usize {
    (CHUNK * r).div_ceil(k)
}

// -- the walk ---------------------------------------------------------------------

/// `RESPONSE(k, n)`: `n` of the response's lanes, 64, 128 or 256, from a
/// chunk's start, `k·n/64` whole chunks. Its data: the lanes, then their
/// `k` fields each.
pub fn piece<B: Builder>(b: &mut B, k: usize, n: usize, w: &mut Walk<B::V>, cur: &mut Cursor) {
    assert!(PIECES.contains(&n), "a bulk piece is 64, 128 or 256 lanes");
    let mut sp = resume(b, &w.sponge, AT);
    let lanes = b.absorb_load(&mut sp, cur.take(n), n);
    w.sponge = park(b, sp);
    let fields = b.hint(cur.take(n * k), n * k);
    let z = check(b, k, w, &lanes, &fields, 0);
    weigh(b, w, &z, k * n / CHUNK);
}

/// `RESPONSE_END(k, r)`: the last `⌈64r/k⌉` lanes, `r` chunks and the
/// tail's fields; then, the walk's state held to the transcript's after the
/// response, the deferred checks in `verify`'s order: `‖z‖² ≤ S_max`, (159),
/// (160), (161), the scan's last check and the merge's. Returns the merged
/// claim. Its data: the deferred checks `D`, held to the state's seal, then
/// the lanes and their fields.
pub fn end<B: Builder>(
    b: &mut B,
    k: usize,
    r: usize,
    w: &mut Walk<B::V>,
    cur: &mut Cursor,
) -> Claim<B::V> {
    assert!(r < k, "the end reads fewer chunks than 64 lanes hold");
    let d = Deferred::load(b, cur, &w.deferred);
    let n = last_lanes(k, r);
    let tail = n * k - CHUNK * r;
    let mut sp = resume(b, &w.sponge, AT);
    let lanes = b.absorb_load(&mut sp, cur.take(n), n);
    let fields = b.hint(cur.take(n * k), n * k);
    let z = check(b, k, w, &lanes, &fields, tail);
    weigh(b, w, &z, r);

    // The lanes read are the ones the transcript absorbed.
    let state = b.save(sp);
    b.assert_all_eq(&state.lanes, &d.after, LANES);
    // The norm, below 2^62.
    b.bound(w.norm, 62, BOUND);
    let room = b.sub(d.s_max, w.norm);
    b.bound(room, 62, BOUND);
    // (159), (160), (161), the scan, the merge.
    b.assert_zero(d.images, IMAGES);
    let t = b.mul(d.plus, w.sums[0]);
    let psi = b.muladd(d.minus, w.sums[1], t);
    b.assert_eq(d.partials, psi, PARTIALS);
    b.assert_zero(d.evaluation, EVALUATION);
    let expect = b.mul(d.scale, w.sums[2]);
    b.assert_eq(d.fin, expect, SCAN);
    b.assert_zero(d.merge, MERGE);
    d.claim
}

/// Each lane held to its `k` fields and each field to `[0, 2Z]`, the last
/// lane's last `tail` fields to 0; `‖z‖²` summed. Returns the coefficients
/// `z = f − Z`, the tail's left out.
fn check<B: Builder>(
    b: &mut B,
    k: usize,
    w: &mut Walk<B::V>,
    lanes: &[B::V],
    fields: &[B::V],
    tail: usize,
) -> Vec<B::V> {
    let mut places = vec![w.place];
    for _ in 2..k {
        let last = *places.last().expect("a place");
        places.push(b.mul(last, w.place));
    }
    let twice = b.add(w.centre, w.centre);
    let count = lanes.len();
    let mut z = Vec::with_capacity(count * k);
    for (j, (&lane, f)) in lanes.iter().zip(fields.chunks(k)).enumerate() {
        let mut acc = f[0];
        for (&fi, &place) in f[1..].iter().zip(&places) {
            acc = b.muladd(fi, place, acc);
        }
        b.assert_eq(acc, lane, LANE);
        let live = if j + 1 == count { k - tail } else { k };
        for (i, &fi) in f.iter().enumerate() {
            if i < live {
                b.range(fi, 32, FIELD);
                let room = b.sub(twice, fi);
                b.range(room, 32, FIELD);
                let zi = b.sub(fi, w.centre);
                w.norm = b.muladd(zi, zi, w.norm);
                z.push(zi);
            } else {
                b.assert_zero(fi, TAIL);
            }
        }
    }
    z
}

/// `eq(r, ·)` over the cube as a block `READ` indexes: `eq_table`'s values,
/// its last coordinate's halves made as two runs, `(1 − r)·t` then `r·t`,
/// so the block's values are consecutive ops.
fn eq_block<B: Builder>(b: &mut B, r: &[B::V]) -> B::Block {
    let (&last, rest) = r.split_last().expect("a point of a coordinate at least");
    let t = eq_table(b, rest);
    let nl = one_minus(b, last);
    let mut out: Vec<B::V> = t.iter().map(|&v| b.mul(v, nl)).collect();
    out.extend(t.iter().map(|&v| b.mul(v, last)));
    b.block(&out)
}

/// `chunks` whole chunks of `z` from the walk's next: each one's
/// `z̃_x(α_T)` by Horner, added into each sum at its point's `eq(ρ, x)`,
/// `x >> 6` and `x & 63` the two tables' indices.
fn weigh<B: Builder>(b: &mut B, w: &mut Walk<B::V>, z: &[B::V], chunks: usize) {
    debug_assert_eq!(z.len(), CHUNK * chunks);
    if chunks == 0 {
        return;
    }
    let half = BITS / 2;
    let tables: Vec<(B::Block, B::Block)> = w
        .points
        .iter()
        .map(|p| (eq_block(b, &p[..half]), eq_block(b, &p[half..])))
        .collect();
    // `x·2^10` split at 16: `x >> 6`, then `x & 63` as what is left.
    let up = konst(b, Fp::from_u64(1 << (16 - half)));
    let down = konst(b, -Fp::from_u64(1 << half));
    for c in 0..chunks {
        let h = horner(b, &z[CHUNK * c..CHUNK * (c + 1)], w.alpha);
        let x = match c {
            0 => w.chunk,
            _ => {
                let k = konst(b, Fp::from_u64(c as u64));
                b.add(w.chunk, k)
            }
        };
        let scaled = b.mul(x, up);
        let hi = b.split(scaled, 16, ORDER);
        let lo = b.muladd(hi, down, x);
        for (s, (tl, th)) in w.sums.iter_mut().zip(&tables) {
            let e_hi = b.read(th, hi, ORDER);
            let e_lo = b.read(tl, lo, ORDER);
            let e = b.mul(e_hi, e_lo);
            *s = b.muladd(e, h, *s);
        }
    }
    let more = konst(b, Fp::from_u64(chunks as u64));
    w.chunk = b.add(w.chunk, more);
}
