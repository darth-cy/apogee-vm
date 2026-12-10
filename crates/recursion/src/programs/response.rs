//! The terminal response's walk, `docs/spec/recursion.md` §6.4 item 2: the
//! response (`docs/spec/pcs.md` §7.2, R7) checked by fixed programs that
//! every tail of `w`-bit fields shares, as `WORDS` reads a window.
//!
//! ```text
//! TERMINAL          the terminal's messages, the response's lanes absorbed where they lie;
//!                   every check after the response computed to a value, the walk begun
//! RESPONSE(w, n)*   n lanes, 64, 256 or 2048, from a chunk's start: k·n/64 whole chunks
//! RESPONSE_END(w, r) the last ⌈64r/k⌉ lanes, r chunks and the tail; then the checks, in order
//! ```
//!
//! The response's `N_z = 64·m` coefficients are `m` chunks of `d = 64`, one
//! `z̃_x(α_T)` each, and 64 lanes of `k = ⌊63/w⌋` fields hold `k` whole
//! chunks: so a piece of `64·2^j` lanes reads whole chunks from a chunk's
//! start, at the same places whatever the tail. Each piece takes each lane
//! apart into its `k` fields, `Σ_i f_i·2^{w·i}`, and holds it to them
//! (`LANE`): a field of 16 bits or more by `SPLIT`s, low field first, the
//! top field held below `2^w`; a narrower one from hints, each held to
//! `[0, 2^32)`, their recomposition the lane. Either way every field lies in
//! `[0, 2^w)` and the fields are the lane's one decomposition (`k·w ≤ 63`).
//! It holds each field to `[0, 2Z]` (`FIELD`), `2Z − f` below `2^32`, or to
//! 0 past `N_z` (`TAIL`); sums `‖z‖²`, `z = f − Z`, as
//! `Σ (Z² − f·(2Z − f))`, the product over the value `FIELD` bounds; and
//! adds each chunk's `f̃_x(α_T)`, by Horner, into three sums
//! `Σ_x eq(ρ, x)·f̃_x(α_T)`: at `ρ_pos` and its conjugate, which (160)
//! weighs, and at the scan's columns' coordinates, which its last check
//! weighs. `eq(ρ, x)` is `E_hi[x >> 6]·E_lo[x & 63]`, two 64-entry tables of
//! `ρ`'s six low and six high coordinates, `ρ` padded with zeros to
//! [`BITS`]: every terminal's `m` is at most `2^12`. As `z̃_x(α_T) =
//! f̃_x(α_T) − Z·Σ_{j<64} α_T^j` and `Σ_{x<m} eq(ρ, x) = 1` over the cube of
//! `ρ`'s `log₂ m` coordinates, the zeros past them fixing the rest, each sum
//! over `z` is the sum over `f` less `Z·Σ_j α_T^j`, which the end takes once.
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
pub const PIECES: [usize; 3] = [2048, 256, 64];

/// The narrowest field `SPLIT` takes from a lane: `SPLIT` splits at 16 to
/// 32 bits (`docs/spec/rx.md` §2.2). A narrower field is a hint.
pub const SPLIT_BITS: u32 = 16;

/// A lane's fields of `w` bits: `⌊63/w⌋`, as `pcs_verify::params::lanes`
/// packs them.
pub fn per_lane(w: u32) -> usize {
    assert!((1..CHUNK as u32).contains(&w), "a field of 1 to 63 bits");
    (63 / w) as usize
}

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
    /// `Z`, the fields' centre.
    pub centre: V,
    /// The sums' points, each padded with zeros to [`BITS`].
    pub points: [[V; BITS]; FORMS],
    /// `Σ_x eq(ρ, x)·f̃_x(α_T)` so far, over the fields `f = z + Z`.
    pub sums: [V; FORMS],
    /// `‖z‖²` so far.
    pub norm: V,
    /// `seal(BATCH, D)` of the deferred checks.
    pub deferred: Digest<V>,
}

impl<V: Copy> Walk<V> {
    pub const LANES: usize = 1 + 1 + WIDTH + 2 + 1 + 2 * BITS * FORMS + 2 * FORMS + 1 + RATE;

    /// Its lanes as a seal absorbs them.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out = vec![Lane::Base(self.chunk)];
        out.extend(self.sponge.iter().map(|&x| Lane::Base(x)));
        out.push(Lane::Ext(self.alpha));
        out.push(Lane::Base(self.centre));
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
        let centre = b.load(cur.take(1), 1)[0];
        let pts = b.load_ext(cur.take(2 * BITS * FORMS), BITS * FORMS);
        let sums = b.load_ext(cur.take(2 * FORMS), FORMS);
        let tail = b.load(cur.take(1 + RATE), 1 + RATE);
        Walk {
            chunk: head[0],
            sponge: core::array::from_fn(|j| head[1 + j]),
            alpha,
            centre,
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

/// The data a walk call reads for `n` lanes of `w`-bit fields: the lanes,
/// and for a field below [`SPLIT_BITS`] their fields, `k` a lane.
pub fn walk_lanes(bits: u32, n: usize) -> usize {
    match bits < SPLIT_BITS {
        true => n * (1 + per_lane(bits)),
        false => n,
    }
}

// -- the walk ---------------------------------------------------------------------

/// `RESPONSE(w, n)`: `n` of the response's lanes, 64, 256 or 2048, from a
/// chunk's start, `k·n/64` whole chunks, `k = ⌊63/w⌋`. Its data: the lanes,
/// then, for a field below [`SPLIT_BITS`], their `k` fields each.
pub fn piece<B: Builder>(b: &mut B, bits: u32, n: usize, w: &mut Walk<B::V>, cur: &mut Cursor) {
    assert!(PIECES.contains(&n), "a bulk piece is 64, 256 or 2048 lanes");
    let k = per_lane(bits);
    let mut sp = resume(b, &w.sponge, AT);
    let lanes = b.absorb_load(&mut sp, cur.take(n), n);
    w.sponge = park(b, sp);
    let f = check(b, bits, w, &lanes, cur, 0);
    weigh(b, w, &f, k * n / CHUNK);
}

/// `RESPONSE_END(w, r)`: the last `⌈64r/k⌉` lanes, `r` chunks and the
/// tail's fields; then, the walk's state held to the transcript's after the
/// response, the deferred checks in `verify`'s order: `‖z‖² ≤ S_max`, (159),
/// (160), (161), the scan's last check and the merge's. Returns the merged
/// claim. Its data: the deferred checks `D`, held to the state's seal, then
/// the lanes and, for a field below [`SPLIT_BITS`], their fields.
pub fn end<B: Builder>(
    b: &mut B,
    bits: u32,
    r: usize,
    w: &mut Walk<B::V>,
    cur: &mut Cursor,
) -> Claim<B::V> {
    let k = per_lane(bits);
    assert!(r < k, "the end reads fewer chunks than 64 lanes hold");
    let d = Deferred::load(b, cur, &w.deferred);
    let n = last_lanes(k, r);
    let tail = n * k - CHUNK * r;
    let mut sp = resume(b, &w.sponge, AT);
    let lanes = b.absorb_load(&mut sp, cur.take(n), n);
    let f = check(b, bits, w, &lanes, cur, tail);
    weigh(b, w, &f, r);

    // The lanes read are the ones the transcript absorbed.
    let state = b.save(sp);
    b.assert_all_eq(&state.lanes, &d.after, LANES);
    // The norm, below 2^62.
    b.bound(w.norm, 62, BOUND);
    let room = b.sub(d.s_max, w.norm);
    b.bound(room, 62, BOUND);
    // The sums over `z`: each over `f` less `Z·Σ_j α_T^j`.
    let zs = centred(b, w);
    let sums: Vec<B::V> = w.sums.iter().map(|&s| b.sub(s, zs)).collect();
    // (159), (160), (161), the scan, the merge.
    b.assert_zero(d.images, IMAGES);
    let t = b.mul(d.plus, sums[0]);
    let psi = b.muladd(d.minus, sums[1], t);
    b.assert_eq(d.partials, psi, PARTIALS);
    b.assert_zero(d.evaluation, EVALUATION);
    let expect = b.mul(d.scale, sums[2]);
    b.assert_eq(d.fin, expect, SCAN);
    b.assert_zero(d.merge, MERGE);
    d.claim
}

/// Each lane taken apart into its `k` fields (`LANE`) and each field held to
/// `[0, 2Z]` (`FIELD`), the last lane's last `tail` fields to 0 (`TAIL`),
/// lane by lane, so that only a lane `verify::pack_lanes` makes passes;
/// `‖z‖²` summed. Returns the fields `f = z + Z`, the tail's left out.
///
/// A field of [`SPLIT_BITS`] or more: `k − 1` `SPLIT`s at `w`, each high
/// part split again and the last, the top field, held below `2^w`, so each
/// high part is below `2^{63−w}` and is the lane's high part, and the fields
/// are the lane's bits, as `verify::pack_lanes` lays them; no hint. A narrower
/// one: the fields are hints after the lanes, each held below `2^32` and
/// their recomposition held to the lane. Each field is then below `2^w`, so
/// `2Z − f < 2^32` holds it at most `2Z`, `2Z < 2^w`, and the recomposition
/// is below `2^{k·w} ≤ 2^63 < p`.
///
/// `‖z‖²` of the live fields is `live·Z² − Σ f·(2Z − f)`, each
/// `(f − Z)² = Z² − f·(2Z − f)`: one product a field, over the value its
/// `FIELD` bounds; the sum is below `2^62` (`terminal::split`), so the field
/// sums it exactly.
fn check<B: Builder>(
    b: &mut B,
    bits: u32,
    w: &mut Walk<B::V>,
    lanes: &[B::V],
    cur: &mut Cursor,
    tail: usize,
) -> Vec<B::V> {
    let k = per_lane(bits);
    let count = lanes.len();
    let hints = (bits < SPLIT_BITS).then(|| b.hint(cur.take(count * k), count * k));
    let places: Vec<B::V> = match hints {
        Some(_) => (1..k)
            .map(|i| konst(b, Fp::from_u64(1 << (bits as usize * i))))
            .collect(),
        None => Vec::new(),
    };
    let twice = b.add(w.centre, w.centre);
    let mut products: Option<B::V> = None;
    let mut out = Vec::with_capacity(count * k);
    for (j, &lane) in lanes.iter().enumerate() {
        let f = match &hints {
            None => fields(b, lane, bits, k),
            Some(h) => {
                let f = &h[k * j..k * (j + 1)];
                let mut acc = f[0];
                for (&fi, &place) in f[1..].iter().zip(&places) {
                    acc = b.muladd(fi, place, acc);
                }
                b.assert_eq(acc, lane, LANE);
                f.to_vec()
            }
        };
        let live = if j + 1 == count { k - tail } else { k };
        for (i, &fi) in f.iter().enumerate() {
            if i < live {
                if hints.is_some() {
                    b.range(fi, 32, FIELD);
                }
                let room = b.sub(twice, fi);
                b.range(room, 32, FIELD);
                products = Some(match products {
                    None => b.mul(fi, room),
                    Some(acc) => b.muladd(fi, room, acc),
                });
                out.push(fi);
            } else {
                b.assert_zero(fi, TAIL);
            }
        }
    }
    if let Some(s) = products {
        let squared = b.mul(w.centre, w.centre);
        let live = konst(b, Fp::from_u64(out.len() as u64));
        let t = b.muladd(squared, live, w.norm);
        w.norm = b.sub(t, s);
    }
    out
}

/// `lane`'s `k` fields of `bits ≥ 16` bits, low first, by `SPLIT`: each
/// field below `2^bits`, the top one held there as `LANE`, a bit past the
/// fields.
fn fields<B: Builder>(b: &mut B, lane: B::V, bits: u32, k: usize) -> Vec<B::V> {
    let mut out = Vec::with_capacity(k);
    let mut rest = lane;
    for _ in 1..k {
        let hi = b.split(rest, bits, LANE);
        out.push(b.low(rest, hi, bits));
        rest = hi;
    }
    out.push(b.range(rest, bits, LANE));
    out
}

/// `Z·Σ_{j<64} α_T^j`, by `Σ_{j<64} α^j = Π_{t<6} (1 + α^{2^t})`: what each
/// chunk's `z̃_x(α_T)` falls short of its fields' `f̃_x(α_T)`, and so each
/// sum over `z` of the sum over `f`, `Σ_{x<m} eq(ρ, x)` being 1.
fn centred<B: Builder>(b: &mut B, w: &Walk<B::V>) -> B::V {
    let one = b.one();
    let mut power = w.alpha;
    let mut acc = b.add(one, power);
    for _ in 1..log2_chunk() {
        power = b.mul(power, power);
        let factor = b.add(one, power);
        acc = b.mul(acc, factor);
    }
    b.mul(acc, w.centre)
}

/// `log₂ d`, a chunk's bits.
const fn log2_chunk() -> usize {
    CHUNK.trailing_zeros() as usize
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

/// `chunks` whole chunks of the fields `f` from the walk's next: each one's
/// `f̃_x(α_T)` by Horner, added into each sum at its point's `eq(ρ, x)`,
/// `x >> 6` and `x & 63` the two tables' indices.
fn weigh<B: Builder>(b: &mut B, w: &mut Walk<B::V>, f: &[B::V], chunks: usize) {
    debug_assert_eq!(f.len(), CHUNK * chunks);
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
        let h = horner(b, &f[CHUNK * c..CHUNK * (c + 1)], w.alpha);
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
