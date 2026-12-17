//! W, the wrap layer (`docs/spec/recursion.md` §4.8, `docs/spec/proof.md`
//! §10.5): a join of one child, the top, at layer 256, whose public windows
//! hold its record (`verifier_core::wrap`, W17) rather than a `NodeInput`
//! and a journal. Its slots are the join's but two:
//!
//! ```text
//! START    slot 0: the input window's length; fam from the record; Σ_0 at layer 256
//! FINISH   slot T − 1: F4–F6 and the record's claim (F5), then the journal's tail
//! ```
//!
//! Between them W runs the join's calls for its one child (F1–F3), each
//! batch's setup claim and the journal's merged into the running claim:
//! `FINISH` holds that claim to the record's `(ρ*, s*)`, which W's own
//! opening discharges through its key's prefix group.

use constants::guest_memory::{PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use constants::transcript_tags as tags;
use constants::MAX_LAYER;
use field::Fp;
use transcript::{Tag, RATE, WIDTH};
use verifier_core::node::claims;
use verifier_core::wrap::{FIXED_LANES, INPUT_LANES, IN_LANES, OUT_LANES};
use verifier_core::VerifyError;

use super::take::claim_link;
use super::{begin, closed, running_claim, Layout, CLAIM_LANES, RECORD_BYTES};
use crate::builder::{At, Builder, Class, Lane, Ledger, Saved, LANE_BYTES};
use crate::emit::{Spec, Stores, Target};
use crate::programs::frame::{assert_is, zeros, Cursor, Digest, NODE_LANES};

/// `START`: W's input window is not a record's.
pub const INPUT: Class = VerifyError::Statement("W's input window is not a record's 16,380 bytes");
/// A record's lane is not below `2^56`.
pub const LANE: Class = VerifyError::Statement("a record's lane is not below 2^56");
/// F4: the top's journal lists an open segment.
pub const SEGMENTS: Class = VerifyError::Statement("the top journal lists an open segment");
/// F5: the running claim is not the record's.
pub const CLAIM: Class = VerifyError::Statement("the merged setup claim is not the record's");
/// A string's length or end is past what the record holds.
pub const LENGTH: Class = VerifyError::Statement("a string runs past W's record");

/// The input payload's bytes, its zero word and its lanes; the output's.
pub const IN_BYTES: u64 = 4 + LANE_BYTES as u64 * IN_LANES as u64;
pub const OUT_BYTES: u64 = 4 + LANE_BYTES as u64 * OUT_LANES as u64;
/// The record's lanes that hold `fam`: bytes 0 to 69.
const FAM_LANES: usize = 10;

/// Where record lane `i` lies in the input window: past the length word
/// and the zero word.
fn lane_at(i: usize) -> At {
    At::Abs(PUBLIC_INPUT_ORIGIN + 8 + LANE_BYTES * i as u32)
}

/// `FINISH`'s stores: the output window's length word and the tail.
pub fn finish_spec(ledger: &Ledger) -> Spec {
    let out = Target::anchored(PUBLIC_OUTPUT_ORIGIN, 1 + OUT_LANES as u32);
    Spec::new(Stores::Last(vec![out])).loading(ledger.input)
}

/// W's `START`, slot 0, its data the frame list. Op 0 loads the input
/// window's length word, its zero word and the record's first ten lanes: the
/// length 16,380; `fam`, bytes 0 to 63; then `R_0` at layer 256.
pub fn start<B: Builder>(b: &mut B, layout: &Layout) {
    let window = b.load(At::Abs(PUBLIC_INPUT_ORIGIN), 1 + FAM_LANES);
    assert_is(b, window[0], IN_BYTES, INPUT);
    let fam = unpack(b, &window[1..], RATE);
    let layer = b.base(u64::from(MAX_LAYER));
    begin(b, layout, layer, core::array::from_fn(|j| fam[j]));
}

/// W's `FINISH`, slot `T − 1`. Its data: `R`, the node blob, the running
/// claim's 46 lanes, the journal's tail (409 lanes), then each string's end
/// `(m, k)`, the input's and the journal's.
///
/// `FINISH`'s start; F4, `nsegs = 0`; the record's fixed fields, its lanes
/// below `2^56`, its claim the running one (F5); each string's digest, the
/// input's from lanes 72 to 115, the journal's from lane 116 on into the
/// tail; F6, `h_start = 0`, `nblocks = 1` and `h_end` the one link of the
/// identity and `io_digest_of(d_in, d_out)`. Then the output window: its
/// length word, its zero word and the tail.
pub fn finish<B: Builder>(b: &mut B, ledger: &Ledger) {
    let (e, node) = closed(b, ledger);
    b.assert_zero(node.nsegs, SEGMENTS);
    assert_is(b, node.nblocks, 1, claims::COUNT);
    for &x in &node.h_start {
        b.assert_zero(x, claims::START);
    }
    let claim = running_claim(b, &node);
    let mut cur = Cursor(RECORD_BYTES + LANE_BYTES * (NODE_LANES + CLAIM_LANES) as u32);
    let tail = b.load(cur.take(OUT_LANES), OUT_LANES);
    let ends = b.hint(cur.take(4), 4);

    // fam 0–7, the identity 8–15, ρ* and s* 16–61, the lengths 62.
    let fixed = b.load(lane_at(0), FIXED_LANES);
    let f = unpack(b, &fixed, 63);
    b.assert_all_eq(&f[16..62], &claim, CLAIM);
    let n_out = b.split(f[62], 32, LENGTH);
    b.bound(n_out, 14, LENGTH);
    let n_in = b.low(f[62], n_out, 32);

    let ram = |i: usize| Lane::Ram(lane_at(i));
    let input: Vec<_> = (FIXED_LANES..FIXED_LANES + INPUT_LANES).map(ram).collect();
    let mut journal: Vec<_> = (FIXED_LANES + INPUT_LANES..IN_LANES).map(ram).collect();
    journal.extend(tail.iter().map(|&v| Lane::Base(v)));
    let d_in = string(
        b,
        tags::PUBLIC_INPUT_STREAM,
        n_in,
        &input,
        [ends[0], ends[1]],
    );
    let d_out = string(
        b,
        tags::PUBLIC_OUTPUT_STREAM,
        n_out,
        &journal,
        [ends[2], ends[3]],
    );
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::PUBLIC_INPUTS, &[d_in, d_out].concat());
    let io = b.digest(sp);
    let z = zeros(b);
    let link = claim_link(b, &z, &[&f[8..16], &io[..]].concat());
    b.assert_all_eq(&link, &node.h_end, claims::CHAIN);

    let mut lanes = vec![b.base(OUT_BYTES)];
    lanes.extend_from_slice(&tail);
    let stored: Vec<B::V> = lanes.iter().map(|&x| b.add(x, e.anchor)).collect();
    b.store(PUBLIC_OUTPUT_ORIGIN, &stored);
}

/// `string_digest(tag, s)` (`docs/spec/transcript.md` §3) of the string of
/// `len` bytes whose lanes `lanes` begin, and run on past it. Every block of
/// eight lanes, its frame's two first, is absorbed and the rate it
/// overwrites kept; the state where the string ends is block `m`'s first `k`
/// lanes over that rate, under its capacity, `(m, k)` the advice's. The
/// claim the digest enters holds `(m, k)`: another is another message.
fn string<B: Builder>(
    b: &mut B,
    tag: Tag,
    len: B::V,
    lanes: &[Lane<B::V>],
    [m, k]: [B::V; 2],
) -> Digest<B::V> {
    let mut all = vec![Lane::Const(Fp::from_u64(tag)), Lane::Base(len)];
    all.extend_from_slice(lanes);
    all.resize(all.len().next_multiple_of(RATE), Lane::Const(Fp::ZERO));
    let z = b.zero();
    // Per block: its rate, the rate it overwrote, its capacity.
    let mut cols = vec![Vec::new(); 3 * RATE];
    let mut sp = Some(b.fresh());
    let mut over = [z; RATE];
    let blocks = all.len() / RATE;
    for (i, block) in all.chunks(RATE).enumerate() {
        let mut s = sp.take().expect("a sponge between blocks");
        b.absorb(&mut s, block);
        let saved = b.save(s);
        for j in 0..RATE {
            cols[j].push(saved.lanes[j]);
            cols[RATE + j].push(over[j]);
            cols[2 * RATE + j].push(saved.lanes[RATE + j]);
        }
        if i + 1 < blocks {
            let copy = b.restore(&saved);
            over = b.digest(copy);
            sp = Some(b.restore(&saved));
        }
    }
    let mut state = [z; WIDTH];
    for j in 0..RATE {
        let row: Vec<B::V> = (0..=RATE).map(|kk| b.base((j < kk) as u64)).collect();
        let row = b.block(&row);
        let c = b.read(&row, k, LENGTH);
        let [new, old, cap] = [0, 1, 2].map(|g| {
            let col = b.block(&cols[g * RATE + j]);
            b.read(&col, m, LENGTH)
        });
        let d = b.sub(new, old);
        state[j] = b.muladd(c, d, old);
        state[RATE + j] = cap;
    }
    let end = b.restore(&Saved {
        lanes: state,
        absorbed: RATE as u8,
        squeezed: RATE as u8,
    });
    b.digest(end)
}

/// The first `n` eight-byte lanes of the bytes the seven-byte lanes `p`
/// pack: each split at the byte where an eight-byte lane starts, or bounded
/// whole, so each below `2^56` (W17).
fn unpack<B: Builder>(b: &mut B, p: &[B::V], n: usize) -> Vec<B::V> {
    let mut out: Vec<Option<B::V>> = vec![None; n];
    let mut put = |b: &mut B, at: usize, v: B::V| {
        if let Some(acc) = out.get_mut(at / 8) {
            let k = b.base(1 << (8 * (at % 8)));
            *acc = Some(match *acc {
                None => b.mul(v, k),
                Some(a) => b.muladd(v, k, a),
            });
        }
    };
    for (j, &x) in p.iter().enumerate() {
        match j % 8 {
            a @ 1..=6 => {
                let (lo, hi) = split_bytes(b, x, a as u32);
                put(b, 7 * j, lo);
                put(b, 7 * j + a, hi);
            }
            _ => {
                b.bound(x, 56, LANE);
                put(b, 7 * j, x);
            }
        }
    }
    out.into_iter()
        .map(|v| v.expect("a lane's bytes"))
        .collect()
}

/// `x` below `2^56` split at byte `a`, 1 to 6: its `a` low bytes and the
/// rest, each bounded.
fn split_bytes<B: Builder>(b: &mut B, x: B::V, a: u32) -> (B::V, B::V) {
    let h = b.split(x, 32, LANE);
    b.bound(h, 24, LANE);
    let s = 8 * a;
    let hi = match s {
        32 => h,
        8..=24 => {
            let l = b.low(x, h, 32);
            let o = shr(b, l, s, 32);
            let k = b.base(1 << (32 - s));
            b.muladd(h, k, o)
        }
        _ => shr(b, h, s - 32, 24),
    };
    (b.low(x, hi, s), hi)
}

/// `⌊v/2^s⌋` of `v` below `2^w`, `s` 8, 16 or 24, bounded below `2^(w−s)`.
fn shr<B: Builder>(b: &mut B, v: B::V, s: u32, w: u32) -> B::V {
    let o = match s {
        8 => {
            let k = b.base(1 << 8);
            let t = b.mul(v, k);
            b.split(t, 16, LANE)
        }
        _ => b.split(v, s, LANE),
    };
    b.bound(o, w - s, LANE)
}
