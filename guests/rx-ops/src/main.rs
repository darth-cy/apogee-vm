#![no_std]
#![no_main]
//! Every op of the recursion coprocessor, in one call whose values a host
//! knows without it (`docs/spec/rx.md` §2): every `RX_ARITH` kind over the
//! input's values, a challenge of each family at a fold's root and nonce
//! evaluated at a base `α`, and the results stored and journaled.
//!
//! The program [`OPS`] runs over a data pointer `dp`, the guest's 40 lanes:
//!
//! - two `RX_IO` ops load the 13 input lanes at `dp` and `dp + 64` and send
//!   each to a port of theirs, which `IN1` and `IN2` take as values: `a`,
//!   `b`, `c`, `x`, `idx`, `α`, the root and the nonce;
//! - `CONST (3, 5)`, `a + b`, `a − b`, `a·b`, `a·b + c` and `1/a`; `a·(1/a)`
//!   held equal to `CONST (1, 0)` by `ASSERT_EQ`, and `a − a` held 0 by
//!   `ASSERT_ZERO`; `SPLIT` of `x` at `2^16`, its high part bounded below
//!   `2^32` by `RANGE` and its low part `MULADD(high, −2^16, x)` below `2^16`;
//!   `READ` of value `idx` of a block of four `CONST`s, `(100·(k + 1), k + 1)`;
//! - the powers `α^0 … α^127`, by `CONST (1, 0)` and `MUL`s, and the root and
//!   the nonce as `TABLE` entries, each by an `OUT2` to its ports; then a
//!   `FAMILY_128` challenge at coordinate 3 over the 128 powers and a
//!   `FAMILY_64` one at coordinate 5 over the first 64, both at that root
//!   and nonce, each `c(α)` taken by an `IN2` from its `CHECK`'s ports;
//! - a duplex: a fresh state, its lane 0 the constant `ka` and its lane 9
//!   `kb`, kept; read back, its lanes 0 and 1 squeezed, which an `IN2`
//!   takes, and its lane 10 written over its lane 2, then permuted; read
//!   back, and its rate stored;
//! - eleven values by `OUT2` and three by `OUT1` to the ports of four
//!   `RX_IO` ops, which store them at `dp + 128`, the duplex's rate after
//!   them.
//!
//! # The public input
//!
//! ```text
//!   0..104   13 lanes, u64 LE each, each below p:
//!            a.c0 a.c1 b.c0 b.c1 c.c0 c.c1 x idx α.c0 α.c1 root.c0 root.c1 nonce
//! ```
//!
//! `a ≠ 0`, `x < 2^48` and `idx < 4`; any other input is a call the
//! executor refuses, and the execution fails.
//!
//! # The journal
//!
//! ```text
//!   33 lanes, u64 LE each: CONST, a + b, a − b, a·b, a·b + c, 1/a,
//!   a·(1/a), the READ, c(α) of FAMILY_128 and of FAMILY_64 and the
//!   squeezed pair, two lanes each (c0 then c1); then ASSERT_ZERO's 0,
//!   ⌊x/2^16⌋ and x mod 2^16; then the duplex's 8 lanes of rate
//! ```

use guest_sdk::rx::{self, Io, Lane, Record};

/// The input's lanes, at `dp`: 8 by the first load, 5 by the second.
const INPUT: usize = 13;
/// The lanes the stores write, from `dp + 128`, and the duplex's rate after
/// them: the journal.
const STORED: usize = 2 * OUT2S + OUT1S;
const STATE: usize = 8;
/// The stores, 8 lanes each but the last.
const STORES: usize = STORED.div_ceil(8);
/// The guest's lanes the call reads and writes: the two loads' 16, then
/// the journal's.
const LANES: usize = 16 + STORED + STATE;
/// The duplex's constants, a message's tag and length.
const KA: u64 = 0x5a;
const KB: u64 = 13;
/// The powers, `α^0 … α^{DIM−1}`: `FAMILY_128`'s block, whose first 64 are
/// `FAMILY_64`'s.
const DIM: usize = rx::dim(false);
/// The values sent by `OUT2`, then by `OUT1`.
const OUT2S: usize = 11;
const OUT1S: usize = 3;
/// The ops: two loads, eight inputs, the 21 arithmetic ops, the powers and
/// their `TABLE`s, the root's and the nonce's, two challenges, the duplex's
/// three and its squeeze's `IN2`, the outputs and the stores.
const N: usize = 2
    + 8
    + 21
    + DIM
    + 2 * DIM
    + 4
    + (rx::picks(false) + 2)
    + (rx::picks(true) + 2)
    + 4
    + OUT2S
    + OUT1S
    + STORES;

/// `p − 2^16`: `CONST (−2^16, 0)`.
const MINUS_2_16: u64 = guest_sdk::rx::fp_sub(0, 1 << 16);

// A `const`, not a `static`: only `rx_programs!` reads it, at compile time,
// so its records are in the section alone and no copy is in RAM.
#[allow(clippy::large_const_arrays)]
const OPS: [Record; N] = {
    let mut p = rx::Program::<N>::new();

    // The inputs: each lane loaded and sent to its slot's port.
    let load = p.io(Io {
        lanes: [Lane::NONE.load().pout(); 8],
        ..Io::NONE
    });
    let mut lanes = [Lane::NONE; 8];
    let mut j = 0;
    while j < INPUT - 8 {
        lanes[j] = Lane::NONE.load().pout();
        j += 1;
    }
    let fold_in = p.io(Io {
        lanes,
        base: 64,
        ..Io::NONE
    });
    let a = p.in2(rx::lane(load, 0));
    let b = p.in2(rx::lane(load, 2));
    let c = p.in2(rx::lane(load, 4));
    let x = p.in1(rx::lane(load, 6));
    let idx = p.in1(rx::lane(load, 7));
    let alpha = p.in2(rx::lane(fold_in, 0));
    let root = p.in2(rx::lane(fold_in, 2));
    let nonce = p.in1(rx::lane(fold_in, 4));
    assert!(nonce == root + 1, "the root and the nonce are consecutive");

    // Every arithmetic kind but the ports.
    let k = p.konst(3, 5);
    let sum = p.add(a, b);
    let diff = p.sub(a, b);
    let prod = p.mul(a, b);
    let fma = p.muladd(a, b, c);
    let inverse = p.inv(a);
    let one = p.mul(a, inverse);
    let unit = p.konst(1, 0);
    let eq = p.assert_equal(one, unit);
    let nothing = p.sub(a, a);
    let zero = p.assert_zero(nothing);
    let high = p.split(x, 16);
    let bounded = p.range(high, 32);
    let minus = p.konst(MINUS_2_16, 0);
    let low = p.muladd(high, minus, x);
    let low_bounded = p.range(low, 16);
    let block = p.konst(100, 1);
    p.konst(200, 2);
    p.konst(300, 3);
    p.konst(400, 4);
    let picked = p.read(idx, block, 4);

    // The powers, consecutive ops, then the challenges' TABLE entries.
    let first = p.konst(1, 0);
    let mut power = first;
    while power < first + DIM - 1 {
        power = p.mul(power, alpha);
    }
    let powers = p.entries(first, DIM);
    let fold = p.entries(root, 2);
    let c128 = p.challenge(false, powers, fold, 3);
    let c64 = p.challenge(true, powers, fold, 5);

    // The duplex.
    let mut lanes = [Lane::NONE; 8];
    lanes[0] = Lane::NONE.ka().ar();
    lanes[1] = Lane::NONE.kb().ac();
    let kept = p.io(Io {
        fresh: true,
        keep: true,
        lanes,
        ka: KA,
        kb: KB,
        ..Io::NONE
    });
    let mut lanes = [Lane::NONE; 8];
    lanes[0] = Lane::NONE.sq();
    lanes[1] = Lane::NONE.sq();
    lanes[2] = Lane::NONE.xc().ar();
    let permuted = p.io(Io {
        rd: true,
        prev: rx::back(kept + 1, kept),
        perm: true,
        lanes,
        ..Io::NONE
    });
    let squeezed = p.in2(rx::squeezed(permuted, 0));
    p.io(Io {
        rd: true,
        prev: rx::back(squeezed + 1, permuted),
        lanes: [Lane::NONE.xr().store(); 8],
        base: 128 + 8 * STORED as u64,
        ..Io::NONE
    });

    // The outputs, lane `l` of the journal to slot `l mod 8` of store
    // `l / 8`, which follow them.
    let stores = p.next() + OUT2S + OUT1S;
    let pairs = [
        k, sum, diff, prod, fma, inverse, eq, picked, c128, c64, squeezed,
    ];
    let mut i = 0;
    while i < OUT2S {
        let l = 2 * i;
        p.out2(pairs[i], rx::lane(stores + l / 8, l % 8));
        i += 1;
    }
    let bases = [zero, bounded, low_bounded];
    let mut i = 0;
    while i < OUT1S {
        let l = 2 * OUT2S + i;
        p.out1(bases[i], rx::lane(stores + l / 8, l % 8));
        i += 1;
    }
    let mut s = 0;
    while s < STORES {
        let mut lanes = [Lane::NONE; 8];
        let mut j = 0;
        while j < 8 && 8 * s + j < STORED {
            lanes[j] = Lane::NONE.pin().store();
            j += 1;
        }
        p.io(Io {
            lanes,
            base: 128 + 64 * s as u64,
            ..Io::NONE
        });
        s += 1;
    }
    p.finish()
};

guest_sdk::rx_programs!(OPS);
guest_sdk::entry!(main);

fn main() {
    let input = guest_sdk::public_input();
    assert!(
        input.len() == 8 * INPUT,
        "rx-ops: the public input is 13 lanes"
    );
    // Lanes 0–7 for the first load, 8–12 for the second, the journal's from
    // 16.
    let mut lanes = [0u64; LANES];
    for (i, lane) in input.chunks_exact(8).enumerate() {
        lanes[i] = u64::from_le_bytes(lane.try_into().expect("8 bytes"));
    }
    let mut frame = rx::Frame::new(0, N as u32, lanes.as_mut_ptr().cast());
    // SAFETY: the call loads lanes 0–12 of `lanes` and stores lanes 16–48,
    // all in `lanes`, which no reference holds across it.
    unsafe { rx::rx_run(&mut frame) };
    for lane in &lanes[16..] {
        guest_sdk::commit(&lane.to_le_bytes());
    }
}
