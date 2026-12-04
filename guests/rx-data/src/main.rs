#![no_std]
#![no_main]
//! The recursion coprocessor's data mode (`docs/spec/rx.md` §5.4): folding
//! challenges whose `CHECK` takes its coordinate from a port, an `OUT1` of a
//! value the program computed from its input, beside one at a constant
//! coordinate, in one call whose values a host knows without it.
//!
//! The program [`OPS`] runs over a data pointer `dp`, the guest's 14 lanes:
//!
//! - an `RX_IO` op loads the 6 input lanes at `dp` and sends each to a port
//!   of its own, which `IN2` and `IN1` take as values: `α`, the root, the
//!   nonce and `x`;
//! - the coordinates `x + 3` and `x·x + 5`, base values as `x` is;
//! - the powers `α^0 … α^127`, by `CONST (1, 0)` and `MUL`s, and the root
//!   and the nonce as `TABLE` entries, each by an `OUT2` to its ports;
//! - a `FAMILY_128` challenge at coordinate `x + 3` and a `FAMILY_64` one at
//!   `x·x + 5`, each in the data mode: an `OUT1` of its coordinate to its
//!   `CHECK`'s lane slot 2 before its first `PICK`; then a `FAMILY_128` one
//!   at the constant coordinate 3; each `c(α)` taken by an `IN2` from its
//!   `CHECK`'s ports;
//! - the three values by `OUT2` to the ports of an `RX_IO` op, which stores
//!   them at `dp + 64`.
//!
//! # The public input
//!
//! ```text
//!   0..48   6 lanes, u64 LE each, each below p:
//!           α.c0 α.c1 root.c0 root.c1 nonce x
//! ```
//!
//! # The journal
//!
//! ```text
//!   6 lanes, u64 LE each: c(α) of the FAMILY_128 challenge at x + 3, of the
//!   FAMILY_64 one at x·x + 5, and of the FAMILY_128 one at 3, c0 then c1
//! ```
//!
//! At `x = 0` the first and the third are one challenge, drawn in each mode.

use guest_sdk::rx::{self, Io, Lane, Record};

/// The input's lanes, at `dp`.
const INPUT: usize = 6;
/// The values the call stores, two lanes each, from `dp + 64`: the journal.
const VALUES: usize = 3;
const STORED: usize = 2 * VALUES;
/// The guest's lanes: the load's 8, then the journal's.
const LANES: usize = 8 + STORED;
/// The powers, `α^0 … α^{DIM−1}`: `FAMILY_128`'s block, whose first 64 are
/// `FAMILY_64`'s.
const DIM: usize = rx::dim(false);
/// The ops: the load, the four inputs, the two constants and three ops of
/// the coordinates, the powers and their `TABLE`s, the root's and the
/// nonce's, two data challenges, each with its `OUT1`, a constant one, the
/// outputs and the store.
const N: usize = 1
    + 4
    + 5
    + DIM
    + 2 * DIM
    + 4
    + (1 + rx::picks(false) + 2)
    + (1 + rx::picks(true) + 2)
    + (rx::picks(false) + 2)
    + VALUES
    + 1;

// A `const`, not a `static`: only `rx_programs!` reads it, at compile time,
// so its records are in the section alone and no copy is in RAM.
#[allow(clippy::large_const_arrays)]
const OPS: [Record; N] = {
    let mut p = rx::Program::<N>::new();

    // The inputs: each lane loaded and sent to its slot's port.
    let mut lanes = [Lane::NONE; 8];
    let mut j = 0;
    while j < INPUT {
        lanes[j] = Lane::NONE.load().pout();
        j += 1;
    }
    let load = p.io(Io { lanes, ..Io::NONE });
    let alpha = p.in2(rx::lane(load, 0));
    let root = p.in2(rx::lane(load, 2));
    let nonce = p.in1(rx::lane(load, 4));
    let x = p.in1(rx::lane(load, 5));
    assert!(nonce == root + 1, "the root and the nonce are consecutive");

    // The coordinates, computed.
    let three = p.konst(3, 0);
    let five = p.konst(5, 0);
    let at128 = p.add(x, three);
    let square = p.mul(x, x);
    let at64 = p.add(square, five);

    // The powers, consecutive ops, then the challenges' TABLE entries.
    let first = p.konst(1, 0);
    let mut power = first;
    while power < first + DIM - 1 {
        power = p.mul(power, alpha);
    }
    let powers = p.entries(first, DIM);
    let fold = p.entries(root, 2);
    let d128 = p.challenge_at(false, powers, fold, at128);
    let d64 = p.challenge_at(true, powers, fold, at64);
    let k128 = p.challenge(false, powers, fold, 3);

    // The outputs, value `v` to lanes `2v` and `2v + 1` of the store after
    // them.
    let store = p.next() + VALUES;
    let values = [d128, d64, k128];
    let mut v = 0;
    while v < VALUES {
        p.out2(values[v], rx::lane(store, 2 * v));
        v += 1;
    }
    let mut lanes = [Lane::NONE; 8];
    let mut j = 0;
    while j < STORED {
        lanes[j] = Lane::NONE.pin().store();
        j += 1;
    }
    p.io(Io {
        lanes,
        base: 64,
        ..Io::NONE
    });
    p.finish()
};

guest_sdk::rx_programs!(OPS);
guest_sdk::entry!(main);

fn main() {
    let input = guest_sdk::public_input();
    assert!(
        input.len() == 8 * INPUT,
        "rx-data: the public input is 6 lanes"
    );
    // Lanes 0–5 for the load, the journal's from 8.
    let mut lanes = [0u64; LANES];
    for (i, lane) in input.chunks_exact(8).enumerate() {
        lanes[i] = u64::from_le_bytes(lane.try_into().expect("8 bytes"));
    }
    let mut frame = rx::Frame::new(0, N as u32, lanes.as_mut_ptr().cast());
    // SAFETY: the call loads lanes 0–5 of `lanes` and stores lanes 8–13, all
    // in `lanes`, which no reference holds across it.
    unsafe { rx::rx_run(&mut frame) };
    for lane in &lanes[8..] {
        guest_sdk::commit(&lane.to_le_bytes());
    }
}
