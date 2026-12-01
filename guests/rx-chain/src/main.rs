#![no_std]
#![no_main]
//! A hash chain on the recursion coprocessor, one `RX_IO` op and one
//! permutation a link: the check of the stage that builds RX
//! (`docs/spec/rx.md` §8), whose rows a link are `RX_IO`'s one and
//! `RX_ROUNDS`' sixteen.
//!
//! Each call runs the program [`CHAIN`] over its own 16 lanes of the chain:
//! op 0 reads the transcript's initial state, absorbs the call's 8 lanes in
//! over its rate and permutes; ops 1 to `LINKS − 1` each read the state the
//! op before left and permute it; the last op stores the rate of the state
//! the last link left as the next 8 lanes. So call `c` takes the chain's
//! lanes `8c … 8c + 7` to lanes `8c + 8 … 8c + 15`, which call `c + 1` reads:
//!
//! ```text
//! d_0 = seed,   d_{c+1} = the first 8 lanes of P^LINKS(d_c ‖ IV_8 … IV_15)
//! ```
//!
//! `P` the Poseidon2 permutation and `IV` the transcript's initial state
//! (`docs/spec/transcript.md` §1, §2), which a host recomputes.
//!
//! # The public input
//!
//! ```text
//!   0..4     calls    u32 LE
//!   4..68    seed     8 lanes, u64 LE each, each below p
//! ```
//!
//! # The journal
//!
//! ```text
//!   0..4     links    u32 LE, calls × LINKS
//!   4..68    d_calls  8 lanes, u64 LE each
//! ```

extern crate alloc;

use alloc::vec;

use guest_sdk::rx::{self, Io, Lane, Record};
use guest_sdk::Digest;

/// A call's links: each one op and one permutation. The call is these and
/// its frame row and its storing op, two `RX_IO` rows. Not a divisor of the
/// 4,096 permutations an `RX_ROUNDS` shard holds at `2^16`, so a shard of a
/// long chain ends inside a call.
const LINKS: usize = 100;

/// The chain's program, `LINKS + 1` ops over a data pointer `dp`: the first
/// link absorbs the 8 lanes at `dp`, and the last op stores 8 at `dp + 64`.
const CHAIN: [Record; LINKS + 1] = {
    let mut p = rx::Program::<{ LINKS + 1 }>::new();
    p.io(Io {
        fresh: true,
        perm: true,
        lanes: [Lane::NONE.load().ar(); 8],
        ..Io::NONE
    });
    while p.next() < LINKS {
        let t = p.next();
        p.io(Io {
            rd: true,
            perm: true,
            prev: rx::back(t, t - 1),
            ..Io::NONE
        });
    }
    p.io(Io {
        rd: true,
        prev: rx::back(LINKS, LINKS - 1),
        lanes: [Lane::NONE.xr().store(); 8],
        base: 64,
        ..Io::NONE
    });
    p.finish()
};

guest_sdk::rx_programs!(CHAIN);
guest_sdk::entry!(main);

fn main() {
    let input = guest_sdk::public_input();
    assert!(
        input.len() == 4 + 64,
        "rx-chain: the public input is a u32 and 8 lanes"
    );
    let calls = u32::from_le_bytes(input[..4].try_into().expect("4 bytes")) as usize;
    let lanes: [u64; 8] = core::array::from_fn(|j| {
        u64::from_le_bytes(input[4 + 8 * j..12 + 8 * j].try_into().expect("8 bytes"))
    });
    let seed = Digest::new(lanes).expect("rx-chain: every seed lane is below p");

    let mut chain = vec![0u64; 8 * (calls + 1)];
    chain[..8].copy_from_slice(seed.lanes());
    for c in 0..calls {
        let data = chain[8 * c..].as_mut_ptr();
        let mut frame = rx::Frame::new(0, LINKS as u32 + 1, data.cast());
        // SAFETY: the call loads lanes 8c … 8c + 7 of `chain` and stores
        // lanes 8c + 8 … 8c + 15, both in `chain`, which no reference holds
        // across it.
        unsafe { rx::rx_run(&mut frame) };
    }

    guest_sdk::commit(&((calls * LINKS) as u32).to_le_bytes());
    for lane in &chain[8 * calls..] {
        guest_sdk::commit(&lane.to_le_bytes());
    }
}
