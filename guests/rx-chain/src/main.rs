#![no_std]
#![no_main]
//! A hash chain on the recursion coprocessor, one `RX_IO` op and one
//! permutation a link: the check of the stage that builds RX
//! (`docs/spec/rx.md` §8), whose rows a link are `RX_IO`'s one and
//! `RX_ROUNDS`' sixteen.
//!
//! A call runs one of two programs over its own 16 lanes of the chain, a
//! short one of [`SHORT`] links or a long one of [`LONG`]: op 0 reads the
//! transcript's initial state, absorbs the call's 8 lanes in over its rate
//! and permutes; each later link reads the state the op before left and
//! permutes it; the last op stores the rate of the state the last link left
//! as the next 8 lanes. So call `c` takes the chain's lanes `8c … 8c + 7` to
//! lanes `8c + 8 … 8c + 15`, which call `c + 1` reads:
//!
//! ```text
//! d_0 = seed,   d_{c+1} = the first 8 lanes of P^links(d_c ‖ IV_8 … IV_15)
//! ```
//!
//! `P` the Poseidon2 permutation, `IV` the transcript's initial state
//! (`docs/spec/transcript.md` §1, §2) and `links` the call's program's,
//! which a host recomputes. The short calls run first, then the long ones.
//! A long call's 4,200 permutations, after 40 short calls' 4,000, cross two
//! of `RX_ROUNDS`' shards at `2^16`, 4,096 permutations each: one call, one
//! step of the executor, hands over two shards of one family.
//!
//! # The public input
//!
//! ```text
//!   0..4     calls    u32 LE, short calls
//!   4..8     long     u32 LE, long calls
//!   8..72    seed     8 lanes, u64 LE each, each below p
//! ```
//!
//! # The journal
//!
//! ```text
//!   0..4     links    u32 LE, calls × SHORT + long × LONG
//!   4..68    d_last   8 lanes, u64 LE each
//! ```

extern crate alloc;

use alloc::vec;

use guest_sdk::rx::{self, Io, Lane, Record};
use guest_sdk::Digest;

/// A short call's links, each one op and one permutation; with its frame
/// row and its storing op, two more `RX_IO` rows. Not a divisor of the
/// 4,096 permutations an `RX_ROUNDS` shard holds at `2^16`, so a shard of a
/// long chain of short calls ends inside a call.
const SHORT: usize = 100;
/// A long call's links: more than a shard of `RX_ROUNDS` at `2^16`.
const LONG: usize = 4_200;

/// A chain's program of `N − 1` links and its storing op, over a data
/// pointer `dp`: the first link absorbs the 8 lanes at `dp`, and the last op
/// stores 8 at `dp + 64`.
const fn chain<const N: usize>() -> [Record; N] {
    let links = N - 1;
    let mut p = rx::Program::<N>::new();
    p.io(Io {
        fresh: true,
        perm: true,
        lanes: [Lane::NONE.load().ar(); 8],
        ..Io::NONE
    });
    while p.next() < links {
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
        prev: rx::back(links, links - 1),
        lanes: [Lane::NONE.xr().store(); 8],
        base: 64,
        ..Io::NONE
    });
    p.finish()
}

// `const`s, not `static`s: only `rx_programs!` reads them, at compile time,
// so their records are in the section alone and no copy is in RAM.
#[allow(clippy::large_const_arrays)]
const SHORT_CHAIN: [Record; SHORT + 1] = chain();
#[allow(clippy::large_const_arrays)]
const LONG_CHAIN: [Record; LONG + 1] = chain();

guest_sdk::rx_programs!(SHORT_CHAIN, LONG_CHAIN);
guest_sdk::entry!(main);

/// Where each program starts: the short one at rpc 0, the long one after it.
const SHORT_RPC: u32 = 0;
const LONG_RPC: u32 = rx::first_rpc(&[&SHORT_CHAIN, &LONG_CHAIN], 1);

fn main() {
    let input = guest_sdk::public_input();
    assert!(
        input.len() == 8 + 64,
        "rx-chain: the public input is two u32s and 8 lanes"
    );
    let word = |at: usize| u32::from_le_bytes(input[at..at + 4].try_into().expect("4 bytes"));
    let (calls, long) = (word(0) as usize, word(4) as usize);
    let lanes: [u64; 8] = core::array::from_fn(|j| {
        u64::from_le_bytes(input[8 + 8 * j..16 + 8 * j].try_into().expect("8 bytes"))
    });
    let seed = Digest::new(lanes).expect("rx-chain: every seed lane is below p");

    let mut chain = vec![0u64; 8 * (calls + long + 1)];
    chain[..8].copy_from_slice(seed.lanes());
    for c in 0..calls + long {
        let (prog, count) = match c < calls {
            true => (SHORT_RPC, SHORT + 1),
            false => (LONG_RPC, LONG + 1),
        };
        let data = chain[8 * c..].as_mut_ptr();
        let mut frame = rx::Frame::new(prog, count as u32, data.cast());
        // SAFETY: the call loads lanes 8c … 8c + 7 of `chain` and stores
        // lanes 8c + 8 … 8c + 15, both in `chain`, which no reference holds
        // across it.
        unsafe { rx::rx_run(&mut frame) };
    }

    let links = calls * SHORT + long * LONG;
    guest_sdk::commit(&(links as u32).to_le_bytes());
    for lane in &chain[8 * (calls + long)..] {
        guest_sdk::commit(&lane.to_le_bytes());
    }
}
