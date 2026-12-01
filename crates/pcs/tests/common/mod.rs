//! What the opening suites share: columns of every backing a shard holds, and
//! a shard of them committed under its root level, at a random point.

#![allow(dead_code)]

use field::{Fp, Fp2};
use pcs::params::Level;
use pcs::sample::setup_prefix;
use pcs::{commit, open, setup_need, Grouping, Opener, Schedule, Shape, ShardOpener, Source};
use poly::{MultilinearPoly, PolyBacking};
use transcript::Transcript;

pub fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

/// Every other entry a word on a balanced base-`2^16` digit carry, the rest
/// random.
fn word(rng: &mut test_support::Rng, i: usize) -> u32 {
    const CARRIES: [u32; 8] = [
        0x7fff,
        0x8000,
        0xffff,
        0x1_8000,
        0x7fff_8000,
        0xffff_7fff,
        0xffff_8000,
        u32::MAX,
    ];
    if i.is_multiple_of(2) {
        CARRIES[i / 2 % CARRIES.len()]
    } else {
        rng.next_u64() as u32
    }
}

/// Columns `first..first + cols` of `2^n` entries, column `c` of the `c`th
/// backing a shard holds, the most digit planes first: field elements, 32-
/// and 16-bit words on their carries, bytes, packed bits, and a setup column's
/// `MINUS_ONE` padding. Every other ring of `d` entries is zero, offset by
/// column, so the root's scratch digits meet a nonzero ring and then a zero
/// one in both the commitment's order and the response's, and the response's
/// meet a backing of fewer digit planes after a wider one.
pub fn columns(
    rng: &mut test_support::Rng,
    n: u32,
    d: usize,
    first: usize,
    cols: usize,
) -> Vec<MultilinearPoly> {
    let len = 1usize << n;
    (first..first + cols)
        .map(|c| {
            let zero = |i: usize| (i / d + c) % 2 == 1;
            let backing = match c % 6 {
                0 => PolyBacking::Fp(
                    (0..len)
                        .map(|i| match zero(i) {
                            true => Fp::ZERO,
                            false => Fp::from_u64(rng.next_u64()),
                        })
                        .collect(),
                ),
                1 => PolyBacking::U32(
                    (0..len)
                        .map(|i| if zero(i) { 0 } else { word(rng, i) })
                        .collect(),
                ),
                2 => PolyBacking::U16(
                    (0..len)
                        .map(|i| if zero(i) { 0 } else { word(rng, i) as u16 })
                        .collect(),
                ),
                3 => PolyBacking::U8(
                    (0..len)
                        .map(|i| if zero(i) { 0 } else { rng.next_u64() as u8 })
                        .collect(),
                ),
                4 => {
                    let mut limbs = vec![0u64; len / 64];
                    for i in (0..len).filter(|&i| !zero(i) && !rng.next_u64().is_multiple_of(3)) {
                        limbs[i / 64] |= 1 << (i % 64);
                    }
                    PolyBacking::U1(limbs, len)
                }
                _ => PolyBacking::Fp(
                    (0..len)
                        .map(|i| match i < len / 3 {
                            true => Fp::from_u64(rng.next_u64() % 4096),
                            false => Fp::MINUS_ONE,
                        })
                        .collect(),
                ),
            };
            MultilinearPoly::new(backing)
        })
        .collect()
}

/// The one-shard schedule of columns of `2^n` entries in groups of
/// `groups[g]`, and its root level.
pub fn schedule(n: u32, groups: &[usize]) -> (Schedule, Level) {
    let shape = Shape {
        num_vars: n,
        columns: groups.to_vec(),
    };
    let s = Schedule::new(std::slice::from_ref(&shape), Grouping::Shard).expect("a table plans it");
    (s, shape.root().expect("a root level"))
}

/// One shard: its column groups, each committed under the shard's root level,
/// its point and its values, over the setup prefix its opening alone needs.
pub struct Case {
    pub setup: Vec<Fp>,
    pub groups: Vec<Vec<MultilinearPoly>>,
    pub openers: Vec<Opener>,
    pub point: Vec<Fp2>,
    pub values: Vec<Fp2>,
}

pub fn case(seed: u64, n: u32, groups: &[usize]) -> Case {
    let mut rng = test_support::Rng::new(seed);
    let (schedule, root) = schedule(n, groups);
    let setup = setup_prefix(setup_need(&schedule));
    let d = root.d_a;
    let mut first = 0;
    let cols: Vec<Vec<MultilinearPoly>> = groups
        .iter()
        .map(|&g| {
            first += g;
            columns(&mut rng, n, d, first - g, g)
        })
        .collect();
    let openers = cols
        .iter()
        .map(|g| {
            let refs: Vec<&MultilinearPoly> = g.iter().collect();
            commit(&setup, &root, &Source::Columns(&refs))
        })
        .collect();
    let point: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
    let values = cols.iter().flatten().map(|c| c.evaluate(&point)).collect();
    Case {
        setup,
        groups: cols,
        openers,
        point,
        values,
    }
}

/// The case's opening, a batch of its one shard, in `t`.
pub fn prove(c: &Case, t: &mut Transcript) -> pcs::Proof {
    let refs: Vec<Vec<&MultilinearPoly>> = c.groups.iter().map(|g| g.iter().collect()).collect();
    let shard = ShardOpener {
        commitments: c
            .openers
            .iter()
            .zip(&refs)
            .map(|(o, r)| (o, Source::Columns(r)))
            .collect(),
        point: &c.point,
        values: &c.values,
    };
    open(t, &c.setup, &[shard])
}
