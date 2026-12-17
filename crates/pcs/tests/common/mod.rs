//! What the opening suites share: columns of every backing a shard holds; a
//! shard of them committed under its root level, at a random point; and a
//! batch of such shards, opened and checked.

#![allow(dead_code)]

use field::{Fp, Fp2};
use pcs::params::Level;
use pcs::sample::setup_prefix;
use pcs::{
    check_claim, commit, setup_need, Opener, Proof, Schedule, Setup, Shape, Shard, ShardOpener,
    Source, SETUP_LEN,
};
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
    let s = Schedule::new(std::slice::from_ref(&shape)).expect("a table plans it");
    (s, shape.root().expect("a root level"))
}

/// `setup` with zeros past its end to the setup's length, the one
/// `check_claim` takes: a claim made over a case's short setup reads it so.
pub fn full(setup: &[Fp]) -> Vec<Fp> {
    let mut v = setup.to_vec();
    v.resize(SETUP_LEN, Fp::ZERO);
    v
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

/// [`case`]'s shard with every column zero, at a random point: every value
/// is 0, and so is every witness the opening folds, every fold's claim `v`
/// and the terminal's response `z`.
pub fn zero_case(seed: u64, n: u32, groups: &[usize]) -> Case {
    let mut rng = test_support::Rng::new(seed);
    let (schedule, root) = schedule(n, groups);
    let setup = setup_prefix(setup_need(&schedule));
    let cols: Vec<Vec<MultilinearPoly>> = groups
        .iter()
        .map(|&g| {
            (0..g)
                .map(|_| MultilinearPoly::new(PolyBacking::Fp(vec![Fp::ZERO; 1 << n])))
                .collect()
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
    let values = vec![Fp2::ZERO; groups.iter().sum()];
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
    prove_over(c, &c.setup, t)
}

/// [`prove`] over `setup`, of which the case's setup is a prefix, such as
/// the key's whole setup. The two openings agree up to the first scan's
/// rounds: a scan's rounds and `s`, and the merge, read `S̃` on all of
/// `{0,1}^22`, past the prefix (`docs/spec/pcs.md` §4.1, §7.3).
pub fn prove_over(c: &Case, setup: &[Fp], t: &mut Transcript) -> pcs::Proof {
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
    pcs::open(t, setup, &[shard])
}

/// A batch: its commitments — a column group's columns and opener, a family's
/// `S` once however many shards hold it — and its shards in order.
pub struct Batch {
    pub setup: Setup,
    pub commitments: Vec<(Vec<MultilinearPoly>, Opener)>,
    pub shards: Vec<Held>,
}

/// One shard of a batch: its shape, its column groups' commitments as
/// indices into the batch's, its point and its values.
pub struct Held {
    pub shape: Shape,
    pub commitments: Vec<usize>,
    pub point: Vec<Fp2>,
    pub values: Vec<Fp2>,
}

/// A batch of shards of `shapes`, `(n, columns of each column group)`, each
/// group committed under its shard's root level over the key's setup, each
/// shard at a random point. For each `(from, to)` of `keys`, shard `to`'s
/// last column group is shard `from`'s commitment, as a family's `S` is.
pub fn batch(seed: u64, shapes: &[(u32, &[usize])], keys: &[(usize, usize)]) -> Batch {
    let mut rng = test_support::Rng::new(seed);
    let setup = Setup::shared();
    let mut commitments: Vec<(Vec<MultilinearPoly>, Opener)> = Vec::new();
    let mut shards: Vec<Held> = Vec::new();
    for (i, &(n, groups)) in shapes.iter().enumerate() {
        let shape = Shape {
            num_vars: n,
            columns: groups.to_vec(),
        };
        let root = shape.root().expect("a root level");
        let key = keys.iter().find(|k| k.1 == i).map(|&(from, _)| {
            assert_eq!(shards[from].shape, shape, "a key commitment of one family");
            *shards[from].commitments.last().expect("a column group")
        });
        let mut own = Vec::new();
        let mut first = 0;
        for (j, &cols) in groups.iter().enumerate() {
            first += cols;
            match key.filter(|_| j + 1 == groups.len()) {
                Some(c) => own.push(c),
                None => {
                    let cs = columns(&mut rng, n, root.d_a, first - cols, cols);
                    let refs: Vec<&MultilinearPoly> = cs.iter().collect();
                    let o = commit(setup.prefix(), &root, &Source::Columns(&refs));
                    commitments.push((cs, o));
                    own.push(commitments.len() - 1);
                }
            }
        }
        let point: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
        let values = own
            .iter()
            .flat_map(|&c| commitments[c].0.iter().map(|col| col.evaluate(&point)))
            .collect();
        shards.push(Held {
            shape,
            commitments: own,
            point,
            values,
        });
    }
    Batch {
        setup,
        commitments,
        shards,
    }
}

/// The batch's opening, in a fresh transcript.
pub fn open(b: &Batch) -> Proof {
    open_with(b, |shards| {
        pcs::open(&mut Transcript::new(), b.setup.prefix(), shards)
    })
}

/// The batch's shards as the prover holds them, handed to `open`.
pub fn open_with(b: &Batch, open: impl FnOnce(&[ShardOpener]) -> Proof) -> Proof {
    let refs: Vec<Vec<&MultilinearPoly>> = b
        .commitments
        .iter()
        .map(|(cs, _)| cs.iter().collect())
        .collect();
    let shards: Vec<ShardOpener> = b
        .shards
        .iter()
        .map(|sh| ShardOpener {
            commitments: sh
                .commitments
                .iter()
                .map(|&c| (&b.commitments[c].1, Source::Columns(&refs[c])))
                .collect(),
            point: &sh.point,
            values: &sh.values,
        })
        .collect();
    open(&shards)
}

/// The batch's shards as the verifier is given them.
pub fn shards(b: &Batch) -> Vec<Shard<'_>> {
    b.shards
        .iter()
        .map(|sh| Shard {
            commitments: sh
                .commitments
                .iter()
                .map(|&c| (&b.commitments[c].1.commitment, b.commitments[c].0.len()))
                .collect(),
            point: &sh.point,
            values: &sh.values,
        })
        .collect()
}

/// Verify `proof` of `shards`, a batch over `b`'s setup, in a fresh
/// transcript, then check the setup claim it returns against that setup: the
/// whole of an opening's acceptance (`docs/spec/pcs.md` §7.3).
pub fn check(b: &Batch, shards: &[Shard], proof: &Proof) -> Result<(), pcs::Error> {
    let claim = pcs::verify(&mut Transcript::new(), shards, proof)?;
    check_claim(b.setup.prefix(), &claim)
}

/// The menu's family kinds side by side: `M`, `W` and `S` twice — under
/// `keys` `[(0, 3)]` the family's second shard holds the first's `S` opener,
/// at its own point; `M` and `S` with no `W`, at two heights; and `M` and `W`
/// with no `S`.
pub const FIVE: [(u32, &[usize]); 5] = [
    (13, &[3, 1, 2]),
    (12, &[2, 1]),
    (12, &[4, 6]),
    (13, &[3, 1, 2]),
    (16, &[2, 1]),
];
