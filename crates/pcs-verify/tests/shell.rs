//! The whole-shell sampler (`docs/spec/pcs.md` §2, R8), which `RX_CHAL`
//! proves (`docs/spec/rx.md` §2.4), so the two must agree bit for bit: its
//! constants against the spec's decimals and the `CHECK` row's, its draws
//! against `tests/vectors/shell.txt` (Python's integers, nothing of this
//! crate's), the unranking a bijection on small shells enumerated whole, a
//! rank the sum of `RX_BINOMIAL`'s entries, and the three-limb arithmetic
//! against `u128`.

use std::collections::BTreeSet;

use field::{Fp, Fp2, A64_C5};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::ring::Sparse;
use pcs_verify::sample::{
    binomial, fold_challenges, Family, Member, Shell, Stream, CHALLENGE_DOMAIN, U192,
};

const FAMILIES: [Family; 2] = [FAMILY_128, FAMILY_64];

/// The known answers, one family's constants then its draws.
const VECTORS: &str = include_str!("vectors/shell.txt");

/// SplitMix64, for test randomness without a dependency.
struct Rng(u64);

impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn u128(&mut self) -> u128 {
        ((self.u64() as u128) << 64) | (self.u64() as u128)
    }

    /// Three limbs shifted down at random, so every bit length occurs.
    fn u192(&mut self) -> U192 {
        U192([self.u64(), self.u64(), self.u64()]) >> (self.u64() % 192) as u32
    }

    fn lanes(&mut self) -> [Fp; 3] {
        [(); 3].map(|_| Fp::from_u64(self.u64()))
    }
}

fn one() -> U192 {
    U192::from(1u64)
}

/// `2^s·rank + signs`.
fn index(f: Family, rank: u128, signs: u64) -> U192 {
    U192::from(rank)
        .checked_shl(f.s() as u32)
        .and_then(|x| x.checked_add(U192::from(signs)))
        .expect("an index is below 2^192")
}

fn log2(x: U192) -> f64 {
    let v = x.0[0] as f64 + x.0[1] as f64 * 2f64.powi(64) + x.0[2] as f64 * 2f64.powi(128);
    v.log2()
}

/// Tenths, as the spec rounds a `log2`.
fn tenths(v: f64) -> f64 {
    (v * 10.0).round()
}

// ---------------------------------------------------------------------------
// The constants
// ---------------------------------------------------------------------------

/// `p³ = 2^192 − 177·2^128 + 10443·2^64 − 205379`, by hand.
#[test]
fn p_cubed_is_its_expansion() {
    let want = U192([u64::MAX - 205_379 + 1, 10_443 - 1, u64::MAX - 177 + 1]);
    assert_eq!(U192::p_cubed(), want);
}

/// pcs.md §2 and rx.md §2.4: `K = ⌊p³/|C_0|⌋` is 5995609810320491768 for
/// `FAMILY_128` and 17353683722789471267 for `FAMILY_64`, and the three-limb
/// arithmetic holds it between `K·|C_0| ≤ p³ < (K + 1)·|C_0|`.
#[test]
fn k_is_the_specs_and_the_floor_of_p_cubed_over_the_shell() {
    let p3 = U192::p_cubed();
    for (f, k) in [
        (FAMILY_128, 5_995_609_810_320_491_768u64),
        (FAMILY_64, 17_353_683_722_789_471_267),
    ] {
        assert_eq!(f.k(), U192::from(k), "{f:?}: rx.md 2.4's K");
        let shell = Shell::new(f);
        assert_eq!((shell.k(), shell.size()), (f.k(), f.size()), "{f:?}");
        let below = f.size().mul_add(k, 0).expect("K·|C_0| ≤ p³");
        let above = below.checked_add(f.size()).expect("(K + 1)·|C_0| < 2^192");
        assert!(below <= p3 && p3 < above, "{f:?}: K is p³'s quotient");
    }
}

/// pcs.md §2: `|C_0|` is `2^129.6` and `2^128.1`, `B` is `2^98.6` and
/// `2^87.1`, and a coordinate refuses with probability `2^−62.9` and
/// `2^−65.3`, below `|C_0|/p³`.
#[test]
fn the_shells_sizes_and_refusals_are_the_specs() {
    let p3 = U192::p_cubed();
    for (f, size, ranks, refuse) in [
        (FAMILY_128, 1296.0, 986.0, -629.0),
        (FAMILY_64, 1281.0, 871.0, -653.0),
    ] {
        assert_eq!(f.s(), [31, 41][(f.dim == 64) as usize], "{f:?}");
        assert_eq!(tenths(log2(f.size())), size, "{f:?}: |C_0|");
        assert_eq!(tenths(log2(U192::from(f.ranks()))), ranks, "{f:?}: B");
        let k = f.k().to_u64().expect("K is below 2^64");
        let accepted = f.size().mul_add(k, 0).expect("K·|C_0| ≤ p³");
        let refused = p3.checked_sub(accepted).expect("K·|C_0| ≤ p³");
        assert!(refused < f.size(), "{f:?}: fewer than |C_0| refused");
        assert_eq!(tenths(log2(refused) - log2(p3)), refuse, "{f:?}");
    }
}

/// rx.md §5.4: the `CHECK` row holds its identity at `2^δ·N`, `δ` 1 for
/// `FAMILY_128` and 0 for `FAMILY_64`, where `2^δ·|C_0| = 2^32·G` and
/// `G = 2^(s+δ−32)·B` has the page's halfwords, low first.
#[test]
fn the_check_rows_g_is_the_shells() {
    for (f, delta, want) in [
        (FAMILY_128, 1, [37760, 14096, 3849, 41903, 22637, 10054, 6]),
        (FAMILY_64, 0, [0, 17368, 2524, 61614, 60991, 4127, 1]),
    ] {
        let g = U192::from(f.ranks())
            .checked_shl(f.s() as u32 + delta - 32)
            .expect("G is below 2^192");
        let halfwords: Vec<u64> = (0..8).map(|i| (g >> (16 * i)).0[0] & 0xFFFF).collect();
        assert_eq!(halfwords[..7], want, "{f:?}: G's halfwords");
        assert_eq!(halfwords[7], 0, "{f:?}: G has seven halfwords");
        assert_eq!(
            f.size().checked_shl(delta),
            g.checked_shl(32),
            "{f:?}: 2^δ·|C_0| = 2^32·G"
        );
    }
}

/// A shell's binomials are Pascal's triangle, the multiplicative formula's,
/// and `B` their product.
#[test]
fn the_shells_binomials_are_pascals_triangle() {
    for f in FAMILIES {
        let shell = Shell::new(f);
        for n in 0..=f.dim {
            for j in 0..=f.s() {
                assert_eq!(Some(shell.binomial(n, j)), binomial(n, j), "C({n}, {j})");
            }
        }
        let b = shell.binomial(f.dim, f.s()) * shell.binomial(f.s(), f.twos);
        assert_eq!(b, f.ranks(), "{f:?}: B");
    }
}

// ---------------------------------------------------------------------------
// The draws
// ---------------------------------------------------------------------------

/// A decimal below `2^192`, by schoolbook arithmetic on its own limbs.
fn decimal(s: &str) -> U192 {
    let mut limbs = [0u128; 3];
    for d in s.bytes() {
        assert!(d.is_ascii_digit(), "a decimal: {s}");
        let mut carry = (d - b'0') as u128;
        for l in limbs.iter_mut() {
            let v = *l * 10 + carry;
            *l = v & u64::MAX as u128;
            carry = v >> 64;
        }
        assert_eq!(carry, 0, "below 2^192: {s}");
    }
    U192(limbs.map(|l| l as u64))
}

/// A comma-separated list, `-` for none.
fn list(s: &str) -> Vec<u32> {
    if s == "-" {
        return Vec::new();
    }
    s.split(',').map(|x| x.parse().expect("a number")).collect()
}

fn family(name: &str) -> Family {
    match name {
        "FAMILY_128" => FAMILY_128,
        "FAMILY_64" => FAMILY_64,
        _ => panic!("no family {name}"),
    }
}

/// Every line of the vectors: a family's `B`, `|C_0|` and `K`; a draw's
/// refusal, or its quotient, rank, signs, support and twos, through both
/// [`Shell::split`] and [`Shell::draw`], with `N = k·|C_0| + index` and the
/// index again from the member.
#[test]
fn the_draws_are_the_vectors() {
    let (mut families, mut draws, mut refusals) = (0, 0, 0);
    let lines = VECTORS
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty());
    for line in lines {
        let w: Vec<&str> = line.split_whitespace().collect();
        let f = family(w[1]);
        let shell = Shell::new(f);
        match w[0] {
            "family" => {
                let dims = [w[2], w[3], w[4]].map(|x| x.parse::<usize>().expect("a number"));
                assert_eq!(dims, [f.dim, f.s(), f.twos], "{line}");
                assert_eq!(U192::from(f.ranks()), decimal(w[5]), "B: {line}");
                assert_eq!(shell.size(), decimal(w[6]), "|C_0|: {line}");
                assert_eq!(shell.k(), decimal(w[7]), "K: {line}");
                families += 1;
            }
            "draw" => {
                let lanes = [w[2], w[3], w[4]].map(|x| {
                    Fp::from_canonical(x.parse().expect("a number")).expect("a canonical lane")
                });
                let n = U192::from_lanes(lanes);
                assert_eq!(n.to_lanes(), Some(lanes), "{line}");
                if w[5] == "refuse" {
                    assert_eq!(shell.split(n), None, "{line}");
                    assert_eq!(shell.draw(lanes), None, "{line}");
                    refusals += 1;
                    continue;
                }
                let (k, at) = shell.split(n).unwrap_or_else(|| panic!("accepted: {line}"));
                assert_eq!(k, decimal(w[5]), "k: {line}");
                let signs: u64 = w[7].parse().expect("a number");
                let rank = decimal(w[6]).to_u128().expect("a rank is below 2^128");
                assert_eq!(at, index(f, rank, signs), "the index: {line}");
                let want = Member {
                    support: list(w[8]),
                    twos: list(w[9]),
                    signs,
                };
                assert_eq!(shell.unrank(at), want, "{line}");
                assert_eq!(shell.draw(lanes).as_ref(), Some(&want), "{line}");
                assert_eq!(shell.index(&want), Some(at), "{line}");
                let k = k.to_u64().expect("k is below K < 2^64");
                let again = shell.size().mul_add(k, 0).and_then(|x| x.checked_add(at));
                assert_eq!(again, Some(n), "N = k·|C_0| + index: {line}");
                draws += 1;
            }
            _ => panic!("no such line: {line}"),
        }
    }
    assert_eq!((families, draws, refusals), (2, 61, 5));
}

/// The acceptance boundary: `K·|C_0| − 1` is accepted, the last index of
/// quotient `K − 1`, and names the last member (the top `s` positions, every
/// sign negative, the last places twos); `K·|C_0|` and `p³ − 1` refuse; `0`
/// names the first member.
#[test]
fn the_last_accepted_index_is_k_times_the_shell_less_one() {
    for f in FAMILIES {
        let shell = Shell::new(f);
        let k = shell.k().to_u64().expect("K is below 2^64");
        let bound = shell.size().mul_add(k, 0).expect("K·|C_0| ≤ p³");
        let last = bound.checked_sub(one()).expect("K·|C_0| > 0");
        let top = shell.size().checked_sub(one()).expect("|C_0| > 0");
        assert_eq!(shell.split(last), Some((U192::from(k - 1), top)), "{f:?}");
        assert_eq!(shell.split(bound), None, "{f:?}");
        let (dim, s, twos) = (f.dim as u32, f.s() as u32, f.twos as u32);
        let last_member = Member {
            support: (dim - s..dim).collect(),
            twos: (s - twos..s).collect(),
            signs: (1 << s) - 1,
        };
        let lanes = |n: U192| n.to_lanes().expect("below p³");
        assert_eq!(shell.draw(lanes(last)), Some(last_member), "{f:?}");
        assert_eq!(shell.draw(lanes(bound)), None, "{f:?}");
        let p3 = U192::p_cubed().checked_sub(one()).expect("p³ > 0");
        assert_eq!(lanes(p3), [Fp::from_u64(A64_C5 - 1); 3]);
        assert_eq!(shell.draw(lanes(p3)), None, "{f:?}: p³ − 1");
        let first = Member {
            support: (0..s).collect(),
            twos: (0..twos).collect(),
            signs: 0,
        };
        assert_eq!(shell.draw([Fp::ZERO; 3]), Some(first), "{f:?}");
    }
}

/// `R_dim`'s elements with `s` nonzero coefficients, `twos` of them `±2`
/// and the rest `±1`, by brute force over `{−2, …, 2}^dim`: the shell,
/// without the sampler.
fn shell_by_brute_force(f: Family) -> BTreeSet<Vec<i8>> {
    let mut out = BTreeSet::new();
    for code in 0..5usize.pow(f.dim as u32) {
        let mut x = code;
        let v: Vec<i8> = (0..f.dim)
            .map(|_| {
                let c = (x % 5) as i8 - 2;
                x /= 5;
                c
            })
            .collect();
        let nonzero = v.iter().filter(|&&c| c != 0).count();
        let twos = v.iter().filter(|&&c| c.abs() == 2).count();
        if nonzero == f.s() && twos == f.twos {
            out.insert(v);
        }
    }
    out
}

fn dense(c: &Sparse, dim: usize) -> Vec<i8> {
    let mut v = vec![0i8; dim];
    for (&p, &x) in c.pos.iter().zip(&c.coef) {
        v[p as usize] = x;
    }
    v
}

/// pcs.md §2's bijection, on shells small enough to list: `d = 8, s = 3`,
/// no twos (448 members), and `d = 8, s = 4` with 2 twos (6,720). Each index
/// below `|C_0|` names a member whose index it is, no two the same, and the
/// members are the whole shell.
#[test]
fn every_index_names_one_member_of_a_small_shell() {
    let small = [
        Family {
            dim: 8,
            ones: 3,
            twos: 0,
        },
        Family {
            dim: 8,
            ones: 2,
            twos: 2,
        },
    ];
    for (f, want) in small.into_iter().zip([448u64, 6720]) {
        let shell = Shell::new(f);
        let size = shell.size().to_u64().expect("a small shell");
        assert_eq!(size, want, "{f:?}: 2^s·C(8, s)·C(s, twos)");
        let mut seen = BTreeSet::new();
        for i in 0..size {
            let m = shell.unrank(U192::from(i));
            assert_eq!(shell.index(&m), Some(U192::from(i)), "{f:?}: index {i}");
            assert!(
                seen.insert(dense(&m.sparse(), f.dim)),
                "{f:?}: index {i} repeats"
            );
        }
        assert_eq!(seen, shell_by_brute_force(f), "{f:?}: the whole shell");
    }
}

/// Unranking inverts [`Shell::index`] at random indices of both families.
#[test]
fn unrank_inverts_index_at_random_indices() {
    let mut rng = Rng(7);
    for f in FAMILIES {
        let shell = Shell::new(f);
        for _ in 0..2000 {
            let (rank, signs) = (rng.u128() % f.ranks(), rng.u64() & ((1 << f.s()) - 1));
            let at = index(f, rank, signs);
            let m = shell.unrank(at);
            assert_eq!(m.signs, signs, "{f:?}");
            assert_eq!(shell.index(&m), Some(at), "{f:?}: {m:?}");
        }
    }
}

/// [`Shell::index`] refuses what is not a member: a position out of order
/// or past `dim`, a two past `s`, a sign past `s`, a length off.
#[test]
fn a_non_member_has_no_index() {
    for f in FAMILIES {
        let shell = Shell::new(f);
        let m = shell.unrank(index(f, f.ranks() / 3, 5));
        assert_eq!(shell.index(&m), Some(index(f, f.ranks() / 3, 5)), "{f:?}");
        let broken: [fn(&mut Member, Family); 6] = [
            |m, _| m.support.swap(0, 1),
            |m, f| *m.support.last_mut().expect("s > 0") = f.dim as u32,
            |m, _| {
                m.support.pop();
            },
            // FAMILY_64's last two at s; FAMILY_128 given one.
            |m, f| match m.twos.last_mut() {
                Some(e) => *e = f.s() as u32,
                None => m.twos.push(0),
            },
            |m, f| m.signs |= 1 << f.s(),
            |m, _| m.twos.push(0),
        ];
        for (i, b) in broken.iter().enumerate() {
            let mut bad = m.clone();
            b(&mut bad, f);
            assert_eq!(shell.index(&bad), None, "{f:?}: change {i}");
        }
    }
}

/// Every member has `s` positions, increasing and below `dim`, `twos` of
/// magnitude 2, and its family's `ℓ1` and `ℓ2²`.
#[test]
fn every_member_has_s_positions_and_its_familys_norms() {
    let mut rng = Rng(11);
    for f in FAMILIES {
        let shell = Shell::new(f);
        for _ in 0..2000 {
            let Some(m) = shell.draw(rng.lanes()) else {
                continue;
            };
            let c = m.sparse();
            assert_eq!(c.pos.len(), f.s(), "{f:?}");
            assert!(c.pos.windows(2).all(|w| w[0] < w[1]), "{f:?}");
            assert!(c.pos.iter().all(|&p| (p as usize) < f.dim), "{f:?}");
            let twos = c.coef.iter().filter(|x| x.abs() == 2).count();
            assert_eq!(twos, f.twos, "{f:?}");
            assert!(c.coef.iter().all(|x| x.abs() == 1 || x.abs() == 2));
            assert_eq!(c.l1(), f.l1(), "{f:?}");
            let l2: u64 = c.coef.iter().map(|&x| (x as i64 * x as i64) as u64).sum();
            assert_eq!(l2, f.l2_sq(), "{f:?}");
        }
    }
}

/// rx.md §4.3 and §6.5: a member's rank is the sum of its positions'
/// `RX_BINOMIAL` entries, `C(s, twos)·C(c_k, k) + [j ≥ 1]·C(k − 1, j)`, `j`
/// the count of twos through position `k` where `k` is a two and 0 where it
/// is not, with exactly `twos` twos: the native unranking is the one the
/// `PICK` rows sum.
#[test]
fn a_rank_is_its_positions_rx_binomial_entries() {
    let mut rng = Rng(13);
    for f in FAMILIES {
        let shell = Shell::new(f);
        let places = binomial(f.s(), f.twos).expect("C(s, twos)");
        for _ in 0..500 {
            let Some((_, at)) = shell.split(U192::from_lanes(rng.lanes())) else {
                continue;
            };
            let m = shell.unrank(at);
            let mut j = 0;
            let mut sum = 0u128;
            for (i, &c) in m.support.iter().enumerate() {
                let k = i + 1;
                let two = m.twos.contains(&(i as u32));
                j += two as usize;
                sum += places * binomial(c as usize, k).expect("C(c, k)");
                if two {
                    sum += binomial(k - 1, j).expect("C(k − 1, j)");
                }
            }
            assert_eq!(j, f.twos, "{f:?}: the twos");
            assert_eq!(U192::from(sum), at >> f.s() as u32, "{f:?}: the rank");
        }
    }
}

/// `fold_challenges`' coordinate `i` is the member of lanes 0–2 of block 0
/// of the domain-2 stream keyed `[root.c0, root.c1, nonce, i]`.
#[test]
fn coordinate_i_is_lanes_0_to_2_of_its_streams_block_0() {
    assert_eq!(CHALLENGE_DOMAIN, 2);
    let root = Fp2 {
        c0: Fp::from_u64(3),
        c1: Fp::from_u64(5),
    };
    for f in FAMILIES {
        let shell = Shell::new(f);
        let chal = fold_challenges(root, 7, f, 5).expect("a coordinate refuses below 2^-62");
        assert_eq!(chal.len(), 5);
        for (i, c) in chal.iter().enumerate() {
            let key = [root.c0, root.c1, Fp::from_u64(7), Fp::from_u64(i as u64)];
            let block = Stream::block(key, CHALLENGE_DOMAIN, 0);
            let m = shell
                .draw([block[0], block[1], block[2]])
                .expect("accepted, as fold_challenges was");
            assert_eq!(*c, m.sparse(), "{f:?}: coordinate {i}");
            assert_eq!(Some(c.clone()), shell.coordinate(root, 7, i));
        }
    }
}

/// Coordinate 0 at root `3 + 5x` and nonce 7, through the real stream: the
/// member a native verifier and `RX_CHAL`'s executor must both draw.
/// Placeholders until the first run records them.
#[test]
#[ignore = "record at the first dev-server run"]
fn coordinate_0_at_a_fixed_root_is_pinned() {
    // (support, twos, signs) for FAMILY_128, then FAMILY_64.
    const PINNED: [(&[u32], &[u32], u64); 2] = [(&[], &[], 0), (&[], &[], 0)];
    let root = Fp2 {
        c0: Fp::from_u64(3),
        c1: Fp::from_u64(5),
    };
    for (f, (support, twos, signs)) in FAMILIES.into_iter().zip(PINNED) {
        let key = [root.c0, root.c1, Fp::from_u64(7), Fp::ZERO];
        let block = Stream::block(key, CHALLENGE_DOMAIN, 0);
        let m = Shell::new(f)
            .draw([block[0], block[1], block[2]])
            .expect("a coordinate refuses below 2^-62");
        let want = Member {
            support: support.to_vec(),
            twos: twos.to_vec(),
            signs,
        };
        assert_eq!(m, want, "{f:?}: record {m:?}");
    }
}

// ---------------------------------------------------------------------------
// The three-limb arithmetic
// ---------------------------------------------------------------------------

/// Below `2^128` the limbs agree with `u128`: division, sums, differences,
/// shifts, order, bit length.
#[test]
fn the_limbs_agree_with_u128() {
    let mut rng = Rng(17);
    for _ in 0..20_000 {
        let a = rng.u128() >> (rng.u64() % 128);
        let d = (rng.u128() >> (rng.u64() % 128)).max(1);
        let (ua, ud) = (U192::from(a), U192::from(d));
        let (q, r) = ua.div_rem(ud);
        assert_eq!(
            (q.to_u128(), r.to_u128()),
            (Some(a / d), Some(a % d)),
            "{a} / {d}"
        );
        assert_eq!(ua.cmp(&ud), a.cmp(&d), "{a} vs {d}");
        assert_eq!(ua.bits(), 128 - a.leading_zeros(), "{a}");
        assert_eq!(
            ua.checked_sub(ud).map(|x| x.to_u128()),
            a.checked_sub(d).map(Some)
        );
        if let Some(sum) = a.checked_add(d) {
            assert_eq!(ua.checked_add(ud).and_then(|x| x.to_u128()), Some(sum));
        }
        let n = (rng.u64() % 128) as u32;
        assert_eq!((ua >> n).to_u128(), Some(a >> n), "{a} >> {n}");
        if a.leading_zeros() >= n {
            assert_eq!(ua.checked_shl(n).and_then(|x| x.to_u128()), Some(a << n));
        }
    }
}

/// Above `2^128`: a quotient by a `u64` is [`U192::div_rem_u64`]'s, a
/// quotient by `|C_0|` fits 64 bits, and each rebuilds its dividend; a shift
/// left and back is the identity; a shift past bit 191 is refused.
#[test]
fn the_limbs_divide_and_shift_to_192_bits() {
    let mut rng = Rng(19);
    let sizes = FAMILIES.map(|f| f.size());
    for _ in 0..20_000 {
        let n = rng.u192();
        let d = (rng.u64() >> (rng.u64() % 64)).max(1);
        let (q, r) = n.div_rem(U192::from(d));
        assert_eq!(
            (q, r.to_u64().expect("r < d")),
            n.div_rem_u64(d),
            "{n:?} / {d}"
        );
        assert_eq!(q.mul_add(d, r.0[0]), Some(n), "{n:?} / {d}");
        for size in sizes {
            let (q, r) = n.div_rem(size);
            assert!(r < size);
            let q = q.to_u64().expect("|C_0| > 2^128");
            assert_eq!(size.mul_add(q, 0).and_then(|x| x.checked_add(r)), Some(n));
        }
        let s = (rng.u64() % 192) as u32;
        match n.checked_shl(s) {
            Some(x) => assert_eq!(x >> s, n, "{n:?} << {s}"),
            None => assert!(n.bits() + s > 192, "{n:?} << {s}"),
        }
    }
}

/// Three canonical lanes and their `N` are one another's, and `p³` has no
/// lanes.
#[test]
fn lanes_and_their_index_round_trip() {
    let mut rng = Rng(23);
    for _ in 0..20_000 {
        let lanes = rng.lanes();
        let n = U192::from_lanes(lanes);
        assert!(n < U192::p_cubed());
        assert_eq!(n.to_lanes(), Some(lanes), "{lanes:?}");
    }
    assert_eq!(U192::p_cubed().to_lanes(), None);
    let p = U192::from(A64_C5);
    assert_eq!(U192::from_lanes([Fp::ZERO, Fp::ONE, Fp::ZERO]), p);
    let p2 = p.mul_add(A64_C5, 0).expect("p² < 2^192");
    assert_eq!(U192::from_lanes([Fp::ZERO, Fp::ZERO, Fp::ONE]), p2);
}
