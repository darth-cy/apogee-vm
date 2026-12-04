//! `RX_CHAL`, RX's challenges (`docs/spec/rx.md` §2.4, §5.4): one row an op,
//! `TABLE`, `PICK` or `CHECK`, on `crate::delegation`'s builder and
//! [`crate::rx`]'s op row. A folding challenge is five `PICK`s and a `CHECK`
//! (`FAMILY_128`) or six and a `CHECK` (`FAMILY_64`): the `PICK`s carry its
//! positions, signs and twos into running sums, and the `CHECK` holds the
//! paper's unranking of its stream's index (R8) to the integers, a 192-bit
//! division by the shell.
//!
//! ```text
//! M   live call stamp rpc dp v0 v1
//!     ai.acc0 ai.acc1 ai.s0 ai.s1 ai.s2 ai.sb ai.last ai.j      ao.* the same eight
//!     u_k (k < 16)   l0 l1 l2 l3   ic   table pick check rdacc dyn
//! W   mask d kb w i   first fam64 k128 k64 bin_q (q < 7)
//!     c_q sg_q t_q tj_q P_q0 P_q1 m_q b0_q b1_q b2_q (q < 7)
//!     x_0 … x_28   inv_j top_j (j < 3)   inv_k
//!     mult_range16 mult_decoder mult_rx_value mult_rx_binomial
//! S   the program table (6), the binomial table (4)
//!
//! mask = table + 2·pick + 4·k128 + 8·k64 + 16·first + 32·fam64 + Σ_q 2^{6+q}·bin_q + 2^13·dyn
//! kinds      check − k128 − k64      rdacc − pick + first − check                each boolean
//! store      entry (stamp, call, v0, v1);   reads (stamp − d + K·c_q, call, P_q0, P_q1), q < 7, under live
//! TABLE      read (RX, call, stamp + 8, v0, 0), (RX, call, stamp + 9, v1, 0) under table
//!
//! PICK, slot q, position k = kb + q + 1:
//!   order      bin_q·(x_q − c_q + c_{q−1} + 1)           c_{−1} = ai.last; x_q ∈ [0, 2^16)
//!   unused     (pick − bin_q)·sg_q, (pick − bin_q)·t_q, (pick − bin_q)·b{r}_q, r < 3
//!   twos       tj_q − t_q·(ai.j + Σ_{r≤q} t_r)            sg_q, t_q boolean
//!   weight     m_q − t_q + 2·sg_q + 2·sg_q·t_q − bin_q    m_q = (1 − 2·sg_q)(1 + t_q) used, 0 not
//!   binomial   RX_BINOMIAL (1 + fam64 + 4·(kb + q + 1) + 2^8·c_q + 2^30·tj_q, b0_q, b1_q, b2_q) under bin_q
//! first      first·ai.acc0, first·ai.acc1, first·ai.s{r} (r < 3), first·ai.sb, first·(ai.last + 1), first·ai.j
//! sums       ao.acc − ai.acc − Σ_q m_q·P_q      ao.s{r} − ai.s{r} − Σ_q b{r}_q (r < 3)
//!            ao.sb − ai.sb − w·Σ_q 2^q·sg_q      ao.last − c_6      ao.j − ai.j − Σ_q t_q
//! read       (RX, call, stamp + 1, ai.acc0, ai.acc1), (+2, ai.s0, ai.s1), (+3, ai.s2, ai.sb), (+4, ai.last, ai.j) under rdacc
//! write      (RX, call, stamp + K + 1, ao.acc0, ao.acc1), … the same four under pick
//!
//! CHECK:
//!   seed       check·c_0, check·(c_1 − 1)                 slot 0 reads root, slot 1 (nonce, 0)
//!              check·(u_k − M_E[k][0]·P_00 − M_E[k][1]·P_01 − M_E[k][2]·P_10 − M_E[k][3]·(i + ic) − 2·M_E[k][5])
//!   coordinate ic − ic·dyn;   read (RX, call, stamp + 10, ic, 0) under dyn          the data mode's, 0 else
//!   send       (RX, call, stamp + 16 + m, u_2m, u_2m+1), m < 8, under check
//!   receive    (RX, call, stamp + 256, l0, l1), (RX, call, stamp + 257, l2, l3) under check
//!   halves     check·(l_j − h_{2j} − 2^32·h_{2j+1}), j < 3:   h_{2j} = x_{4j} + 2^16·x_{4j+1},  h_{2j+1} = x_{4j+2} + 2^16·x_{4j+3}
//!   canonical  z_j = 3·0xFFFF·check − x_{4j+1} − x_{4j+2} − x_{4j+3}:  z_j·top_j,  z_j·inv_j + top_j − check,
//!              check·(x_{12+j} − 0xFFFF + 59·top_j + x_{4j}),  j < 3
//!   digits     ν_0 = h_0 − 59·h_2 + 3481·h_4 − ai.sb   ν_1 = h_1 − 59·h_3 + 3481·h_5   ν_2 = h_2 − 118·h_4
//!              ν_3 = h_3 − 118·h_5   ν_4 = h_4   ν_5 = h_5:   Σ_t 2^{32t}·ν_t = l0 + p·l1 + p²·l2 − ai.sb
//!   quotient   k = Σ_{i<4} 2^{16i}·κ_i, κ_i = x_{15+i}:   π_u = Σ_{i+j=2u} κ_i·g_j + 2^16·Σ_{i+j=2u+1} κ_i·g_j,  u < 5
//!              g_j = k128·G128_j + k64·G64_j, j < 7, the halfwords, low first, of G = 2^(s+δ−32)·B
//!   carries    y_t = x_{19+2t} + 2^16·x_{20+2t} − 2^31, t < 5;   y_{−1} = y_5 = 0
//!   digit t    (check + k128)·ν_t − π_{t−1} − check·(ai.s_{t−1} − y_{t−1} + 2^32·y_t),  t < 6
//!              π_{−1} = 0, and ai.s_{t−1} only for 1 ≤ t ≤ 3
//!   below      (k − K128·k128 − K64·k64)·inv_k − check
//!   twos       k128·ai.j,  k64·(ai.j − 10)
//!   out        (RX, call, stamp + 8, ai.acc0, 0), (RX, call, stamp + 9, ai.acc1, 0) under check
//! lookup     DECODER (rpc, mask, d, kb, w, i);   RANGE16 x_0 … x_28
//! ```
//!
//! A column the page writes `ai.x` or `ao.x` is named `ai_x` or `ao_x`, and
//! `P_q0` and `P_q1` lower case, `p_{q}0` and `p_{q}1`; every other indexed
//! column with its index after an underscore, as the page writes it:
//! `bin_{q}`, `b0_{q}`, `x_{n}`, `u_{k}`, `inv_{j}`. The gates are named by
//! the page's labels: `order_{q}`, `unused_sg_{q}`, `twos_{q}`,
//! `weight_{q}`, `first_acc0`, `sum_sb`, `seed_u_{k}`, `halves_{j}`,
//! `canonical_{j}`, `digit_{t}`, `below`, `twos_128`; the lookups
//! `decode_row`, `value_{q}`, `binomial_{q}` and `x_{n}_range`.
//!
//! A `CHECK` takes its coordinate from its `i` (the **constant mode**, `ic`
//! held 0 by `coordinate`) or, under `dyn` (the **data mode**, its `i` 0 by
//! its form), from the lane at its lane slot 2, port `stamp + 10`, which one
//! earlier `OUT1` of its program writes: the seed's lane 3 is `i + ic`.
//!
//! Every leaf's mask has its own `m − m·m` gate, as
//! `constraints::memory::check_memory` asks of a leaf mask
//! (`docs/spec/memory.md` §8): `table`, `pick`, `check`, `rdacc` and `dyn`,
//! each beside the kind rule or form that already implies it. 185 committed
//! columns (49 `M`, 126 `W`, 10 `S`), 148 gates, 29 `RANGE16` obligations, a
//! `DECODER` lookup, 7 `RX_VALUE` reads and 7 `RX_BINOMIAL` lookups, 10 and
//! 15 leaves.

use alloc::format;
use alloc::vec::Vec;

use constants::delegation::rx::{binomial as bn, chal as bit, LANE, SUMS};
use constants::delegation::{self, Per};
use constants::{address_space, family};
use field::Fp;
use transcript::WIDTH;

use crate::delegation::{Builder, Part};
use crate::family::{k, Expr, T16, T32};
use crate::gadgets;
use crate::lookup::ChannelSpec;
use crate::poseidon2::{external_entry, PAIRS};
use crate::rx::{self, Control, K, OUTPUT};
use crate::rx_io::BOUNDARY;
use crate::{CircuitArtifact, Coeff, PolyAddress};

/// `FAMILY_128`'s `K = ⌊p³/|C_0|⌋` (`docs/spec/rx.md` §2.4): an accepted
/// index's quotient by the shell is below it.
pub const K128: u64 = 5_995_609_810_320_491_768;
/// `FAMILY_64`'s `K`.
pub const K64: u64 = 17_353_683_722_789_471_267;
/// `G = 2^(s+δ−32)·B`'s halfwords, low first, `FAMILY_128`'s (`s` 31, `δ`
/// 1): `2^δ·|C_0| = 2^32·G`, so the quotient's product enters at digit 1.
pub const G128: [u64; 7] = [37760, 14096, 3849, 41903, 22637, 10054, 6];
/// `FAMILY_64`'s `G` (`s` 41, `δ` 0).
pub const G64: [u64; 7] = [0, 17368, 2524, 61614, 60991, 4127, 1];
/// Lane 5 of a coordinate's stream block, its domain: the block is the
/// permutation of `[root.c0, root.c1, nonce, i, 0, DOMAIN, 0, …]`
/// (`docs/spec/pcs.md` §2).
pub const DOMAIN: u64 = 2;
/// The lane of the block a coordinate's stream is keyed by its domain at.
const DOMAIN_LANE: usize = 5;
/// What a carry's two chunks hold above it: `y_t + CARRY`, so a carry is in
/// `[−2^31, 2^31)`.
pub const CARRY: u64 = 1 << 31;
/// The row's shared obligations, `x_0 … x_28`: a `PICK`'s gaps, a `CHECK`'s
/// halfwords, bounds, quotient and carries.
pub const CHUNKS: usize = 29;
/// The lanes `N` is drawn from, each four halfwords `x_{4j} … x_{4j+3}`.
pub const LANES: usize = 3;
/// Where lane `j`'s canonical bound is: `x_{BOUND + j}`.
pub const BOUND: usize = 4 * LANES;
/// Where the quotient's four halfwords begin.
pub const QUOTIENT: usize = BOUND + LANES;
/// Where the carries' chunks begin, two a carry, low first.
pub const CARRIES: usize = QUOTIENT + 4;
/// The identity's radix-`2^32` digits, `ν_0 … ν_5`.
pub const DIGITS: usize = 6;
/// The sums, in the order the page writes them and `program::rx::ChalSums`
/// holds them; `ai_<name>` and `ao_<name>`.
pub const SUM_NAMES: [&str; 8] = ["acc0", "acc1", "s0", "s1", "s2", "sb", "last", "j"];
/// A sum's index in [`SUM_NAMES`].
const S: usize = 2;
const SB: usize = 5;
const LAST: usize = 6;
const J: usize = 7;
/// `0xFFFF`, a halfword's top.
const HALF: u64 = 0xffff;
/// `2^64 − p`: `p = 2^64 − 59`, `p² = 2^128 − 118·2^64 + 3481`.
const WRAP: u64 = 59;
/// The slots of a `PICK`.
const SLOTS: usize = bit::SLOTS;

const _: () = {
    assert!(CARRIES + 2 * (DIGITS - 1) == CHUNKS);
    assert!(SLOTS == 7 && bit::DYN == bit::BIN + SLOTS as u32 && bit::BITS == bit::DYN + 1);
    // A data `CHECK`'s coordinate is its lane slot 2, past its value's two.
    assert!(bit::COORDINATE == 2);
    // The key `1 + fam64 + 4k + 2^8·c + 2^30·j`: the tag is FAMILY_128's plus
    // `fam64`.
    assert!(bn::TAG_64 == bn::TAG_128 + 1 && bn::KEY_K == 4);
    assert!(bn::KEY_C == 1 << 8 && bn::KEY_J == 1 << 30);
    assert!(0u64.wrapping_sub(field::A64_C5) == WRAP);
    // The slots a CHECK names: its sums at 1–4, its ports at 8 and 9, its
    // permutation's input at 16 + m and its output's pairs 0 and 1 at 256.
    assert!(SUMS + 4 <= LANE && LANE + 2 <= BOUNDARY && BOUNDARY + PAIRS as u64 <= OUTPUT);
    assert!(WIDTH == 2 * PAIRS && DOMAIN_LANE < WIDTH);
    // The registry's rows an entry: one a challenge op.
    let t = &delegation::TYPES;
    assert!(t[13].0 == family::RX_CHAL && t[13].2 == 0 && t[13].3 == 1);
    assert!(matches!(t[13].4, Per::RxOp));
};

/// A `PICK` slot's columns: `c_q sg_q t_q tj_q P_q0 P_q1 m_q b0_q b1_q b2_q`.
#[derive(Clone, Copy)]
struct Slot {
    c: PolyAddress,
    sg: PolyAddress,
    t: PolyAddress,
    tj: PolyAddress,
    p: [PolyAddress; 2],
    m: PolyAddress,
    b: [PolyAddress; 3],
}

/// `RX_CHAL`'s row: the columns in the page's order, then its rules, its
/// obligations, its leaves and its lookups.
fn chal_row() -> Builder {
    let mut b = Builder::new(family::RX_CHAL);
    let live = b.live;

    // `M`: the control, the value, the sums in and out, the permutation's
    // input, the stream's lanes, the leaf masks.
    let c = Control::columns(&mut b);
    let v = ["v0", "v1"].map(|n| b.mcol(n));
    let ai = SUM_NAMES.map(|n| b.mcol(&format!("ai_{n}")));
    let ao = SUM_NAMES.map(|n| b.mcol(&format!("ao_{n}")));
    let u: Vec<PolyAddress> = (0..WIDTH).map(|n| b.mcol(&format!("u_{n}"))).collect();
    let l = ["l0", "l1", "l2", "l3"].map(|n| b.mcol(n));
    let ic = b.mcol("ic");
    let [table, pick, check, rdacc, data] =
        ["table", "pick", "check", "rdacc", "dyn"].map(|n| rx::mask_column(&mut b, n));

    // `W`: the program table's fields, the mask's other bits, the slots, the
    // chunks, the canonical tests and the quotient's inverse.
    let [mask, d, kb, w, i] = ["mask", "d", "kb", "w", "i"].map(|n| b.col(n));
    let [first, fam64, k128, k64] = ["first", "fam64", "k128", "k64"].map(|n| b.bit(n));
    let bin: Vec<PolyAddress> = (0..SLOTS).map(|q| b.bit(&format!("bin_{q}"))).collect();
    let mut slots = Vec::with_capacity(SLOTS);
    for q in 0..SLOTS {
        let position = b.col(&format!("c_{q}"));
        let sg = b.bit(&format!("sg_{q}"));
        let t = b.bit(&format!("t_{q}"));
        let tj = b.col(&format!("tj_{q}"));
        let p = [0, 1].map(|j| b.col(&format!("p_{q}{j}")));
        let m = b.col(&format!("m_{q}"));
        let pieces = [0, 1, 2].map(|r| b.col(&format!("b{r}_{q}")));
        slots.push(Slot {
            c: position,
            sg,
            t,
            tj,
            p,
            m,
            b: pieces,
        });
    }
    let x: Vec<PolyAddress> = (0..CHUNKS).map(|n| b.col(&format!("x_{n}"))).collect();
    let (mut inv, mut top) = (Vec::new(), Vec::new());
    for j in 0..LANES {
        inv.push(b.col(&format!("inv_{j}")));
        top.push(b.col(&format!("top_{j}")));
    }
    let inv_k = b.col("inv_k");

    // §5.1: the control, the mask packed, the store and its reads.
    c.chain(&mut b, live);
    let mut bits = Vec::from([
        (bit::TABLE, table),
        (bit::PICK, pick),
        (bit::K128, k128),
        (bit::K64, k64),
        (bit::FIRST, first),
        (bit::FAM64, fam64),
        (bit::DYN, data),
    ]);
    bits.extend(
        bin.iter()
            .enumerate()
            .map(|(q, x)| (bit::BIN + q as u32, *x)),
    );
    rx::packed(&mut b, "mask", mask, &bits);
    b.gate("check_rule", check - k128 - k64);
    b.gate("rdacc_rule", rdacc - pick + first - check);
    rx::store(&mut b, &c, v);
    for (q, s) in slots.iter().enumerate() {
        let key = c.stamp - d + s.c * K;
        rx::value(&mut b, &format!("value_{q}"), key, &c, s.p);
    }

    // `TABLE`: its value from the ports an `OUT2` writes.
    let space = address_space::RX;
    let call = || Part::of(c.call);
    for (j, vj) in v.iter().enumerate() {
        let port = [
            call(),
            Part::plus(c.stamp, LANE + j as u64),
            Part::of(*vj),
            Part::default(),
        ];
        b.leaf_under(table, false, &format!("read_port{j}"), space, port);
    }

    // `PICK`: each slot's gap, sign, two, weight and binomial entry.
    for (q, s) in slots.iter().enumerate() {
        let before = if q == 0 { ai[LAST] } else { slots[q - 1].c };
        b.gate(&format!("order_{q}"), bin[q] * (x[q] - s.c + before + k(1)));
        let unused = Expr::from(pick) - bin[q];
        b.gate(&format!("unused_sg_{q}"), unused.clone() * s.sg);
        b.gate(&format!("unused_t_{q}"), unused.clone() * s.t);
        for (r, piece) in s.b.iter().enumerate() {
            b.gate(&format!("unused_b{r}_{q}"), unused.clone() * *piece);
        }
        let through = slots[..=q].iter().fold(Expr::from(ai[J]), |e, r| e + r.t);
        b.gate(&format!("twos_{q}"), Expr::from(s.tj) - through * s.t);
        b.gate(
            &format!("weight_{q}"),
            s.m - s.t + s.sg * 2 + s.sg * s.t * 2 - bin[q],
        );
        let key = k(bn::TAG_128 + bn::KEY_K * (q as u64 + 1))
            + fam64
            + kb * bn::KEY_K
            + s.c * bn::KEY_C
            + s.tj * bn::KEY_J;
        let pieces = s.b.map(Expr::from);
        let [b0, b1, b2] = pieces;
        b.binomial_under(bin[q], &format!("binomial_{q}"), [key, b0, b1, b2]);
    }

    // A first `PICK` starts from nothing, its last position −1.
    let firsts: [(&str, Expr); 8] = [
        ("acc0", ai[0].into()),
        ("acc1", ai[1].into()),
        ("s0", ai[S].into()),
        ("s1", ai[S + 1].into()),
        ("s2", ai[S + 2].into()),
        ("sb", ai[SB].into()),
        ("last", ai[LAST] + k(1)),
        ("j", ai[J].into()),
    ];
    for (n, e) in firsts {
        b.gate(&format!("first_{n}"), first * e);
    }

    // The sums out, on every row: a `PICK` writes them for the next op.
    for j in 0..2 {
        let e = slots.iter().fold(ao[j] - ai[j], |e, s| e - s.m * s.p[j]);
        b.gate(&format!("sum_acc{j}"), e);
    }
    for r in 0..3 {
        let e = slots.iter().fold(ao[S + r] - ai[S + r], |e, s| e - s.b[r]);
        b.gate(&format!("sum_s{r}"), e);
    }
    let e = slots
        .iter()
        .enumerate()
        .fold(ao[SB] - ai[SB], |e, (q, s)| e - w * s.sg * (1u64 << q));
    b.gate("sum_sb", e);
    b.gate("sum_last", ao[LAST] - slots[SLOTS - 1].c);
    let e = slots.iter().fold(ao[J] - ai[J], |e, s| e - s.t);
    b.gate("sum_j", e);
    for n in 0..4 {
        let at = SUMS + n as u64;
        let sums = [
            call(),
            Part::plus(c.stamp, at),
            Part::of(ai[2 * n]),
            Part::of(ai[2 * n + 1]),
        ];
        b.leaf_under(rdacc, false, &format!("read_sums{n}"), space, sums);
    }
    for n in 0..4 {
        let at = K + SUMS + n as u64;
        let sums = [
            call(),
            Part::plus(c.stamp, at),
            Part::of(ao[2 * n]),
            Part::of(ao[2 * n + 1]),
        ];
        b.leaf_under(pick, true, &format!("write_sums{n}"), space, sums);
    }

    // `CHECK`: the stream's permutation, seeded from its root, nonce and
    // coordinate `i + ic`; its lanes received and split.
    b.gate("seed_c0", check * slots[0].c);
    b.gate("seed_c1", check * (slots[1].c - k(1)));
    let seed: [Expr; 4] = [
        slots[0].p[0].into(),
        slots[0].p[1].into(),
        slots[1].p[0].into(),
        Expr::from(i) + ic,
    ];
    for (n, un) in u.iter().enumerate() {
        let e = seed.iter().enumerate().fold(
            Expr::from(*un) - k(DOMAIN) * external_entry(n, DOMAIN_LANE),
            |e, (lane, y)| e - y.clone() * external_entry(n, lane),
        );
        b.gate(&format!("seed_u_{n}"), check * e);
    }
    // The data mode's coordinate: the lane at slot 2, which an `OUT1` wrote;
    // `ic` 0 in the constant mode.
    b.gate("coordinate", Expr::from(ic) - ic * data);
    let coordinate = [
        call(),
        Part::plus(c.stamp, LANE + bit::COORDINATE),
        Part::of(ic),
        Part::default(),
    ];
    b.leaf_under(data, false, "read_coordinate", space, coordinate);
    for m in 0..PAIRS {
        let input = [
            call(),
            Part::plus(c.stamp, BOUNDARY + m as u64),
            Part::of(u[2 * m]),
            Part::of(u[2 * m + 1]),
        ];
        b.leaf_under(check, true, &format!("write_u{m}"), space, input);
    }
    for m in 0..2 {
        let output = [
            call(),
            Part::plus(c.stamp, OUTPUT + m as u64),
            Part::of(l[2 * m]),
            Part::of(l[2 * m + 1]),
        ];
        b.leaf_under(check, false, &format!("read_output{m}"), space, output);
    }
    // `h_{2j}` and `h_{2j+1}`, lane `j`'s words from its halfwords.
    let h: Vec<Expr> = (0..LANES)
        .flat_map(|j| {
            [
                x[4 * j] + x[4 * j + 1] * T16,
                x[4 * j + 2] + x[4 * j + 3] * T16,
            ]
        })
        .collect();
    for j in 0..LANES {
        let split = Expr::from(l[j]) - h[2 * j].clone() - h[2 * j + 1].clone() * T32;
        b.gate(&format!("halves_{j}"), check * split);
    }
    let lit = |v: u64| Coeff::Literal(Fp::from_u64(v));
    let minus = Coeff::Literal(Fp::MINUS_ONE);
    for j in 0..LANES {
        // `z_j`: every halfword of the lane but the lowest all ones.
        let z = [
            (lit(3 * HALF), check),
            (minus, x[4 * j + 1]),
            (minus, x[4 * j + 2]),
            (minus, x[4 * j + 3]),
        ];
        let [inverse, at_nonzero] = gadgets::is_zero(&z, inv[j], top[j], check);
        b.push_gate(&format!("top_{j}_inverse"), inverse);
        b.push_gate(&format!("top_{j}_at_nonzero"), at_nonzero);
        b.gate(
            &format!("canonical_{j}"),
            check * (x[BOUND + j] - k(HALF) + top[j] * WRAP + x[4 * j]),
        );
    }

    // The identity at `2^δ·N`: `N − sb`'s digits through the lanes' words,
    // the quotient's product by `G` at digit 1, the rank's sums at digits 1–3.
    let nu: [Expr; DIGITS] = [
        h[0].clone() - h[2].clone() * WRAP + h[4].clone() * (WRAP * WRAP) - ai[SB],
        h[1].clone() - h[3].clone() * WRAP + h[5].clone() * (WRAP * WRAP),
        h[2].clone() - h[4].clone() * (2 * WRAP),
        h[3].clone() - h[5].clone() * (2 * WRAP),
        h[4].clone(),
        h[5].clone(),
    ];
    let kappa = &x[QUOTIENT..CARRIES];
    let pi: Vec<Expr> = (0..DIGITS - 1)
        .map(|n| {
            let mut e = Expr::default();
            for (a, ka) in kappa.iter().enumerate() {
                for j in (0..G128.len()).filter(|j| (a + j) / 2 == n) {
                    let weight = if (a + j) % 2 == 1 { T16 } else { 1 };
                    e = e + (*ka * k128) * (G128[j] * weight) + (*ka * k64) * (G64[j] * weight);
                }
            }
            e
        })
        .collect();
    let y: Vec<Expr> = (0..DIGITS - 1)
        .map(|t| x[CARRIES + 2 * t] + x[CARRIES + 2 * t + 1] * T16 - k(CARRY))
        .collect();
    for (t, nu) in nu.into_iter().enumerate() {
        let mut e = (Expr::from(check) + k128) * nu;
        let mut owed = Expr::default();
        if t > 0 {
            e = e - pi[t - 1].clone();
            owed = owed - y[t - 1].clone();
        }
        if (1..=3).contains(&t) {
            owed = owed + ai[S + t - 1];
        }
        if t + 1 < DIGITS {
            owed = owed + y[t].clone() * T32;
        }
        b.gate(&format!("digit_{t}"), e - check * owed);
    }
    let quotient = kappa
        .iter()
        .enumerate()
        .fold(Expr::default(), |e, (a, ka)| e + *ka * (1u64 << (16 * a)));
    b.gate(
        "below",
        (quotient - k128 * K128 - k64 * K64) * inv_k - check,
    );
    b.gate("twos_128", k128 * ai[J]);
    b.gate("twos_64", k64 * (ai[J] - k(bn::TWOS_64 as u64)));
    for (j, acc) in [ai[0], ai[1]].into_iter().enumerate() {
        let port = [
            call(),
            Part::plus(c.stamp, LANE + j as u64),
            Part::of(acc),
            Part::default(),
        ];
        b.leaf_under(check, true, &format!("write_port{j}"), space, port);
    }

    b.decoder(&[
        ("rpc", c.rpc),
        ("mask", mask),
        ("d", d),
        ("kb", kb),
        ("w", w),
        ("i", i),
    ]);
    for (n, xn) in x.iter().enumerate() {
        b.range16(&format!("x_{n}_range"), (*xn).into());
    }
    b
}

/// `RX_CHAL`'s circuit over `2^trace_vars` rows; at least `2^16`, its
/// `RANGE16` table's and its binomial table's, and at most
/// `constants::family::RX_CHAL_MAX_HEIGHT`, which the registry refuses
/// outside.
pub fn artifact(trace_vars: u32) -> CircuitArtifact {
    chal_row().artifact(trace_vars)
}

/// `RX_CHAL`'s channels: `RANGE16`, `DECODER`, `RX_VALUE` and `RX_BINOMIAL`.
pub fn channels() -> Vec<ChannelSpec> {
    chal_row().channels()
}
