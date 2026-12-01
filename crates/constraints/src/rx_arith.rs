//! `RX_ARITH`, RX's arithmetic (`docs/spec/rx.md` §2.2, §5.3): one row an op
//! over `Fp2 = Fp[x]/(x² − 2)`, on `crate::delegation`'s builder and
//! [`crate::rx`]'s op row.
//!
//! ```text
//! M   live call stamp rpc dp o0 o1 a0 a1 port_at pin pout in2 out2
//! W   mask da db dc k0 k1
//!     const add sub mul muladd inv eq zero range split read in1 out1       the kind bits but in2, out2
//!     b0 b1 c0 c1 p0 p1   rl rh rt ko idx   mult_range16 mult_decoder mult_rx_value
//! S   the program table (7)
//!
//! mask = const + 2·add + 4·sub + 8·mul + 16·muladd + 32·inv + 64·eq + 128·zero + 256·range
//!        + 512·split + 1024·read + 2048·in1 + 4096·in2 + 8192·out1 + 16384·out2
//!
//! ports      pin − in1 − in2      pout − out1 − out2      port_at − stamp + k0       each mask boolean
//! product    p0 − a0·b0 − 2·a1·b1      p1 − a0·b1 − a1·b0                           p = a·b, every row
//! const      const·(o − k)                                k = (k0, k1)
//! add, sub   add·(o − a − b)      sub·(o − a + b)
//! mul        mul·(o − p)          muladd·(o − p − c)
//! inv        inv·(p − 1)                                  b is o: a·o = 1
//! assert     eq·(a − b), eq·(o − a)      zero·a, zero·o
//! range      range·(o − a), range·a1
//! split      split·o1, split·a1
//! read       read·(o − b), read·a1, idx − read·a0
//! bound      (range + split)·(rl + 2^16·rh − a0 + ko)     ko − k0·o0      rt − k1·rh
//!            read·(rl − k0 + 1 + a0),  read·(rh − a0)
//! in, out    in1·o1      out1·(o − a), out1·a1, out2·(o − a)
//! read   control;   port (RX, call, port_at, o0, 0) under pin, (RX, call, port_at + 1, o1, 0) under in2
//! write  control;   port (RX, call, port_at, a0, 0) under pout, (RX, call, port_at + 1, a1, 0) under out2
//! lookup DECODER (rpc, mask, da, db, dc, k0, k1);   RX_VALUE (stamp − da, call, a0, a1),
//!        (stamp − db + K·idx, call, b0, b1), (stamp − dc, call, c0, c1), all three under live;
//!        RANGE16 rl, rh, rt
//! ```
//!
//! Each `Fp2` rule is two gates, `<rule>_c0` and `<rule>_c1`, one a
//! coordinate. The bound is one gadget: `rl` and `rh` halfwords and `rt =
//! k1·rh` one more, so `RANGE` and `SPLIT` bound `rl + 2^16·rh`, `a0` or `a0 −
//! 2^s·o0`, below `2^s` (`rh < 2^(s−16)` by `rt`, the direct bound beside it
//! as the copower rule asks, `docs/spec/lookup.md` §11), and `READ` puts `len
//! − 1 − idx` and `idx` in the two halfwords with `k1 = 0`. 54 committed
//! columns (14 `M`, 33 `W`, 7 `S`), 66 gates, 3 `RANGE16` obligations, a
//! `DECODER` lookup and 3 `RX_VALUE` reads, 3 and 3 leaves.

use alloc::format;
use alloc::vec::Vec;

use constants::delegation::rx::arith as bit;
use constants::{address_space, family};

use crate::delegation::{Builder, Part};
use crate::family::{k, Expr, T16};
use crate::lookup::ChannelSpec;
use crate::rx::{self, Control, K};
use crate::{CircuitArtifact, PolyAddress};

/// The kind bits that are `W` columns, in the order the circuit names them,
/// each with its position in the mask: every kind's but `IN2`'s and
/// `OUT2`'s, which are leaf masks and so `M` columns.
const W_KINDS: [(&str, u32); 13] = [
    ("const", bit::CONST),
    ("add", bit::ADD),
    ("sub", bit::SUB),
    ("mul", bit::MUL),
    ("muladd", bit::MULADD),
    ("inv", bit::INV),
    ("eq", bit::ASSERT_EQ),
    ("zero", bit::ASSERT_ZERO),
    ("range", bit::RANGE),
    ("split", bit::SPLIT),
    ("read", bit::READ),
    ("in1", bit::IN1),
    ("out1", bit::OUT1),
];

const _: () = assert!(W_KINDS.len() + 2 == bit::KINDS as usize);

/// The builder, and `rh`, the halfword `rt` scales.
fn arith() -> (Builder, PolyAddress) {
    let mut b = Builder::new(family::RX_ARITH);
    let live = b.live;
    let c = Control::columns(&mut b);
    let o = ["o0", "o1"].map(|n| b.mcol(n));
    let a = ["a0", "a1"].map(|n| b.mcol(n));
    let port_at = b.mcol("port_at");
    let [pin, pout, in2, out2] = ["pin", "pout", "in2", "out2"].map(|n| rx::mask_column(&mut b, n));

    let mask = b.col("mask");
    let [da, db, dc, k0, k1] = ["da", "db", "dc", "k0", "k1"].map(|n| b.col(n));
    let kinds: Vec<PolyAddress> = W_KINDS.iter().map(|(n, _)| b.bit(n)).collect();
    let [konst, add, sub, mul, muladd, inv, eq, zero, range, split, read, in1, out1] =
        kinds.clone().try_into().expect("thirteen kinds");
    let [b0, b1, c0, c1, p0, p1] = ["b0", "b1", "c0", "c1", "p0", "p1"].map(|n| b.col(n));
    let [rl, rh, rt, ko, idx] = ["rl", "rh", "rt", "ko", "idx"].map(|n| b.col(n));

    let mut bits: Vec<(u32, PolyAddress)> = W_KINDS
        .iter()
        .zip(&kinds)
        .map(|((_, at), x)| (*at, *x))
        .collect();
    bits.extend([(bit::IN2, in2), (bit::OUT2, out2)]);
    rx::packed(&mut b, "mask", mask, &bits);
    rx::store(&mut b, &c, o);

    b.gate("pin_rule", pin - in1 - in2);
    b.gate("pout_rule", pout - out1 - out2);
    b.gate("port_at_rule", port_at - c.stamp + k0);
    b.gate("p0_rule", p0 - a[0] * b0 - a[1] * b1 * 2);
    b.gate("p1_rule", p1 - a[0] * b1 - a[1] * b0);

    // An `Fp2` rule under its kind: one gate a coordinate.
    let rule = |b: &mut Builder, name: &str, kind: PolyAddress, e: [Expr; 2]| {
        for (j, e) in e.into_iter().enumerate() {
            b.gate(&format!("{name}_c{j}"), e * kind);
        }
    };
    let (bv, cv, p) = ([b0, b1], [c0, c1], [p0, p1]);
    let both = [0usize, 1];
    rule(&mut b, "const", konst, [o[0] - k0, o[1] - k1]);
    rule(&mut b, "add", add, both.map(|j| o[j] - a[j] - bv[j]));
    rule(&mut b, "sub", sub, both.map(|j| o[j] - a[j] + bv[j]));
    rule(&mut b, "mul", mul, both.map(|j| o[j] - p[j]));
    rule(&mut b, "muladd", muladd, both.map(|j| o[j] - p[j] - cv[j]));
    rule(&mut b, "inv", inv, [p0 - k(1), p1.into()]);
    rule(&mut b, "eq_ab", eq, both.map(|j| a[j] - bv[j]));
    rule(&mut b, "eq_oa", eq, both.map(|j| o[j] - a[j]));
    rule(&mut b, "zero_a", zero, a.map(Expr::from));
    rule(&mut b, "zero_o", zero, o.map(Expr::from));
    rule(&mut b, "range", range, both.map(|j| o[j] - a[j]));
    b.gate("range_a1", range * a[1]);
    b.gate("split_o1", split * o[1]);
    b.gate("split_a1", split * a[1]);
    rule(&mut b, "read", read, both.map(|j| o[j] - bv[j]));
    b.gate("read_a1", read * a[1]);
    b.gate("idx_rule", idx - read * a[0]);

    b.gate("bound", (range + split) * (rl + rh * T16 - a[0] + ko));
    b.gate("ko_rule", ko - k0 * o[0]);
    b.gate("rt_rule", rt - k1 * rh);
    b.gate("read_rl", (rl - k0 + a[0] + k(1)) * read);
    b.gate("read_rh", (rh - a[0]) * read);

    b.gate("in1_o1", in1 * o[1]);
    rule(&mut b, "out1", out1, both.map(|j| o[j] - a[j]));
    b.gate("out1_a1", out1 * a[1]);
    rule(&mut b, "out2", out2, both.map(|j| o[j] - a[j]));

    c.chain(&mut b, live);
    let space = address_space::RX;
    let port = |at: u64, v: PolyAddress| {
        [
            Part::of(c.call),
            Part::plus(port_at, at),
            Part::of(v),
            Part::default(),
        ]
    };
    b.leaf_under(pin, false, "read_port0", space, port(0, o[0]));
    b.leaf_under(in2, false, "read_port1", space, port(1, o[1]));
    b.leaf_under(pout, true, "write_port0", space, port(0, a[0]));
    b.leaf_under(out2, true, "write_port1", space, port(1, a[1]));

    b.decoder(&[
        ("rpc", c.rpc),
        ("mask", mask),
        ("da", da),
        ("db", db),
        ("dc", dc),
        ("k0", k0),
        ("k1", k1),
    ]);
    rx::value(&mut b, "value_a", c.stamp - da, &c, a);
    rx::value(&mut b, "value_b", c.stamp - db + idx * K, &c, [b0, b1]);
    rx::value(&mut b, "value_c", c.stamp - dc, &c, [c0, c1]);
    b.range16("rl_range", rl.into());
    b.range16("rh_range", rh.into());
    b.range16("rt_range", rt.into());
    (b, rh)
}

/// `RX_ARITH`'s circuit over `2^trace_vars` rows; at least `2^16`, its
/// `RANGE16` table's, which the registry refuses below. Panics unless `rh`,
/// which `rt` scales by `k1`, has its direct bound beside it under `live`.
pub fn artifact(trace_vars: u32) -> CircuitArtifact {
    let (b, rh) = arith();
    let live = b.live;
    let a = b.artifact(trace_vars);
    if let Err(e) = crate::lookup::check_copowers(&a, &[(rh, live)]) {
        panic!("RX_ARITH: {e}");
    }
    a
}

/// `RX_ARITH`'s channels: `RANGE16`, `DECODER` and `RX_VALUE`.
pub fn channels() -> Vec<ChannelSpec> {
    arith().0.channels()
}
