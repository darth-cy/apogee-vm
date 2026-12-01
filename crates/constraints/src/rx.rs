//! RX, the recursion coprocessor (`docs/spec/rx.md`), on
//! `crate::delegation`'s builder: what every op row shares (§5.1) and
//! `RX_ROUNDS` (§5.5). `RX_ARITH` is [`crate::rx_arith`] (§5.3).
//!
//! An op row is op `i` of the call at `call`, its stamp `K·i`. Its control,
//! `(rpc, dp)`, is a tuple of a space of its own, `RX_CONTROL`, read at the
//! op's stamp and written at the next op's; every other tuple a row names is
//! in `RX`, at one of its op's slots `[K·i, K·(i + 1))` (§4.2):
//!
//! ```text
//! M[1..5)   call stamp rpc dp                              after M[0] live
//! control   read  (RX_CONTROL, call, stamp, rpc, dp)       write (RX_CONTROL, call, stamp + K, rpc + 1, dp)
//! program   DECODER (rpc, fields…)                         the fields the row's own columns
//! mask      mask − mask·live;  mask = Σ_b 2^b·bit_b, each bit boolean
//! dead      call − call·live                               RX_ARITH's and RX_CHAL's store
//! entry     RX_VALUE table (stamp, call, v.c0, v.c1)
//! ```
//!
//! The control and the lookup are under `live`, or `RX_IO`'s `op`. Off a live
//! row a mask is 0 and so is every bit; on one the bits are the table's, a
//! form `program::rx_check` admits.
//!
//! `RX_ROUNDS` is `crate::poseidon2::rounds` keyed for RX: sixteen rows a
//! permutation, row `k` of op `i` at `K·i + 16(k + 1)`, the op bounded below
//! `2^20`, row 14 writing pairs 0 and 1 under `live` and pairs 2–7 under
//! `keep = live − narrow`.

use alloc::format;
use alloc::vec::Vec;

use constants::delegation::{self, Per};
use constants::{address_space, family};
use field::Fp;

use crate::delegation::{Builder, Part};
use crate::family::Expr;
use crate::lookup::ChannelSpec;
use crate::poseidon2::{rounds, Keyed, ROWS};
use crate::{CircuitArtifact, PolyAddress};

/// The timestamps an op owns in `RX` and `RX_CONTROL`: op `i`'s stamp is
/// `K·i`, and its slots are below `K` above it (`docs/spec/rx.md` §4.2).
pub const K: u64 = delegation::rx::K as u64;
/// Timestamps a permutation's boundary takes: boundary `b` of op `i` is
/// `K·i + STRIDE·b`, its lane pair `m` at `+ m`.
pub const STRIDE: u64 = 16;
/// The first slot of an op's output state, boundary 16: `K·i + 256 + m`.
pub const OUTPUT: u64 = delegation::rx::OUTPUT;
/// Bits of an op's index: a call runs fewer than `2^20` ops.
pub const OP_BITS: u32 = delegation::rx::MAX_OPS.trailing_zeros();

const _: () = {
    assert!(K.is_power_of_two() && delegation::rx::MAX_OPS == 1 << OP_BITS);
    // Every slot an op names is below K: its output state at 256, boundary
    // 16, and the squeezed lanes at 272 + j (§4.2).
    assert!(OUTPUT == 16 * STRIDE && OUTPUT + STRIDE + 8 <= K);
    // The registry's rows an entry: one an arithmetic op, sixteen a
    // permutation, `POSEIDON2_ROUNDS`' rows.
    let t = &delegation::TYPES;
    assert!(t[12].0 == family::RX_ARITH && t[12].2 == 0 && t[12].3 == 1);
    assert!(matches!(t[12].4, Per::RxOp));
    assert!(t[14].0 == family::RX_ROUNDS && t[14].2 == 0 && t[14].3 as usize == ROWS);
    assert!(matches!(t[14].4, Per::RxPermutation));
};

/// `1/K`: what takes an op's stamp `K·i` to its index, bounded.
pub fn per_op() -> Fp {
    Fp::from_u64(K).inverse().expect("K is a unit")
}

/// An op row's control columns, `M[1 .. 5)` right after `live`: the
/// requesting cycle, the op's stamp, and the control the row reads, the op's
/// rpc and the call's data pointer.
#[derive(Clone, Copy, Debug)]
pub struct Control {
    pub call: PolyAddress,
    pub stamp: PolyAddress,
    pub rpc: PolyAddress,
    pub dp: PolyAddress,
}

impl Control {
    /// The four `M` columns, `call stamp rpc dp`, in that order.
    pub fn columns(b: &mut Builder) -> Control {
        let [call, stamp, rpc, dp] = ["call", "stamp", "rpc", "dp"].map(|n| b.mcol(n));
        Control {
            call,
            stamp,
            rpc,
            dp,
        }
    }

    /// The control under `mask`, `live` or `RX_IO`'s `op`: `read_control`,
    /// the one entering the op at its stamp, and `write_control`, the next
    /// op's at `stamp + K`, its rpc one on and its data pointer the same.
    pub fn chain(&self, b: &mut Builder, mask: PolyAddress) {
        let space = address_space::RX_CONTROL;
        let entering = [
            Part::of(self.call),
            Part::of(self.stamp),
            Part::of(self.rpc),
            Part::of(self.dp),
        ];
        b.leaf_under(mask, false, "read_control", space, entering);
        let next = [
            Part::of(self.call),
            Part::plus(self.stamp, K),
            Part::plus(self.rpc, 1),
            Part::of(self.dp),
        ];
        b.leaf_under(mask, true, "write_control", space, next);
    }
}

/// A new `M` column held boolean by `<name>_boolean`: a leaf's mask
/// (`docs/spec/memory.md` §8), or a bit a leaf's mask sums.
pub fn mask_column(b: &mut Builder, name: &str) -> PolyAddress {
    let x = b.mcol(name);
    b.gate(&format!("{name}_boolean"), x - x * x);
    x
}

/// A program table's packed mask: `<name>_live`, `mask − mask·live`, and
/// `<name>_bits`, `mask − Σ_b 2^b·bit_b` over `bits`, each `(b, bit)` a
/// boolean column at its position `b` (`docs/spec/rx.md` §5.1). Off a live
/// row the mask is 0, and so, the bits being boolean at distinct powers below
/// `p`, is every bit.
pub fn packed(b: &mut Builder, name: &str, mask: PolyAddress, bits: &[(u32, PolyAddress)]) {
    let live = b.live;
    b.gate(&format!("{name}_live"), mask - mask * live);
    let mut packing = Expr::from(mask);
    for (at, bit) in bits {
        packing = packing - *bit * (1u64 << at);
    }
    b.gate(&format!("{name}_bits"), packing);
}

/// The store a row of `RX_ARITH` or `RX_CHAL` defines its value in
/// (`docs/spec/rx.md` §4.3, §6.2): `dead`, `call − call·live`, so a padding
/// row's key is no live one, and the `RX_VALUE` table `(stamp, call, v.c0,
/// v.c1)`, one entry a row.
pub fn store(b: &mut Builder, c: &Control, v: [PolyAddress; 2]) {
    let live = b.live;
    b.gate("dead", c.call - c.call * live);
    b.value_table([c.stamp, c.call, v[0], v[1]]);
}

/// A read of the store under `live`: `(key, call, v.c0, v.c1)` is an entry
/// of its family's `RX_VALUE` table, the value defined at stamp `key`.
pub fn value(b: &mut Builder, name: &str, key: Expr, c: &Control, v: [PolyAddress; 2]) {
    b.value(name, [key, c.call.into(), v[0].into(), v[1].into()]);
}

/// `RX_ROUNDS`' circuit over `2^trace_vars` rows (`docs/spec/rx.md` §5.5):
/// `crate::poseidon2::rounds` keyed for RX. At least `2^16`, its `RANGE16`
/// table's, which the registry refuses below.
pub fn rounds_artifact(trace_vars: u32) -> CircuitArtifact {
    rounds(Keyed::Rx).artifact(trace_vars)
}

/// `RX_ROUNDS`' one channel, `RANGE16`: its op's bound.
pub fn rounds_channels() -> Vec<ChannelSpec> {
    rounds(Keyed::Rx).channels()
}
