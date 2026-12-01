//! The table-channel toy: one delegation family on
//! `constraints::delegation::Builder` with a lookup on every channel a
//! delegation circuit can carry, `RANGE16`, `DECODER`, `RX_VALUE` and
//! `RX_BINOMIAL` (`docs/spec/precompiles.md` §1). Test-only:
//! `crates/constraints/tests/delegation.rs` and
//! `crates/checker/tests/table_channels.rs` include this file by `#[path]`,
//! so the toy has this one definition.
//!
//! ```text
//! M   live call stamp rpc v0 v1
//! W   mask bin flag d a0 a1 key b0 b1 b2 x
//!     mult_range16 mult_decoder mult_rx_value mult_rx_binomial
//! S   table_rpc table_mask table_d     the program table, DECODER's
//!     binomial_key binomial_b0 binomial_b1 binomial_b2
//!
//! mask_live    mask − mask·live                   the mask is 0 where live is
//! mask_bits    mask − bin − 2·flag                bin and flag boolean, so each is too
//! dead         call − call·live                   a padding row's call is 0
//! x_range      RANGE16 x                                       under live
//! decode_row   DECODER (rpc, mask, d)                          under live
//! read_value   RX_VALUE (stamp − d, call, a0, a1), the table
//!              (stamp, call, v0, v1)                           under live
//! binomial     RX_BINOMIAL (key, b0, b1, b2)                   under bin
//! ```
//!
//! `bin` is the one selector not `live`: a mask bit, which `mask_live` and
//! `mask_bits` hold to 0 wherever `live` is, as `RX_CHAL`'s `bin_q` are
//! (`docs/spec/rx.md` §5.1, §5.4).
#![allow(dead_code)]

use constants::family;
use constraints::delegation::Builder;
use constraints::lookup::ChannelSpec;
use constraints::CircuitArtifact;

/// The toy's number, which labels its panics and nothing else: `RX_CHAL`'s,
/// the one family that carries all four channels.
pub const TOY_FAMILY: u32 = family::RX_CHAL;

/// The toy's height: `RANGE16`'s table needs `2^16` rows.
pub const TOY_VARS: u32 = 16;

/// The toy's builder, every column, gate and lookup named, before assembly.
pub fn table_toy_builder() -> Builder {
    let mut b = Builder::new(TOY_FAMILY);
    let live = b.live;
    let call = b.mcol("call");
    let stamp = b.mcol("stamp");
    let rpc = b.mcol("rpc");
    let v0 = b.mcol("v0");
    let v1 = b.mcol("v1");
    let mask = b.col("mask");
    let bin = b.bit("bin");
    let flag = b.bit("flag");
    let d = b.col("d");
    let a0 = b.col("a0");
    let a1 = b.col("a1");
    let key = b.col("key");
    let b0 = b.col("b0");
    let b1 = b.col("b1");
    let b2 = b.col("b2");
    let x = b.col("x");
    b.gate("mask_live", mask - mask * live);
    b.gate("mask_bits", mask - bin - flag * 2u64);
    b.gate("dead", call - call * live);
    b.range16("x_range", x.into());
    b.decoder(&[("rpc", rpc), ("mask", mask), ("d", d)]);
    b.value_table([stamp, call, v0, v1]);
    b.value("read_value", [stamp - d, call.into(), a0.into(), a1.into()]);
    b.binomial_under(
        bin,
        "binomial",
        [key.into(), b0.into(), b1.into(), b2.into()],
    );
    b
}

/// The toy's circuit over `2^trace_vars` rows.
pub fn table_toy(trace_vars: u32) -> CircuitArtifact {
    table_toy_builder().artifact(trace_vars)
}

/// The toy's channel specs, as a registry arm takes them: from the builder,
/// before the artifact exists.
pub fn table_toy_channels() -> Vec<ChannelSpec> {
    table_toy_builder().channels()
}
