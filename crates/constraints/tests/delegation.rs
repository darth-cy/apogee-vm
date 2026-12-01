//! `delegation::Builder`'s table channels (`docs/spec/precompiles.md` §1) as
//! data: the table-channel toy's channels, tables, multiplicities, gatings and
//! outputs; every v2.0.0 delegation family still `RANGE16` alone or nothing;
//! and the builder's refusals, the selector rule's among them — a table
//! lookup sits under `live` or under a boolean column the gates hold to 0
//! wherever `live` is, read off the gates.
//!
//! Every test builds artifacts and never columns. `crates/checker/tests/
//! table_channels.rs` fills the toy and sums its channels.

#[path = "common/table_toy.rs"]
mod table_toy;

use constants::challenge_slot::{LOOKUP_DECODER_NEUTRAL, LOOKUP_G};
use constants::family;
use constants::lookup_channel::{self, DECODER, RANGE16, RX_BINOMIAL, RX_VALUE};
use constraints::delegation::{Builder, BINOMIAL_TABLE};
use constraints::family::Expr;
use constraints::lookup::{check_discharge, row_denominator};
use constraints::memory::check_memory;
use constraints::{family_circuit, CircuitArtifact, Coeff, GateDef, PolyAddress, VirtualKind};
use table_toy::{table_toy, table_toy_builder, table_toy_channels, TOY_FAMILY, TOY_VARS};

/// The v2.0.0 families built on the delegation builder.
const DELEGATIONS: [u32; 11] = [
    family::POSEIDON2,
    family::POSEIDON2_ROUNDS,
    family::MUL_DIV_U256,
    family::FALCON,
    family::FALCON_SPLIT,
    family::FALCON_PRODUCT,
    family::FALCON_SAMPLE,
    family::FALCON_DECODE,
    family::MPT,
    family::MPT_NODES,
    family::MPT_ROUNDS,
];

fn at(a: &CircuitArtifact, name: &str) -> PolyAddress {
    a.column(name)
        .unwrap_or_else(|| panic!("the toy has no column `{name}`"))
}

/// The toy is a circuit with one channel for each lookup kind, ascending by
/// id: `RANGE16`'s table `V[range16]`, `DECODER`'s the program table
/// `S[0..3)`, `RX_VALUE`'s the four `M` columns of its entry, `RX_BINOMIAL`'s
/// the binomial table after the program table; the multiplicities the last
/// four `W` columns in that order; the root pairs after the memory roots in
/// that order; and each channel gated as `docs/spec/lookup.md` §4 says.
#[test]
fn the_toy_has_one_channel_a_lookup_kind_ascending_by_id() {
    let a = table_toy(TOY_VARS);
    let specs = table_toy_channels();
    assert_eq!(a.validate(), Ok(()));
    assert_eq!(check_memory(&a), Ok(()));
    assert_eq!(check_discharge(&a, &specs), Ok(()));
    assert!(a.padding.zero_row_valid);

    let channels: Vec<u32> = specs.iter().map(|s| s.channel).collect();
    assert_eq!(channels, [RANGE16, DECODER, RX_VALUE, RX_BINOMIAL]);
    let first = a.witness.len() - specs.len();
    for (i, spec) in specs.iter().enumerate() {
        let name = format!("mult_{}", lookup_channel::NAMES[spec.channel as usize]);
        assert_eq!(spec.multiplicity, PolyAddress::Witness((first + i) as u32));
        assert_eq!(a.witness[first + i], name);
    }
    assert_eq!(
        specs[0].table,
        vec![PolyAddress::Virtual(VirtualKind::Range16)]
    );
    let setup = |range: std::ops::Range<u32>| range.map(PolyAddress::Setup).collect::<Vec<_>>();
    assert_eq!(specs[1].table, setup(0..3));
    let entry: Vec<PolyAddress> = ["stamp", "call", "v0", "v1"]
        .iter()
        .map(|n| at(&a, n))
        .collect();
    assert_eq!(specs[2].table, entry);
    assert!(entry.iter().all(|x| matches!(x, PolyAddress::Memory(_))));
    assert_eq!(specs[3].table, setup(3..7));
    let mut names = vec!["table_rpc", "table_mask", "table_d"];
    names.extend(BINOMIAL_TABLE);
    assert_eq!(a.setup, names);

    let output = |address: &PolyAddress| {
        let slot = a.scratch.iter().find(|s| s.address == *address);
        slot.expect("an output is a scratch slot").name.clone()
    };
    let mut expected = vec!["read_root".to_string(), "write_root".to_string()];
    for spec in &specs {
        let channel = lookup_channel::NAMES[spec.channel as usize];
        expected.push(format!("{channel}_num_root"));
        expected.push(format!("{channel}_den_root"));
    }
    assert_eq!(a.outputs.iter().map(output).collect::<Vec<_>>(), expected);

    // `MinusOne` on the decoder: the neutral slot and an offset of 1 at every
    // position; `NoOffset` on RX's two: `g` and no offset at all.
    let live = at(&a, "live");
    for l in &a.lookups {
        let GateDef::Quadratic {
            constant, linear, ..
        } = row_denominator(l)
        else {
            panic!("a lookup's denominator is one Quadratic");
        };
        let (slot, offsets, selector) = match l.channel {
            DECODER => (LOOKUP_DECODER_NEUTRAL, 3, live),
            RX_BINOMIAL => (LOOKUP_G, 0, at(&a, "bin")),
            _ => (LOOKUP_G, 0, live),
        };
        assert_eq!(constant, Coeff::Challenge(slot), "{}", l.name);
        assert_eq!(linear.len(), offsets, "{}", l.name);
        assert_eq!(l.selector, selector, "{}", l.name);
    }
}

/// The registry takes a family's specs from its builder before the artifact
/// exists; they are the ones the artifact was assembled against.
#[test]
fn the_toys_specs_are_the_same_before_and_after_assembly() {
    let before = table_toy_channels();
    let a = table_toy(TOY_VARS);
    assert_eq!(check_discharge(&a, &before), Ok(()));
    assert_eq!(table_toy_builder().channels(), before);
}

/// The table channels move nothing that exists: every v2.0.0 delegation
/// family carries `RANGE16` alone, over `V[range16]` with its multiplicity the
/// last `W` column, or no channel, and no setup column. The circuit pin
/// (`verifier-core/tests/circuit_pins.rs`) holds their bytes.
#[test]
fn every_v2_delegation_family_keeps_range16_alone() {
    for fam in DELEGATIONS {
        let c = family_circuit(fam, 16).expect("the family's circuit at 2^16");
        let a = &c.artifact;
        assert!(a.setup.is_empty(), "family {fam}");
        match c.channels.as_slice() {
            [] => assert!(a.lookups.is_empty(), "family {fam}"),
            [spec] => {
                assert_eq!(spec.channel, RANGE16, "family {fam}");
                assert_eq!(spec.table, vec![PolyAddress::Virtual(VirtualKind::Range16)]);
                let last = a.witness.len() as u32 - 1;
                assert_eq!(spec.multiplicity, PolyAddress::Witness(last));
                assert_eq!(a.witness[last as usize], "mult_range16");
            }
            more => panic!("family {fam}: {} channels", more.len()),
        }
    }
}

// ---------------------------------------------------------------------------
// The selector rule
// ---------------------------------------------------------------------------

/// A builder with one binomial lookup under `bin`, over four fresh columns.
fn binomial_under(b: &mut Builder, bin: PolyAddress) {
    let tuple: [Expr; 4] = ["key", "b0", "b1", "b2"].map(|n| b.col(n).into());
    b.binomial_under(bin, "binomial", tuple);
}

/// A packed mask's bit is 0 wherever `live` is once the mask is: `mask −
/// mask·live` and `mask − bin − 2·flag` over boolean bits, `RX_CHAL`'s
/// `bin_q` (`docs/spec/rx.md` §5.1). The control the refusals below break.
#[test]
fn a_packed_mask_bit_is_zero_where_live_is() {
    let mut b = Builder::new(TOY_FAMILY);
    let live = b.live;
    let mask = b.col("mask");
    let bin = b.bit("bin");
    let flag = b.bit("flag");
    b.gate("mask_live", mask - mask * live);
    b.gate("mask_bits", mask - bin - flag * 2u64);
    binomial_under(&mut b, bin);
    assert_eq!(b.artifact(TOY_VARS).validate(), Ok(()));
}

/// A boolean column no gate ties to `live` may be 1 on a padding row.
#[test]
#[should_panic(
    expected = "lookup `binomial` is under W[0], which no gate holds to 0 where `live` is"
)]
fn a_table_lookup_under_a_free_bit_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let bin = b.bit("bin");
    binomial_under(&mut b, bin);
    b.artifact(TOY_VARS);
}

/// Bits of mixed sign prove nothing: `mask − bin + flag` holds with
/// `bin = flag = 1` where `live` and `mask` are 0.
#[test]
#[should_panic(expected = "which no gate holds to 0 where `live` is")]
fn a_mask_whose_bits_can_cancel_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let live = b.live;
    let mask = b.col("mask");
    let bin = b.bit("bin");
    let flag = b.bit("flag");
    b.gate("mask_live", mask - mask * live);
    b.gate("mask_bits", mask - bin + flag);
    binomial_under(&mut b, bin);
    b.artifact(TOY_VARS);
}

/// `RX_IO`'s rows: the frame row is live and no op, so its `DECODER` lookup
/// is under `op`, `op − live + frame` with `frame − frame·live`
/// (`docs/spec/rx.md` §5.2). With `frame` free, `op = −frame` where `live`
/// is 0, which is 1 at `frame = −1`. (A boolean `frame` alone would do:
/// `op + frame = 0` over two bits holds only at zeros, which the rule reads.)
fn io_rows(frame_held: bool) -> CircuitArtifact {
    let mut b = Builder::new(family::RX_IO);
    let live = b.live;
    let frame = b.mcol("frame");
    let op = b.mcol("op");
    let rpc = b.mcol("rpc");
    let mask = b.col("mask");
    if frame_held {
        b.gate("kinds_frame", frame - frame * live);
    }
    b.gate("kinds_op", op - live + frame);
    b.gate("op_boolean", op - op * op);
    b.decoder_under(op, &[("rpc", rpc), ("mask", mask)]);
    b.artifact(TOY_VARS)
}

#[test]
fn rx_ios_op_is_zero_where_live_is() {
    let a = io_rows(true);
    assert_eq!(a.validate(), Ok(()));
    assert_eq!(a.setup, ["table_rpc", "table_mask"]);
}

#[test]
#[should_panic(expected = "lookup `decode_row` is under M[2], which no gate holds to 0")]
fn rx_ios_op_with_a_free_frame_is_refused() {
    io_rows(false);
}

// ---------------------------------------------------------------------------
// The tables
// ---------------------------------------------------------------------------

/// An `RX_VALUE` lookup answers from the family's own table, which must be
/// declared.
#[test]
#[should_panic(expected = "an RX_VALUE table and its lookups come together")]
fn an_rx_value_lookup_without_its_table_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let call = b.mcol("call");
    b.value("read", [call.into(), call.into(), call.into(), call.into()]);
    b.channels();
}

/// A table no lookup reads is a channel with nothing to discharge.
#[test]
#[should_panic(expected = "an RX_VALUE table and its lookups come together")]
fn an_rx_value_table_without_a_lookup_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let entry = ["stamp", "call", "v0", "v1"].map(|n| b.mcol(n));
    b.value_table(entry);
    b.channels();
}

/// The witness table is the family's own `M` columns, committed in the global
/// phase before the shard's `g` and `β`.
#[test]
#[should_panic(expected = "RX_VALUE's table is the family's own M columns")]
fn an_rx_value_table_over_witness_columns_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let entry = ["stamp", "call", "v0", "v1"].map(|n| b.col(n));
    b.value_table(entry);
}

#[test]
#[should_panic(expected = "a second DECODER lookup")]
fn a_second_program_table_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let rpc = b.mcol("rpc");
    b.decoder(&[("rpc", rpc)]);
    b.decoder(&[("rpc", rpc)]);
}

#[test]
#[should_panic(expected = "a second column named `table_rpc`")]
fn a_program_table_column_named_twice_is_refused() {
    let mut b = Builder::new(TOY_FAMILY);
    let rpc = b.mcol("rpc");
    b.decoder(&[("rpc", rpc), ("rpc", rpc)]);
}
