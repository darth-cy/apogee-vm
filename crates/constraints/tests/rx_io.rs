//! `RX_IO` held to `docs/spec/rx.md` §5.2 column by column, with §5.1's op
//! row: its columns in the page's order, its gates, its obligations, its
//! leaves and their masks, its channels, and the heights it is built at.
//!
//! The counts are the page's: 293 committed columns (151 `M`, 135 `W`, 7
//! `S`), 109 `RANGE16` obligations, 35 and 50 leaves. The gates, which the
//! page lists and does not count, are its listing counted by hand, each mask
//! boolean (`docs/spec/memory.md` §8), `frame`'s too: 233. A count that
//! disagrees is a difference between the page and the build, to be reported,
//! not matched.

use std::collections::BTreeSet;

use constants::{challenge_slot, family, lookup_channel};
use constraints::{family_circuit, CircuitArtifact, Coeff, GateDef, PolyAddress, VirtualKind};

const HEIGHTS: [u32; 4] = [16, 18, 20, 22];
/// The words an entry has, and the lanes, two words each.
const WORDS: usize = 16;
const LANES: usize = 8;
/// A lane slot's bits that are `W` columns, in the page's order.
const SLOT_W: [&str; 7] = ["st", "xr", "xc", "ka", "kb", "ar", "ac"];
/// A lane slot's bits that are leaf masks, `M` columns.
const SLOT_M: [&str; 4] = ["acc", "pin", "pout", "sq"];

fn circuit(vars: u32) -> CircuitArtifact {
    family_circuit(family::RX_IO, vars)
        .unwrap_or_else(|| panic!("RX_IO has a circuit at 2^{vars}"))
        .artifact
}

fn strings(names: &[&str]) -> Vec<String> {
    names.iter().map(|n| n.to_string()).collect()
}

/// `name_0 … name_{n−1}` for each of `names`, index by index.
fn indexed(names: &[&str], n: usize) -> Vec<String> {
    (0..n)
        .flat_map(|i| names.iter().map(move |name| format!("{name}_{i}")))
        .collect()
}

/// §5.2's `M` columns.
fn io_m() -> Vec<String> {
    let mut out = strings(&[
        "live", "call", "stamp", "rpc", "dp", "frame", "op", "number", "addr", "last", "end",
        "state_at",
    ]);
    out.extend(indexed(&["rts", "rv", "wv"], WORDS));
    out.extend(indexed(&["v"], LANES));
    out.extend(indexed(&["x", "y", "u"], 2 * LANES));
    out.extend(indexed(&SLOT_M, LANES));
    out.extend(strings(&["rd", "keep", "perm"]));
    out
}

/// §5.2's `W` columns, the multiplicities last.
fn io_w() -> Vec<String> {
    let mut out = strings(&["mask_a", "mask_b", "base", "prev", "ka", "kb"]);
    out.extend(indexed(&SLOT_W, LANES));
    out.extend(strings(&["fresh", "abs", "dpa"]));
    out.extend(indexed(&["g0", "g1", "h"], WORDS));
    out.extend(indexed(&["inv", "top"], LANES));
    out.extend(strings(&[
        "cnt",
        "cnt_c0",
        "room",
        "room_h16",
        "mult_range16",
        "mult_decoder",
    ]));
    out
}

/// The program table, `DECODER`'s: `RX_IO`'s first seven setup columns.
const IO_S: [&str; 7] = [
    "table_rpc",
    "table_mask_a",
    "table_mask_b",
    "table_base",
    "table_prev",
    "table_ka",
    "table_kb",
];

/// §5.2's gates: every mask boolean, the masks packed, then the page's
/// listing, a gate a rule and a lane's top test two.
fn io_gates() -> BTreeSet<String> {
    let mut out = strings(&[
        "live_boolean",
        "frame_boolean",
        "op_boolean",
        "rd_boolean",
        "keep_boolean",
        "perm_boolean",
        "fresh_boolean",
        "abs_boolean",
        "mask_a_live",
        "mask_a_bits",
        "mask_b_live",
        "mask_b_bits",
        "frame_rule",
        "op_rule",
        "frame_mask_a",
        "frame_mask_b",
        "number_rule",
        "count_rule",
        "zero_rule",
        "last_rule",
        "end_rule",
        "room_rule",
        "addr_rule",
        "dpa_rule",
        "state_rule",
    ]);
    for bit in SLOT_M.iter().chain(&SLOT_W) {
        out.extend((0..LANES).map(|j| format!("{bit}_{j}_boolean")));
    }
    out.extend((0..WORDS).map(|w| format!("write_back_{w}")));
    for j in 0..LANES {
        out.push(format!("lane_{j}"));
        out.push(format!("top_{j}_inverse"));
        out.push(format!("top_{j}_at_nonzero"));
        for rule in ["xr", "xc", "ka", "kb"] {
            out.push(format!("{rule}_{j}_rule"));
        }
    }
    for k in 0..2 * LANES {
        out.push(format!("y_{k}_rule"));
        out.push(format!("fresh_{k}"));
        out.push(format!("u_{k}_rule"));
    }
    out.into_iter().collect()
}

/// §5.2's `RANGE16` obligations: the count's three, the room's two, each
/// word's halfwords and its gap's four, and each lane's canonical bound.
fn io_obligations() -> Vec<String> {
    let mut out = strings(&[
        "cnt_c0_range",
        "cnt_top_scaled",
        "cnt_lo_range",
        "room_hi_range",
        "room_lo_range",
    ]);
    for w in 0..WORDS {
        out.extend([
            format!("wv_{w}_hi_range"),
            format!("wv_{w}_lo_range"),
            format!("gap_{w}_c0_range"),
            format!("gap_{w}_c1_range"),
            format!("gap_{w}_c1_scaled"),
            format!("gap_{w}_lo_range"),
        ]);
    }
    out.extend((0..LANES).map(|j| format!("canonical_{j}")));
    out
}

/// Gate list 0's enforcing gates, by name; panics unless every enforcing gate
/// is in it.
fn gate_names(a: &CircuitArtifact) -> BTreeSet<String> {
    let all: usize = a.layers.iter().map(|l| l.enforcing.len()).sum();
    assert_eq!(all, a.layers[0].enforcing.len(), "every gate in list 0");
    a.layers[0]
        .enforcing
        .iter()
        .map(|e| a.relations[e.relation as usize].name.clone())
        .collect()
}

fn column_name(a: &CircuitArtifact, x: PolyAddress) -> String {
    match x {
        PolyAddress::Memory(i) => a.memory[i as usize].clone(),
        PolyAddress::Witness(i) => a.witness[i as usize].clone(),
        PolyAddress::Setup(i) => a.setup[i as usize].clone(),
        other => panic!("a committed column, not {other}"),
    }
}

/// Gate list 0's memory leaves of one side, `read` or `write`, each with its
/// mask's column: a leaf is `1 + mask·(γ − 1 + …)`, its `γ` term the mask's.
/// The padding leaves, literally 1, have none.
fn leaves(a: &CircuitArtifact, side: &str) -> Vec<(String, Option<String>)> {
    let mut out = Vec::new();
    for e in &a.layers[0].producing {
        let name = &a.relations[e.relation as usize].name;
        let Some(leaf) = name
            .strip_prefix("define_")
            .filter(|n| n.starts_with(&format!("{side}_")))
        else {
            continue;
        };
        let mask = match &e.gate {
            GateDef::Quadratic { linear, .. } => linear
                .iter()
                .find(|(c, _)| *c == Coeff::Challenge(challenge_slot::MEM_GAMMA))
                .map(|(_, x)| column_name(a, *x)),
            _ => None,
        };
        out.push((leaf.to_string(), mask));
    }
    out
}

fn leaf(name: impl Into<String>, mask: Option<String>) -> (String, Option<String>) {
    (name.into(), mask)
}

/// One side's leaves, padded with literal ones to 64.
fn padded(side: &str, mut out: Vec<(String, Option<String>)>) -> Vec<(String, Option<String>)> {
    for i in out.len()..64 {
        out.push(leaf(format!("{side}_pad_{i}"), None));
    }
    out
}

/// §5.2's reads: the anchor and the frame's end under `frame`, the control
/// under `op`, the state under `rd`, each port under its `pin` and each word
/// under its lane's `acc`.
fn io_reads() -> Vec<(String, Option<String>)> {
    let s = |n: &str| Some(n.to_string());
    let mut out = vec![
        leaf("read_anchor", s("frame")),
        leaf("read_frame_end", s("frame")),
        leaf("read_control", s("op")),
    ];
    out.extend((0..LANES).map(|m| leaf(format!("read_state{m}"), s("rd"))));
    out.extend((0..LANES).map(|j| leaf(format!("read_port{j}"), Some(format!("pin_{j}")))));
    out.extend((0..WORDS).map(|w| leaf(format!("read_w{w}"), Some(format!("acc_{}", w / 2)))));
    padded("read", out)
}

/// §5.2's writes: the frame's start under `frame`, the next control under
/// `op`, the output state under `keep` and the permutation's input under
/// `perm`, each port under its `pout`, each squeezed lane under its `sq` and
/// each word under its lane's `acc`.
fn io_writes() -> Vec<(String, Option<String>)> {
    let s = |n: &str| Some(n.to_string());
    let mut out = vec![
        leaf("write_frame_start", s("frame")),
        leaf("write_control", s("op")),
    ];
    out.extend((0..LANES).map(|m| leaf(format!("write_output{m}"), s("keep"))));
    out.extend((0..LANES).map(|m| leaf(format!("write_u{m}"), s("perm"))));
    out.extend((0..LANES).map(|j| leaf(format!("write_port{j}"), Some(format!("pout_{j}")))));
    out.extend((0..LANES).map(|j| leaf(format!("write_squeeze{j}"), Some(format!("sq_{j}")))));
    out.extend((0..WORDS).map(|w| leaf(format!("write_w{w}"), Some(format!("acc_{}", w / 2)))));
    padded("write", out)
}

/// 151 `M`, 135 `W` and 7 `S` columns where §5.2 puts them; 233 gates; 109
/// `RANGE16` obligations under `live` and the `DECODER` lookup under `op`;
/// 35 and 50 leaves, each under its mask, padded to 64 a side; and the
/// channels, `RANGE16` and `DECODER`, the program table the latter's.
#[test]
fn rx_io_is_the_pages_column_for_column() {
    let c = family_circuit(family::RX_IO, 16).expect("RX_IO at 2^16");
    let a = &c.artifact;
    assert_eq!(a.memory, io_m());
    assert_eq!(a.witness, io_w());
    assert_eq!(a.setup, strings(&IO_S));
    assert_eq!(
        (a.memory.len(), a.witness.len(), a.setup.len()),
        (151, 135, 7)
    );
    assert_eq!(a.virtuals.len(), 1, "range16 alone");

    let gates = gate_names(a);
    assert_eq!(gates.len(), 233);
    assert_eq!(gates, io_gates());

    let range: Vec<_> = a
        .lookups
        .iter()
        .filter(|l| l.channel == lookup_channel::RANGE16)
        .collect();
    for l in &range {
        assert_eq!(l.selector, PolyAddress::Memory(0), "{} under live", l.name);
    }
    let names: Vec<String> = range.iter().map(|l| l.name.clone()).collect();
    assert_eq!(names.len(), 109, "the RANGE16 tree's 128 leaves, 18 free");
    assert_eq!(names, io_obligations());
    let decoder: Vec<_> = a
        .lookups
        .iter()
        .filter(|l| l.channel == lookup_channel::DECODER)
        .collect();
    assert_eq!(decoder.len(), 1);
    assert_eq!(decoder[0].name, "decode_row");
    assert_eq!(decoder[0].selector, a.column("op").expect("op"));
    assert_eq!(decoder[0].tuple.len(), 7);
    assert_eq!(a.lookups.len(), 110);

    let reads = io_reads();
    let writes = io_writes();
    assert_eq!(reads.iter().filter(|(_, m)| m.is_some()).count(), 35);
    assert_eq!(writes.iter().filter(|(_, m)| m.is_some()).count(), 50);
    assert_eq!(leaves(a, "read"), reads);
    assert_eq!(leaves(a, "write"), writes);

    let specs: Vec<(u32, Vec<PolyAddress>, PolyAddress)> = c
        .channels
        .iter()
        .map(|s| (s.channel, s.table.clone(), s.multiplicity))
        .collect();
    assert_eq!(
        specs,
        [
            (
                lookup_channel::RANGE16,
                vec![PolyAddress::Virtual(VirtualKind::Range16)],
                PolyAddress::Witness(133),
            ),
            (
                lookup_channel::DECODER,
                (0..7).map(PolyAddress::Setup).collect(),
                PolyAddress::Witness(134),
            ),
        ]
    );
}

/// The frame row's `mask_a` is lane slots 0 and 1 loaded, `2^5 + 2^16`, as
/// `program::rx::IoMask::FRAME` packs it, and the lane slots' bits sit where
/// `constants::delegation::rx::io` puts them.
#[test]
fn the_masks_pack_as_the_constants_say() {
    use constants::delegation::rx::io;
    use constraints::rx_io::{lane_at, FRAME_MASK_A};
    assert_eq!(FRAME_MASK_A, (1 << 5) + (1 << 16));
    assert_eq!(lane_at(0), (false, io::LANES_A));
    assert_eq!(lane_at(3), (false, io::LANES_A + 3 * io::LANE_BITS));
    assert_eq!(lane_at(4), (true, 0));
    assert_eq!(lane_at(7), (true, 3 * io::LANE_BITS));
}

/// The circuit exists at every menu height from `RANGE16`'s floor, the same
/// columns at each, and at none below it.
#[test]
fn rx_io_exists_from_the_range16_floor() {
    let first = circuit(16);
    for vars in HEIGHTS {
        let a = circuit(vars);
        assert_eq!(a.trace_vars, vars);
        assert_eq!(
            (&a.memory, &a.witness, &a.setup),
            (&first.memory, &first.witness, &first.setup),
            "RX_IO at 2^{vars}"
        );
    }
    for vars in [4, 12, 15] {
        assert!(
            family_circuit(family::RX_IO, vars).is_none(),
            "RX_IO at 2^{vars}"
        );
    }
}
