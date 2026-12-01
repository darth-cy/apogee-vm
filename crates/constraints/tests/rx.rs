//! `RX_ARITH` and `RX_ROUNDS` held to `docs/spec/rx.md` column by column
//! (§5.1, §5.3, §5.5), and the two other keys of `poseidon2::rounds`, which
//! `RX_ROUNDS` shares, held to the columns and gates they had.
//!
//! The counts are the page's: its columns, obligations and leaves as §5.3 and
//! §5.5 state them. The gates, which the page lists and does not count, are
//! its listing counted by hand, each `Fp2` rule two and each mask boolean
//! (`docs/spec/memory.md` §8): 66 for `RX_ARITH`, 87 for `RX_ROUNDS`. A count
//! that disagrees is a difference between the page and the build, to be
//! reported, not matched.

use std::collections::BTreeSet;

use constants::{challenge_slot, family, lookup_channel};
use constraints::{family_circuit, CircuitArtifact, Coeff, GateDef, PolyAddress, VirtualKind};

const HEIGHTS: [u32; 4] = [16, 18, 20, 22];

fn circuit(fam: u32, vars: u32) -> CircuitArtifact {
    family_circuit(fam, vars)
        .unwrap_or_else(|| panic!("family {fam} has a circuit at 2^{vars}"))
        .artifact
}

/// `prefix0 … prefix{n−1}`, each with `suffix`.
fn run(prefix: &str, n: usize, suffix: &str) -> Vec<String> {
    (0..n).map(|i| format!("{prefix}{i}{suffix}")).collect()
}

fn strings(names: &[&str]) -> Vec<String> {
    names.iter().map(|n| n.to_string()).collect()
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

/// The obligations of `channel`, by name, each held to be under `live`.
fn obligations(a: &CircuitArtifact, channel: u32) -> Vec<&str> {
    let mine: Vec<_> = a.lookups.iter().filter(|l| l.channel == channel).collect();
    for l in &mine {
        assert_eq!(l.selector, PolyAddress::Memory(0), "{} under live", l.name);
    }
    mine.iter().map(|l| l.name.as_str()).collect()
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
                .map(|(_, x)| a.column_name(*x)),
            _ => None,
        };
        out.push((leaf.to_string(), mask));
    }
    out
}

trait Named {
    fn column_name(&self, x: PolyAddress) -> String;
}

impl Named for CircuitArtifact {
    fn column_name(&self, x: PolyAddress) -> String {
        match x {
            PolyAddress::Memory(i) => self.memory[i as usize].clone(),
            PolyAddress::Witness(i) => self.witness[i as usize].clone(),
            PolyAddress::Setup(i) => self.setup[i as usize].clone(),
            other => panic!("a leaf's mask is a committed column, not {other}"),
        }
    }
}

fn leaf(name: &str, mask: Option<&str>) -> (String, Option<String>) {
    (name.to_string(), mask.map(str::to_string))
}

// ---------------------------------------------------------------------------
// RX_ARITH
// ---------------------------------------------------------------------------

const ARITH_M: [&str; 14] = [
    "live", "call", "stamp", "rpc", "dp", "o0", "o1", "a0", "a1", "port_at", "pin", "pout", "in2",
    "out2",
];

const ARITH_W: [&str; 33] = [
    "mask",
    "da",
    "db",
    "dc",
    "k0",
    "k1",
    "const",
    "add",
    "sub",
    "mul",
    "muladd",
    "inv",
    "eq",
    "zero",
    "range",
    "split",
    "read",
    "in1",
    "out1",
    "b0",
    "b1",
    "c0",
    "c1",
    "p0",
    "p1",
    "rl",
    "rh",
    "rt",
    "ko",
    "idx",
    "mult_range16",
    "mult_decoder",
    "mult_rx_value",
];

const ARITH_S: [&str; 7] = [
    "table_rpc",
    "table_mask",
    "table_da",
    "table_db",
    "table_dc",
    "table_k0",
    "table_k1",
];

/// §5.3's gates: §5.1's `live`, masks and store, then the page's listing,
/// each `Fp2` rule a gate a coordinate.
fn arith_gates() -> BTreeSet<String> {
    let mut out = strings(&[
        "live_boolean",
        "pin_boolean",
        "pout_boolean",
        "in2_boolean",
        "out2_boolean",
        "mask_live",
        "mask_bits",
        "dead",
        "pin_rule",
        "pout_rule",
        "port_at_rule",
        "p0_rule",
        "p1_rule",
        "range_a1",
        "split_o1",
        "split_a1",
        "read_a1",
        "idx_rule",
        "bound",
        "ko_rule",
        "rt_rule",
        "read_rl",
        "read_rh",
        "in1_o1",
        "out1_a1",
    ]);
    for kind in &ARITH_W[6..19] {
        out.push(format!("{kind}_boolean"));
    }
    for rule in [
        "const", "add", "sub", "mul", "muladd", "inv", "eq_ab", "eq_oa", "zero_a", "zero_o",
        "range", "read", "out1", "out2",
    ] {
        out.extend(run(&format!("{rule}_c"), 2, ""));
    }
    out.into_iter().collect()
}

/// 14 `M`, 33 `W` and 7 `S` columns where §5.3 puts them; 66 gates; 3
/// `RANGE16` obligations, the `DECODER` lookup and 3 `RX_VALUE` reads, all
/// under `live`; 3 and 3 leaves, each under its mask; and the channels in id
/// order, `RX_VALUE`'s table the row's own `(stamp, call, o0, o1)`.
#[test]
fn rx_arith_is_the_pages_column_for_column() {
    let c = family_circuit(family::RX_ARITH, 16).expect("RX_ARITH at 2^16");
    let a = &c.artifact;
    assert_eq!(a.memory, strings(&ARITH_M));
    assert_eq!(a.witness, strings(&ARITH_W));
    assert_eq!(a.setup, strings(&ARITH_S));
    assert_eq!(a.memory.len() + a.witness.len() + a.setup.len(), 54);
    assert_eq!(a.virtuals.len(), 1, "range16 alone");

    let gates = gate_names(a);
    assert_eq!(gates.len(), 66);
    assert_eq!(gates, arith_gates());

    assert_eq!(
        obligations(a, lookup_channel::RANGE16),
        ["rl_range", "rh_range", "rt_range"]
    );
    assert_eq!(obligations(a, lookup_channel::DECODER), ["decode_row"]);
    assert_eq!(
        obligations(a, lookup_channel::RX_VALUE),
        ["value_a", "value_b", "value_c"]
    );
    assert_eq!(a.lookups.len(), 7);

    assert_eq!(
        leaves(a, "read"),
        [
            leaf("read_control", Some("live")),
            leaf("read_port0", Some("pin")),
            leaf("read_port1", Some("in2")),
            leaf("read_pad_3", None),
        ]
    );
    assert_eq!(
        leaves(a, "write"),
        [
            leaf("write_control", Some("live")),
            leaf("write_port0", Some("pout")),
            leaf("write_port1", Some("out2")),
            leaf("write_pad_3", None),
        ]
    );

    let m = |name: &str| a.column(name).expect("an M column");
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
                PolyAddress::Witness(30),
            ),
            (
                lookup_channel::DECODER,
                (0..7).map(PolyAddress::Setup).collect(),
                PolyAddress::Witness(31),
            ),
            (
                lookup_channel::RX_VALUE,
                vec![m("stamp"), m("call"), m("o0"), m("o1")],
                PolyAddress::Witness(32),
            ),
        ]
    );
}

// ---------------------------------------------------------------------------
// The rounds
// ---------------------------------------------------------------------------

/// A rounds circuit's `M` columns: `live cycle stamp s0 … s15 o0 … o15`, then
/// `extra`.
fn rounds_m(extra: &[&str]) -> Vec<String> {
    let mut out = strings(&["live", "cycle", "stamp"]);
    out.extend(run("s", 16, ""));
    out.extend(run("o", 16, ""));
    out.extend(strings(extra));
    out
}

/// A rounds circuit's `W` columns: the fifteen kind bits, `ext int`, the
/// S-boxes' `y y_sq y_cube`, with `op_c0` after the kinds (`after_kinds`, the
/// key of v2.0.0's `MPT_ROUNDS`) or after the S-boxes (RX's), and
/// `mult_range16` where there is a bound.
fn rounds_w(op_c0: Option<bool>) -> Vec<String> {
    let mut out = run("row", 15, "");
    if op_c0 == Some(true) {
        out.push("op_c0".into());
    }
    out.extend(strings(&["ext", "int"]));
    out.extend(run("y", 16, ""));
    out.extend(run("y", 16, "_sq"));
    out.extend(run("y", 16, "_cube"));
    if op_c0 == Some(false) {
        out.push("op_c0".into());
    }
    if op_c0.is_some() {
        out.push("mult_range16".into());
    }
    out
}

/// The gates every key shares: `live`, the kinds, one-hot, `ext` and `int`,
/// and each S-box's and output lane's rule; then the key's own.
fn rounds_gates(own: &[&str]) -> BTreeSet<String> {
    let mut out = strings(&["live_boolean", "one_kind", "ext_rule", "int_rule"]);
    out.extend(run("row", 15, "_boolean"));
    for suffix in ["_rule", "_sq_rule", "_cube_rule"] {
        out.extend(run("y", 16, suffix));
    }
    out.extend(run("o", 16, "_rule"));
    out.extend(strings(own));
    out.into_iter().collect()
}

/// The write leaves `write_o0 … write_o7`, the first `always` under `live`
/// and the rest under `keep`.
fn rounds_writes(always: usize, keep: &str) -> Vec<(String, Option<String>)> {
    (0..8)
        .map(|j| {
            let mask = if j < always { "live" } else { keep };
            leaf(&format!("write_o{j}"), Some(mask))
        })
        .collect()
}

/// 37 `M` and 67 `W` columns where §5.5 puts them, `op_c0` after the
/// S-boxes; 87 gates, `MPT_ROUNDS`' 85 with `keep_rule` reading `narrow`,
/// `narrow` boolean and only on row 14; the op's bound, 3 obligations; 8 and 8
/// leaves, pairs 0 and 1 written under `live` and 2–7 under `keep`; one
/// channel.
#[test]
fn rx_rounds_is_the_pages_column_for_column() {
    let c = family_circuit(family::RX_ROUNDS, 16).expect("RX_ROUNDS at 2^16");
    let a = &c.artifact;
    assert_eq!(a.memory, rounds_m(&["keep", "narrow"]));
    assert_eq!(a.witness, rounds_w(Some(false)));
    assert!(a.setup.is_empty());
    assert_eq!(a.memory.len() + a.witness.len(), 104);

    let gates = gate_names(a);
    assert_eq!(gates.len(), 87);
    let own = ["keep_boolean", "keep_rule", "narrow_boolean", "narrow_rule"];
    assert_eq!(gates, rounds_gates(&own));

    assert_eq!(
        obligations(a, lookup_channel::RANGE16),
        ["op_c0_range", "op_top_scaled", "op_lo_range"]
    );
    assert_eq!(a.lookups.len(), 3);
    let reads: Vec<_> = (0..8)
        .map(|j| leaf(&format!("read_s{j}"), Some("live")))
        .collect();
    assert_eq!(leaves(a, "read"), reads);
    assert_eq!(leaves(a, "write"), rounds_writes(2, "keep"));
    let channels: Vec<u32> = c.channels.iter().map(|s| s.channel).collect();
    assert_eq!(channels, [lookup_channel::RANGE16]);
}

/// The two keys `RX_ROUNDS` shares `poseidon2::rounds` with keep their
/// columns, gates, obligations and leaves: `MPT_ROUNDS` its `op_c0` after the
/// kinds, `keep = live − row14` and pairs 0–3 under `live`; `POSEIDON2_ROUNDS`
/// its stamp rule and every pair under `live`. The circuit pin holds their
/// bytes once recorded (`verifier-core/tests/circuit_pins.rs`).
#[test]
fn the_other_rounds_keep_their_layout() {
    let a = circuit(family::MPT_ROUNDS, 16);
    assert_eq!(a.memory, rounds_m(&["keep"]));
    assert_eq!(a.witness, rounds_w(Some(true)));
    assert_eq!(gate_names(&a), rounds_gates(&["keep_boolean", "keep_rule"]));
    assert_eq!(gate_names(&a).len(), 85);
    assert_eq!(
        obligations(&a, lookup_channel::RANGE16),
        ["op_c0_range", "op_top_scaled", "op_lo_range"]
    );
    assert_eq!(leaves(&a, "write"), rounds_writes(4, "keep"));

    let a = circuit(family::POSEIDON2_ROUNDS, 16);
    assert_eq!(a.memory, rounds_m(&[]));
    assert_eq!(a.witness, rounds_w(None));
    assert_eq!(gate_names(&a), rounds_gates(&["stamp_rule"]));
    assert!(a.lookups.is_empty());
    assert_eq!(leaves(&a, "write"), rounds_writes(8, "live"));
}

/// Both circuits exist at every menu height from `RANGE16`'s floor, the same
/// columns at each, and at none below it.
#[test]
fn rx_circuits_exist_from_the_range16_floor() {
    for fam in [family::RX_ARITH, family::RX_ROUNDS] {
        let first = circuit(fam, 16);
        for vars in HEIGHTS {
            let a = circuit(fam, vars);
            assert_eq!(a.trace_vars, vars);
            assert_eq!(
                (&a.memory, &a.witness, &a.setup),
                (&first.memory, &first.witness, &first.setup),
                "family {fam} at 2^{vars}"
            );
        }
        for vars in [4, 12, 15] {
            assert!(
                family_circuit(fam, vars).is_none(),
                "family {fam} at 2^{vars}"
            );
        }
    }
}
