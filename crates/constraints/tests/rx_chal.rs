//! `RX_CHAL` held to `docs/spec/rx.md` §5.4 column by column, with §5.1's op
//! row: its columns in the page's order, its gates, its obligations and
//! lookups, its leaves and their masks, its channels, its constants, and the
//! heights it is built at, `2^16` to `2^20` alone (§4.3).
//!
//! The counts are the page's: 185 committed columns (49 `M`, 126 `W`, 10
//! `S`), 29 obligations, 7 `RX_VALUE` and 7 `RX_BINOMIAL` lookups, 10 and 15
//! leaves, the data mode's read among them. The gates, which the page lists
//! and does not count, are its listing counted by hand, each mask boolean
//! (`docs/spec/memory.md` §8): 148. A count that disagrees is a difference
//! between the page and the build, to be reported, not matched.

use std::collections::BTreeSet;

use constants::{challenge_slot, family, lookup_channel};
use constraints::rx_chal::{G128, G64, K128, K64};
use constraints::{family_circuit, CircuitArtifact, Coeff, GateDef, PolyAddress, VirtualKind};

/// The whole-shell sampler's known answers, whose family lines give `B` and
/// `K` from a script that shares no code with this repository.
const VECTORS: &str = include_str!("../../pcs-verify/tests/vectors/shell.txt");
const SLOTS: usize = 7;
const SUMS: [&str; 8] = ["acc0", "acc1", "s0", "s1", "s2", "sb", "last", "j"];

fn strings(names: &[&str]) -> Vec<String> {
    names.iter().map(|n| n.to_string()).collect()
}

/// §5.4's `M` columns.
fn chal_m() -> Vec<String> {
    let mut out = strings(&["live", "call", "stamp", "rpc", "dp", "v0", "v1"]);
    out.extend(SUMS.iter().map(|n| format!("ai_{n}")));
    out.extend(SUMS.iter().map(|n| format!("ao_{n}")));
    out.extend((0..16).map(|k| format!("u_{k}")));
    out.extend(strings(&[
        "l0", "l1", "l2", "l3", "ic", "table", "pick", "check", "rdacc", "dyn",
    ]));
    out
}

/// §5.4's `W` columns, the multiplicities last.
fn chal_w() -> Vec<String> {
    let mut out = strings(&["mask", "d", "kb", "w", "i", "first", "fam64", "k128", "k64"]);
    out.extend((0..SLOTS).map(|q| format!("bin_{q}")));
    for q in 0..SLOTS {
        out.extend([
            format!("c_{q}"),
            format!("sg_{q}"),
            format!("t_{q}"),
            format!("tj_{q}"),
            format!("p_{q}0"),
            format!("p_{q}1"),
            format!("m_{q}"),
            format!("b0_{q}"),
            format!("b1_{q}"),
            format!("b2_{q}"),
        ]);
    }
    out.extend((0..29).map(|n| format!("x_{n}")));
    for j in 0..3 {
        out.extend([format!("inv_{j}"), format!("top_{j}")]);
    }
    out.extend(strings(&[
        "inv_k",
        "mult_range16",
        "mult_decoder",
        "mult_rx_value",
        "mult_rx_binomial",
    ]));
    out
}

/// The program table, `DECODER`'s, then the binomial table, `RX_BINOMIAL`'s.
const CHAL_S: [&str; 10] = [
    "table_rpc",
    "table_mask",
    "table_d",
    "table_kb",
    "table_w",
    "table_i",
    "binomial_key",
    "binomial_b0",
    "binomial_b1",
    "binomial_b2",
];

/// §5.4's gates: every mask boolean, the mask packed, then the page's
/// listing, a gate a rule and a lane's top test two.
fn chal_gates() -> BTreeSet<String> {
    let mut out = strings(&[
        "live_boolean",
        "table_boolean",
        "pick_boolean",
        "check_boolean",
        "rdacc_boolean",
        "dyn_boolean",
        "first_boolean",
        "fam64_boolean",
        "k128_boolean",
        "k64_boolean",
        "mask_live",
        "mask_bits",
        "check_rule",
        "rdacc_rule",
        "dead",
        "seed_c0",
        "seed_c1",
        "coordinate",
        "below",
        "twos_128",
        "twos_64",
    ]);
    for n in SUMS {
        out.extend([format!("first_{n}"), format!("sum_{n}")]);
    }
    for q in 0..SLOTS {
        out.extend([
            format!("bin_{q}_boolean"),
            format!("sg_{q}_boolean"),
            format!("t_{q}_boolean"),
            format!("order_{q}"),
            format!("unused_sg_{q}"),
            format!("unused_t_{q}"),
            format!("twos_{q}"),
            format!("weight_{q}"),
        ]);
        out.extend((0..3).map(|r| format!("unused_b{r}_{q}")));
    }
    out.extend((0..16).map(|k| format!("seed_u_{k}")));
    for j in 0..3 {
        out.extend([
            format!("halves_{j}"),
            format!("top_{j}_inverse"),
            format!("top_{j}_at_nonzero"),
            format!("canonical_{j}"),
        ]);
    }
    out.extend((0..6).map(|t| format!("digit_{t}")));
    out.into_iter().collect()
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

/// One side's leaves, each `(name, mask)`, padded with literal ones to 16.
fn padded(side: &str, masked: &[(String, &str)]) -> Vec<(String, Option<String>)> {
    let mut out: Vec<(String, Option<String>)> = masked
        .iter()
        .map(|(n, m)| (n.clone(), Some(m.to_string())))
        .collect();
    for i in out.len()..16 {
        out.push((format!("{side}_pad_{i}"), None));
    }
    out
}

/// §5.4's reads: the control under `live`, the `TABLE`'s ports under
/// `table`, the sums in under `rdacc`, the data mode's coordinate under
/// `dyn`, the permutation's output under `check`.
fn chal_reads() -> Vec<(String, Option<String>)> {
    let mut out = vec![("read_control".to_string(), "live")];
    out.extend((0..2).map(|j| (format!("read_port{j}"), "table")));
    out.extend((0..4).map(|n| (format!("read_sums{n}"), "rdacc")));
    out.push(("read_coordinate".to_string(), "dyn"));
    out.extend((0..2).map(|m| (format!("read_output{m}"), "check")));
    padded("read", &out)
}

/// §5.4's writes: the next control under `live`, the sums out under `pick`,
/// the permutation's input and `c(α)`'s ports under `check`.
fn chal_writes() -> Vec<(String, Option<String>)> {
    let mut out = vec![("write_control".to_string(), "live")];
    out.extend((0..4).map(|n| (format!("write_sums{n}"), "pick")));
    out.extend((0..8).map(|m| (format!("write_u{m}"), "check")));
    out.extend((0..2).map(|j| (format!("write_port{j}"), "check")));
    padded("write", &out)
}

/// 49 `M`, 126 `W` and 10 `S` columns where §5.4 puts them; 148 gates; 29
/// `RANGE16` obligations, the `DECODER` lookup and 7 `RX_VALUE` reads under
/// `live` and 7 `RX_BINOMIAL` lookups each under its slot's `bin_q`; 10 and
/// 15 leaves under their masks, padded to 16 a side; and the four channels.
#[test]
fn rx_chal_is_the_pages_column_for_column() {
    let c = family_circuit(family::RX_CHAL, 16).expect("RX_CHAL at 2^16");
    let a = &c.artifact;
    assert_eq!(a.memory, chal_m());
    assert_eq!(a.witness, chal_w());
    assert_eq!(a.setup, strings(&CHAL_S));
    assert_eq!(
        (a.memory.len(), a.witness.len(), a.setup.len()),
        (49, 126, 10)
    );
    assert_eq!(a.virtuals.len(), 1, "range16 alone");

    let gates = gate_names(a);
    assert_eq!(gates.len(), 148);
    assert_eq!(gates, chal_gates());

    let live = PolyAddress::Memory(0);
    let on = |channel: u32| -> Vec<(String, String, usize)> {
        a.lookups
            .iter()
            .filter(|l| l.channel == channel)
            .map(|l| (l.name.clone(), column_name(a, l.selector), l.tuple.len()))
            .collect()
    };
    let under_live = |names: Vec<String>, width: usize| -> Vec<(String, String, usize)> {
        names
            .into_iter()
            .map(|n| (n, "live".to_string(), width))
            .collect()
    };
    let x: Vec<String> = (0..29).map(|n| format!("x_{n}_range")).collect();
    assert_eq!(on(lookup_channel::RANGE16), under_live(x, 1));
    assert_eq!(
        on(lookup_channel::DECODER),
        under_live(vec!["decode_row".into()], 6)
    );
    let values: Vec<String> = (0..SLOTS).map(|q| format!("value_{q}")).collect();
    assert_eq!(on(lookup_channel::RX_VALUE), under_live(values, 4));
    let binomials: Vec<(String, String, usize)> = (0..SLOTS)
        .map(|q| (format!("binomial_{q}"), format!("bin_{q}"), 4))
        .collect();
    assert_eq!(on(lookup_channel::RX_BINOMIAL), binomials);
    assert_eq!(a.lookups.len(), 29 + 1 + 7 + 7);
    assert!(a
        .lookups
        .iter()
        .filter(|l| l.channel != lookup_channel::RX_BINOMIAL)
        .all(|l| l.selector == live));

    let (reads, writes) = (chal_reads(), chal_writes());
    assert_eq!(reads.iter().filter(|(_, m)| m.is_some()).count(), 10);
    assert_eq!(writes.iter().filter(|(_, m)| m.is_some()).count(), 15);
    assert_eq!(leaves(a, "read"), reads);
    assert_eq!(leaves(a, "write"), writes);

    // The store's table is the row's own key and value, `(stamp, call, v0,
    // v1)`; the binomial table the setup columns after the program table's.
    let specs: Vec<(u32, Vec<PolyAddress>, PolyAddress)> = c
        .channels
        .iter()
        .map(|s| (s.channel, s.table.clone(), s.multiplicity))
        .collect();
    let m = |n: &str| a.column(n).expect("an M column");
    assert_eq!(
        specs,
        [
            (
                lookup_channel::RANGE16,
                vec![PolyAddress::Virtual(VirtualKind::Range16)],
                PolyAddress::Witness(122),
            ),
            (
                lookup_channel::DECODER,
                (0..6).map(PolyAddress::Setup).collect(),
                PolyAddress::Witness(123),
            ),
            (
                lookup_channel::RX_VALUE,
                vec![m("stamp"), m("call"), m("v0"), m("v1")],
                PolyAddress::Witness(124),
            ),
            (
                lookup_channel::RX_BINOMIAL,
                (6..10).map(PolyAddress::Setup).collect(),
                PolyAddress::Witness(125),
            ),
        ]
    );
}

/// The circuit's `K` and `G` are the shell's (`docs/spec/rx.md` §2.4,
/// §5.4): each family line of the vectors gives `B` and `K`, and `G =
/// 2^(s+δ−32)·B`, `δ` 1 for `FAMILY_128` and 0 for `FAMILY_64`, has the
/// circuit's seven halfwords, low first, and no eighth.
#[test]
fn the_constants_are_the_shells() {
    let mut seen = 0;
    for line in VECTORS.lines().filter(|l| l.starts_with("family ")) {
        let w: Vec<&str> = line.split_whitespace().collect();
        let (s, b, k): (u32, u128, u64) = (
            w[3].parse().expect("s"),
            w[5].parse().expect("B"),
            w[7].parse().expect("K"),
        );
        let (delta, want_k, want_g) = match w[1] {
            "FAMILY_128" => (1, K128, G128),
            "FAMILY_64" => (0, K64, G64),
            other => panic!("no family {other}"),
        };
        assert_eq!(k, want_k, "{line}");
        let g = b << (s + delta - 32);
        let halfwords: Vec<u64> = (0..8).map(|i| (g >> (16 * i)) as u64 & 0xffff).collect();
        assert_eq!(halfwords[..7], want_g, "{line}");
        assert_eq!(halfwords[7], 0, "{line}");
        assert_eq!(g >> 112, 0, "{line}");
        seen += 1;
    }
    assert_eq!(seen, 2);
}

/// The circuit exists at every height from `RANGE16`'s floor to its cap,
/// `2^16` to `2^20`, the same columns at each, and at none outside them.
#[test]
fn rx_chal_exists_from_the_floor_to_the_cap() {
    let first = family_circuit(family::RX_CHAL, 16)
        .expect("RX_CHAL at 2^16")
        .artifact;
    for vars in 16..=20 {
        let a = family_circuit(family::RX_CHAL, vars)
            .unwrap_or_else(|| panic!("RX_CHAL has a circuit at 2^{vars}"))
            .artifact;
        assert_eq!(a.trace_vars, vars);
        assert_eq!(
            (&a.memory, &a.witness, &a.setup),
            (&first.memory, &first.witness, &first.setup),
            "RX_CHAL at 2^{vars}"
        );
    }
    assert_eq!(family::RX_CHAL_MAX_HEIGHT, 1 << 20);
    for vars in [4, 12, 15, 21, 22] {
        assert!(
            family_circuit(family::RX_CHAL, vars).is_none(),
            "RX_CHAL at 2^{vars}"
        );
    }
}
