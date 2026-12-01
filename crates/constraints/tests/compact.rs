//! `ADD_SUB_LUI_AUIPC`'s compact form at `2^16`, `docs/spec/add-sub.md` §6,
//! held to the page column by column, and the registry around it: the form
//! exists at `2^16` alone, and the circuits at `2^20` and `2^22` keep the
//! shape `docs/spec/circuits.md` §1 gives them.
//!
//! The counts are C2's hand count of the page, made before the circuit was
//! built: 28 `M`, 39 `W` and 7 `S` columns, 60 gates, obligations 0/22/0/1,
//! 6 row-wise gate lists and 256 inner columns. They are not read back off
//! the circuit.

use constants::{family, lookup_channel};
use constraints::add_sub::{self, COMPACT_TRACE_VARS};
use constraints::lookup::{check_copowers, check_discharge, ChannelSpec};
use constraints::memory::{
    check_memory, frame, frame_queries, gap_c0, gap_c1, rd_inv, rd_is_zero, rd_selected,
    rd_selected_hi, FrameForm, CYCLE, FIELD_MASK, FIELD_READ_TS, FRAME_DELTA, FRAME_NAMES, PC,
};
use constraints::{
    family_circuit, frame_form, CircuitArtifact, Coeff, GateDef, LookupExpr, PolyAddress,
    VirtualKind,
};
use field::Fp;

const FAM: u32 = family::ADD_SUB_LUI_AUIPC;

/// The registry's compact form.
fn compact() -> CircuitArtifact {
    family_circuit(FAM, COMPACT_TRACE_VARS)
        .expect("ADD_SUB_LUI_AUIPC has its compact form at 2^16")
        .artifact
}

/// The registry's circuit at `2^vars`, `vars` from 19.
fn standard(vars: u32) -> CircuitArtifact {
    family_circuit(FAM, vars)
        .expect("ADD_SUB_LUI_AUIPC has a circuit from 2^19")
        .artifact
}

fn lit(v: u64) -> Coeff {
    Coeff::Literal(Fp::from_u64(v))
}

fn minus(v: u64) -> Coeff {
    Coeff::Literal(-Fp::from_u64(v))
}

/// `Linear { [(c, x)], 0 }`.
fn one(c: Coeff, x: PolyAddress) -> GateDef {
    GateDef::Linear {
        terms: vec![(c, x)],
        constant: lit(0),
    }
}

/// Gate list 0's enforcing gates, by name, in order.
fn gate_names(a: &CircuitArtifact) -> Vec<&str> {
    a.layers[0]
        .enforcing
        .iter()
        .map(|e| a.relations[e.relation as usize].name.as_str())
        .collect()
}

/// The enforcing gate named `name`.
fn gate<'a>(a: &'a CircuitArtifact, name: &str) -> &'a GateDef {
    let e = a.layers[0]
        .enforcing
        .iter()
        .find(|e| a.relations[e.relation as usize].name == name)
        .unwrap_or_else(|| panic!("no gate `{name}`"));
    &e.gate
}

/// The obligation named `name`.
fn lookup<'a>(a: &'a CircuitArtifact, name: &str) -> &'a LookupExpr {
    a.lookups
        .iter()
        .find(|l| l.name == name)
        .unwrap_or_else(|| panic!("no obligation `{name}`"))
}

/// Obligations per channel: `TIMESTAMP/RANGE16/GENERIC/DECODER`.
fn per_channel(a: &CircuitArtifact) -> [usize; 4] {
    [
        lookup_channel::TIMESTAMP,
        lookup_channel::RANGE16,
        lookup_channel::GENERIC,
        lookup_channel::DECODER,
    ]
    .map(|ch| a.lookups.iter().filter(|l| l.channel == ch).count())
}

/// The row-wise gate lists: gate list 0 and the lists that combine sibling
/// nodes, every list before the halving ones.
fn row_wise(a: &CircuitArtifact) -> usize {
    a.layers.iter().filter(|l| !l.halving).count()
}

/// The inner columns: every layer above the base, summed.
fn inner(a: &CircuitArtifact) -> usize {
    a.layers.iter().map(|l| l.width as usize).sum()
}

/// A channel's id, table and multiplicity.
fn channel_parts(specs: &[ChannelSpec]) -> Vec<(u32, Vec<PolyAddress>, PolyAddress)> {
    specs
        .iter()
        .map(|s| (s.channel, s.table.clone(), s.multiplicity))
        .collect()
}

/// `x` of `from` as the column of `to` with the same name; a virtual table
/// as itself.
fn renamed(x: PolyAddress, from: &CircuitArtifact, to: &CircuitArtifact) -> PolyAddress {
    let name = match x {
        PolyAddress::Memory(i) => &from.memory[i as usize],
        PolyAddress::Witness(i) => &from.witness[i as usize],
        PolyAddress::Setup(i) => &from.setup[i as usize],
        PolyAddress::Virtual(_) => return x,
        other => panic!("a gate of list 0 reads committed and virtual columns, not {other}"),
    };
    to.column(name)
        .unwrap_or_else(|| panic!("the compact form has no column `{name}`"))
}

/// `g` over `from`'s columns, rewritten over `to`'s columns of the same names.
fn renamed_gate(g: &GateDef, from: &CircuitArtifact, to: &CircuitArtifact) -> GateDef {
    let r = |x: &PolyAddress| renamed(*x, from, to);
    match g {
        GateDef::Linear { terms, constant } => GateDef::Linear {
            terms: terms.iter().map(|(c, x)| (*c, r(x))).collect(),
            constant: *constant,
        },
        GateDef::Quadratic {
            constant,
            linear,
            products,
        } => GateDef::Quadratic {
            constant: *constant,
            linear: linear.iter().map(|(c, x)| (*c, r(x))).collect(),
            products: products.iter().map(|(c, y, z)| (*c, r(y), r(z))).collect(),
        },
        other => panic!("a family gate is Linear or Quadratic, not {other:?}"),
    }
}

/// The frame's 14 gates, first in gate list 0 (`docs/spec/memory.md` §2.4).
const FRAME_GATES: [&str; 14] = [
    "pc_mask_boolean",
    "rs1_mask_boolean",
    "rs2_mask_boolean",
    "rd_mask_boolean",
    "pc_step",
    "rs1_writes_back",
    "rs1_writes_back_hi",
    "rs2_writes_back",
    "rs2_writes_back_hi",
    "rd_is_zero_inverse",
    "rd_is_zero_at_nonzero",
    "rd_is_zero_boolean",
    "rd_write_masked",
    "rd_write_masked_hi",
];

/// C2's count, `docs/spec/circuits.md` §1: 28 `M`, 39 `W` and 7 `S` columns,
/// 60 gates, 0/22/0/1 obligations, 6 row-wise gate lists, 16 halving ones and
/// 256 inner columns, the outputs being the two roots and two channels'
/// pairs.
///
/// A count that disagrees is a difference between the page and the build, to
/// be reported, not matched.
#[test]
fn the_compact_form_has_c2s_shape() {
    let c = family_circuit(FAM, 16).expect("the compact form");
    let a = &c.artifact;
    assert_eq!(a.trace_vars, 16);
    assert_eq!(
        [a.memory.len(), a.witness.len(), a.setup.len()],
        [28, 39, 7]
    );
    assert_eq!(a.memory.len() + a.witness.len() + a.setup.len(), 74);
    assert_eq!(gate_names(a).len(), 60);
    let enforcing: usize = a.layers.iter().map(|l| l.enforcing.len()).sum();
    assert_eq!(enforcing, 60, "every enforcing gate is in gate list 0");
    assert_eq!(per_channel(a), [0, 22, 0, 1]);
    assert_eq!(row_wise(a), 6);
    assert_eq!(a.layers.iter().filter(|l| l.halving).count(), 16);
    assert_eq!(inner(a), 256);
    assert_eq!(a.outputs.len(), 6);
    assert_eq!(*a, add_sub::compact_artifact(16));
    assert_eq!(c.channels, add_sub::compact_channels());
}

/// Every column where §6 puts it, by name.
#[test]
fn the_compact_columns_are_the_pages() {
    let a = compact();
    let mut memory = vec![String::from("cycle")];
    for q in ["pc", "rs1", "rs2", "rd"] {
        for f in ["mask", "addr", "read_ts", "read_value", "write_value"] {
            memory.push(format!("{q}_{f}"));
        }
    }
    for q in ["rs1", "rs2", "rd"] {
        for f in ["read_hi", "write_hi"] {
            memory.push(format!("{q}_{f}"));
        }
    }
    memory.push(String::from("delegates"));
    assert_eq!(a.memory, memory);

    let mut witness = Vec::new();
    for q in ["pc", "rs1", "rs2", "rd"] {
        witness.push(format!("{q}_gap_c0"));
        witness.push(format!("{q}_gap_c1"));
    }
    witness.extend(
        [
            "rd_inv",
            "rd_is_zero",
            "rd_selected",
            "rd_selected_hi",
            "decoded_next_pc",
            "decoded_rs1",
            "decoded_rs2",
            "decoded_rd",
            "decoded_imm",
            "decoded_extra_mask",
        ]
        .map(String::from),
    );
    witness.extend(add_sub::KINDS.map(|k| format!("kind_{k}")));
    witness.extend(
        [
            "imm_negative",
            "is_exit",
            "is_fence",
            "c0",
            "c1",
            "rd_lo_h16",
            "rd_lo_sign",
            "rd_hi_h16",
            "pc_wrap",
            "next_pc_h16",
            "mult_range16",
            "mult_decoder",
        ]
        .map(String::from),
    );
    assert_eq!(a.witness, witness);
    // §6's ranges: the frame's chunks, the x0 gadget, the decoded row, the
    // kinds, the family's own, the multiplicities.
    let w = |name: &str| a.column(name).expect("a column");
    assert_eq!(w("pc_gap_c0"), PolyAddress::Witness(0));
    assert_eq!(w("rd_gap_c1"), PolyAddress::Witness(7));
    assert_eq!(w("rd_inv"), PolyAddress::Witness(8));
    assert_eq!(w("decoded_next_pc"), PolyAddress::Witness(12));
    assert_eq!(w("kind_system"), PolyAddress::Witness(18));
    assert_eq!(w("imm_negative"), PolyAddress::Witness(27));
    assert_eq!(w("next_pc_h16"), PolyAddress::Witness(36));
    assert_eq!(w("mult_range16"), PolyAddress::Witness(37));
    assert_eq!(w("mult_decoder"), PolyAddress::Witness(38));
    assert_eq!(w("delegates"), PolyAddress::Memory(27));

    let setup: Vec<String> = ["pc", "next_pc", "rs1", "rs2", "rd", "imm", "extra_mask"]
        .map(|f| format!("table_{f}"))
        .into();
    assert_eq!(a.setup, setup);
    assert_eq!(
        a.virtuals,
        vec![(VirtualKind::Range16, String::from("range16"))]
    );
}

/// The frame's helpers place the compact frame's columns as §2.4 does:
/// `W[2s]`, `W[2s + 1]`, the x0 gadget at `W[2w .. 2w + 4]`.
#[test]
fn the_compact_frame_is_where_memory_md_puts_it() {
    let a = compact();
    let queries = frame_queries(FAM);
    let w = queries.len();
    assert_eq!(FrameForm::default(), FrameForm::Standard);
    assert_eq!(FrameForm::Standard.gap_columns(w), 4);
    assert_eq!(FrameForm::Compact.gap_columns(w), 8);
    assert_eq!(FrameForm::Standard.gap_obligations(), 2);
    assert_eq!(FrameForm::Compact.gap_obligations(), 4);
    assert_eq!(FrameForm::Standard.gap_channel(), lookup_channel::TIMESTAMP);
    assert_eq!(FrameForm::Compact.gap_channel(), lookup_channel::RANGE16);
    for (at, &q) in queries.iter().enumerate() {
        let name = FRAME_NAMES[q];
        assert_eq!(gap_c0(at), PolyAddress::Witness(2 * at as u32));
        assert_eq!(gap_c1(at), PolyAddress::Witness(2 * at as u32 + 1));
        assert_eq!(a.column(&format!("{name}_gap_c0")), Some(gap_c0(at)));
        assert_eq!(a.column(&format!("{name}_gap_c1")), Some(gap_c1(at)));
    }
    let g = FrameForm::Compact.gap_columns(w);
    assert_eq!(a.column("rd_inv"), Some(rd_inv(g)));
    assert_eq!(a.column("rd_is_zero"), Some(rd_is_zero(g)));
    assert_eq!(a.column("rd_selected"), Some(rd_selected(g)));
    assert_eq!(a.column("rd_selected_hi"), Some(rd_selected_hi(g)));
}

/// §6's gates: the 59 of the circuit at `2^20`, the frame's 14 first, in that
/// circuit's order, and `rd_lo_sign_zero` directly before `w_extend`. Each of
/// the 59 is the same polynomial over the same named columns; only where the
/// columns sit has moved.
#[test]
fn the_compact_gates_are_the_59_and_the_sign_held_0() {
    let (s, c) = (standard(20), compact());
    let (sn, cn) = (gate_names(&s), gate_names(&c));
    assert_eq!(sn.len(), 59);
    let mut expected = sn.clone();
    let at = expected
        .iter()
        .position(|n| *n == "w_extend")
        .expect("w_extend");
    expected.insert(at, "rd_lo_sign_zero");
    assert_eq!(cn, expected);
    assert_eq!(cn[..14], FRAME_GATES);
    assert_eq!(sn[..14], FRAME_GATES);
    for name in &sn {
        assert_eq!(
            renamed_gate(gate(&s, name), &s, &c),
            *gate(&c, name),
            "{name}"
        );
    }
    let sign = c.column("rd_lo_sign").expect("rd_lo_sign");
    assert_eq!(*gate(&c, "rd_lo_sign_zero"), one(lit(1), sign));
}

/// §6's obligations, in order: the frame's 16, four a query in slot order
/// (`docs/spec/memory.md` §2.4), each written out; `rd_lo_hi_range` and
/// `rd_lo_lo_range`, `Family::word`'s over `sel`; the `rd_hi` and `next_pc`
/// pairs; `decode_row` last. Every obligation the circuit at `2^20` shares
/// is that circuit's over the same named columns.
#[test]
fn the_compact_obligations_are_the_pages() {
    let (s, c) = (standard(20), compact());
    let names: Vec<&str> = c.lookups.iter().map(|l| l.name.as_str()).collect();
    let mut expected = Vec::new();
    for q in ["pc", "rs1", "rs2", "rd"] {
        for o in ["gap_c0", "gap_c1", "gap_top", "gap_lo"] {
            expected.push(format!("{o}_{q}"));
        }
    }
    expected.extend(
        [
            "rd_lo_hi_range",
            "rd_lo_lo_range",
            "rd_hi_hi_range",
            "rd_hi_lo_range",
            "next_pc_hi_range",
            "next_pc_lo_range",
            "decode_row",
        ]
        .map(String::from),
    );
    assert_eq!(names, expected);

    let range16 = lookup_channel::RANGE16;
    for (at, &q) in frame_queries(FAM).iter().enumerate() {
        let name = FRAME_NAMES[q];
        let (c0, c1, selector) = (gap_c0(at), gap_c1(at), frame(at, FIELD_MASK));
        let constant = match q {
            PC => minus(4),
            _ => Coeff::Literal(Fp::from_u64(FRAME_DELTA[q]) - Fp::ONE),
        };
        let obligation = |o: &str, tuple: GateDef| LookupExpr {
            name: format!("{o}_{name}"),
            channel: range16,
            selector,
            tuple: vec![tuple],
        };
        let want = [
            obligation("gap_c0", one(lit(1), c0)),
            obligation("gap_c1", one(lit(1), c1)),
            obligation("gap_top", one(lit(1 << 10), c1)),
            obligation(
                "gap_lo",
                GateDef::Linear {
                    terms: vec![
                        (lit(4), CYCLE),
                        (minus(1), frame(at, FIELD_READ_TS)),
                        (minus(1 << 16), c0),
                        (minus(1 << 32), c1),
                    ],
                    constant,
                },
            ),
        ];
        assert_eq!(c.lookups[4 * at..4 * at + 4], want, "{name}");
    }

    let live = frame(0, FIELD_MASK);
    let h = c.column("rd_lo_h16").expect("rd_lo_h16");
    let sel = c.column("rd_selected").expect("rd_selected");
    assert_eq!(
        *lookup(&c, "rd_lo_hi_range"),
        LookupExpr {
            name: String::from("rd_lo_hi_range"),
            channel: range16,
            selector: live,
            tuple: vec![one(lit(1), h)],
        }
    );
    assert_eq!(
        lookup(&c, "rd_lo_lo_range").tuple,
        vec![GateDef::Linear {
            terms: vec![(lit(1), sel), (minus(1 << 16), h)],
            constant: lit(0),
        }]
    );
    for name in [
        "rd_lo_lo_range",
        "rd_hi_hi_range",
        "rd_hi_lo_range",
        "next_pc_hi_range",
        "next_pc_lo_range",
        "decode_row",
    ] {
        let (was, is) = (lookup(&s, name), lookup(&c, name));
        assert_eq!(is.channel, was.channel, "{name}");
        assert_eq!(is.selector, renamed(was.selector, &s, &c), "{name}");
        let tuple: Vec<GateDef> = was.tuple.iter().map(|g| renamed_gate(g, &s, &c)).collect();
        assert_eq!(is.tuple, tuple, "{name}");
    }
    assert!(s.lookups.iter().any(|l| l.name == "rd_lo_get_sign"));
    assert!(!c.lookups.iter().any(|l| l.name == "rd_lo_get_sign"));
}

/// §6's channels: `RANGE16` over `V[range16]`, counted by `W[37]`, then
/// `DECODER` over `S[0 .. 7)`, counted by `W[38]`; no `TIMESTAMP`, no
/// `GENERIC`. They ascend by id, and discharge every obligation.
#[test]
fn the_compact_channels_are_range16_then_decoder() {
    let c = family_circuit(FAM, 16).expect("the compact form");
    assert_eq!(
        channel_parts(&c.channels),
        vec![
            (
                lookup_channel::RANGE16,
                vec![PolyAddress::Virtual(VirtualKind::Range16)],
                PolyAddress::Witness(37),
            ),
            (
                lookup_channel::DECODER,
                (0..7).map(PolyAddress::Setup).collect(),
                PolyAddress::Witness(38),
            ),
        ]
    );
    assert!(!c.reads_generic_table());
    assert_eq!(check_discharge(&c.artifact, &c.channels), Ok(()));
    assert_eq!(check_memory(&c.artifact), Ok(()));
    assert_eq!(c.artifact.validate(), Ok(()));
    assert!(c.artifact.padding.zero_row_valid);
}

/// The registry builds the compact form at `2^16` and at no other height:
/// `ADD_SUB_LUI_AUIPC` has a circuit at 16 and from 19, none at 17 or 18,
/// and §1–§5's from 19. No other execution family has one at `2^16`.
/// [`frame_form`], the registry's choice, says compact exactly there.
#[test]
fn the_registry_builds_the_compact_form_at_2_16_alone() {
    assert_eq!(family::ADD_SUB_COMPACT_HEIGHT, 1 << 16);
    assert_eq!(COMPACT_TRACE_VARS, 16);
    assert!(family::HEIGHT_MENU.contains(&family::ADD_SUB_COMPACT_HEIGHT));
    for vars in 12..=22 {
        let c = family_circuit(FAM, vars);
        match vars {
            16 => {
                let c = c.expect("the compact form");
                assert_eq!(c.artifact, add_sub::compact_artifact(16));
                assert_eq!(c.channels, add_sub::compact_channels());
            }
            19.. => {
                let c = c.expect("the circuit of §1–§5");
                assert_eq!(c.artifact, add_sub::artifact(vars), "2^{vars}");
                assert_eq!(c.channels, add_sub::channels(), "2^{vars}");
            }
            _ => assert!(c.is_none(), "2^{vars}"),
        }
        let form = match vars {
            16 => FrameForm::Compact,
            _ => FrameForm::Standard,
        };
        assert_eq!(frame_form(FAM, vars), form, "2^{vars}");
    }
    for f in family::JUMP_BRANCH_SLT..=family::ATOMICS {
        assert!(family_circuit(f, 16).is_none(), "family {f} at 2^16");
        assert_eq!(frame_form(f, 16), FrameForm::Standard, "family {f}");
    }
}

/// The circuits at `2^20` and `2^22` keep `docs/spec/circuits.md` §1's shape:
/// 28, 37 and 11 columns, 59 gates, 8/5/1/1, 5 row-wise lists, and 336 and
/// 356 inner columns, the frame's `TIMESTAMP` chunks first among the `W`
/// columns. Their bytes are `verifier-core`'s circuit pin's.
#[test]
fn the_circuits_at_2_20_and_2_22_keep_their_shape() {
    for (vars, inner_columns) in [(20, 336), (22, 356)] {
        let c = family_circuit(FAM, vars).expect("the circuit");
        let a = &c.artifact;
        assert_eq!(
            [a.memory.len(), a.witness.len(), a.setup.len()],
            [28, 37, 11]
        );
        assert_eq!(gate_names(a).len(), 59, "2^{vars}");
        assert!(!gate_names(a).contains(&"rd_lo_sign_zero"));
        assert_eq!(per_channel(a), [8, 5, 1, 1], "2^{vars}");
        assert_eq!(row_wise(a), 5, "2^{vars}");
        assert_eq!(inner(a), inner_columns, "2^{vars}");
        let ids: Vec<u32> = c.channels.iter().map(|s| s.channel).collect();
        assert_eq!(
            ids,
            [
                lookup_channel::TIMESTAMP,
                lookup_channel::RANGE16,
                lookup_channel::GENERIC,
                lookup_channel::DECODER,
            ]
        );
        assert_eq!(
            a.virtuals,
            vec![
                (VirtualKind::Range19, String::from("range19")),
                (VirtualKind::Range16, String::from("range16")),
            ]
        );
        assert_eq!(
            a.witness[..4],
            ["pc_gap_hi", "rs1_gap_hi", "rs2_gap_hi", "rd_gap_hi"].map(String::from)
        );
        assert_eq!(a.column("rd_selected"), Some(PolyAddress::Witness(6)));
        assert_eq!(frame_form(FAM, vars), FrameForm::Standard);
    }
}

/// `gap_top_<q>` bounds `2^10·c1`, which says `c1 < 2^6` only beside
/// `gap_c1_<q>` under the same mask, which the assembly checks
/// (`docs/spec/lookup.md` §11). The pairing holds in the registry's circuit
/// and fails when a direct bound is dropped or moved under another mask.
#[test]
fn every_top_chunk_keeps_its_copower_pairing() {
    let a = compact();
    let queries = frame_queries(FAM);
    let scaled: Vec<(PolyAddress, PolyAddress)> = (0..queries.len())
        .map(|at| (gap_c1(at), frame(at, FIELD_MASK)))
        .collect();
    assert_eq!(check_copowers(&a, &scaled), Ok(()));
    for (at, &q) in queries.iter().enumerate() {
        let direct = format!("gap_c1_{}", FRAME_NAMES[q]);
        let mut dropped = a.clone();
        dropped.lookups.retain(|l| l.name != direct);
        assert!(
            check_copowers(&dropped, &scaled).is_err(),
            "{direct} dropped"
        );
        if at > 0 {
            let mut moved = a.clone();
            for l in moved.lookups.iter_mut().filter(|l| l.name == direct) {
                l.selector = frame(0, FIELD_MASK);
            }
            assert!(check_copowers(&moved, &scaled).is_err(), "{direct} moved");
        }
    }
}

/// The four obligations admit a gap's honest chunks at both ends of
/// `[0, 2^38)` and at the chunk boundaries, and refuse `2^38`: with `c1`
/// below `2^6` and `c0` below `2^16`, the remainder of `2^38` is at least
/// `2^16`. The gap is the library's, `gap_lo_rd` evaluated at `cycle` and
/// `read_ts`.
#[test]
fn the_compact_gap_admits_0_to_2_38_and_not_2_38() {
    let a = compact();
    let at = frame_queries(FAM).len() - 1;
    let [c0_range, c1_range, top, lo] = ["gap_c0_rd", "gap_c1_rd", "gap_top_rd", "gap_lo_rd"]
        .map(|n| lookup(&a, n).tuple[0].clone());
    let value = |g: &GateDef, cells: &[(PolyAddress, u64)]| -> Fp {
        let GateDef::Linear { terms, constant } = g else {
            panic!("a range obligation is Linear");
        };
        let coeff = |c: &Coeff| match c {
            Coeff::Literal(v) => *v,
            Coeff::Challenge(_) => panic!("a range obligation's coefficients are literals"),
        };
        let cell = |x: &PolyAddress| {
            cells
                .iter()
                .find(|(y, _)| y == x)
                .map_or(Fp::ZERO, |(_, v)| Fp::from_u64(*v))
        };
        terms
            .iter()
            .fold(coeff(constant), |acc, (c, x)| acc + coeff(c) * cell(x))
    };
    let below = |v: Fp| v.to_u64() < 1 << 16;
    // `rd`'s write is at `4·cycle + 3`, so its gap is `4·cycle + 2 − read_ts`.
    let cycle = 1u64 << 37;
    let admits = |gap: u64, c0: u64, c1: u64| {
        let cells = [
            (CYCLE, cycle),
            (frame(at, FIELD_READ_TS), 4 * cycle + 2 - gap),
            (gap_c0(at), c0),
            (gap_c1(at), c1),
        ];
        [&c0_range, &c1_range, &top, &lo]
            .iter()
            .all(|g| below(value(g, &cells)))
    };
    for gap in [
        0,
        1,
        (1 << 16) - 1,
        1 << 16,
        (1 << 32) - 1,
        1 << 32,
        (1 << 38) - 1,
    ] {
        let (c0, c1) = ((gap >> 16) & 0xffff, gap >> 32);
        assert!(admits(gap, c0, c1), "the gap {gap:#x}");
    }
    let gap = 1 << 38;
    for c1 in 0..1 << 6 {
        let c0 = ((gap - (c1 << 32)) >> 16).min(0xffff);
        assert!(!admits(gap, c0, c1), "2^38 as c1 = {c1}");
    }
    assert!(!admits(gap, 0, 1 << 6), "2^38 with c1 = 2^6");
}
