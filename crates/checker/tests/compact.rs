//! `ADD_SUB_LUI_AUIPC`'s compact form at `2^16` (`docs/spec/add-sub.md` §6)
//! against the prover's fill of a real trace, without a proof
//! (`docs/spec/circuits.md` §3).
//!
//! The guest is written here, word by word: every kind the compact table may
//! hold — `lui`, `addi`, `auipc`, `add`, `sub` and the system kind's `fence`
//! and exit — with both carries and both borrows, a negative immediate, a
//! write to `x0`, two compressed rows, and a counted loop, after which a
//! register written before it is read: a gap past `2^16`, whose chunk `c0`
//! is not 0. It is decoded with the family at its compact height, traced,
//! and its one shard filled by `prover::family_fill`. Then:
//!
//! - **the rules**: the registry's compact circuit keeps every rule both
//!   enforcement points hold it to, and each top gap chunk its copower
//!   pairing;
//! - **the fill is honest**: its setup columns are the decoded table, every
//!   gated tuple is a row of its table, and every live row, the two padding
//!   rows after them and the last row satisfy every gate and every lookup;
//! - **every written word is pinned**: each word a sampled row writes, one
//!   off, is refused by that row alone;
//! - **no constraint is dead**: over the sampled rows, single-cell edits of
//!   `±1` and `+2^32` make every row-local gate and every lookup refuse at
//!   least once — the compact form's own among them, `rd_lo_sign_zero`,
//!   `rd_lo_hi_range` and the sixteen gap obligations;
//! - **each twin breaks what it names**: the forgeries
//!   `tests/tamper.rs` proves over the driver each break exactly one
//!   constraint of their row, the one they are named for.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use checker::{
    check_laws, check_lookup_discharge, check_padding, check_padding_identity, violated_lookups,
    violated_relations, WitnessRow,
};
use constants::{challenge_slot, family, lookup_channel};
use constraints::lookup::{check_copowers, check_discharge};
use constraints::memory::{check_memory, frame, frame_queries, gap_c1, FIELD_MASK};
use constraints::{add_sub, family_circuit, CircuitArtifact, GateDef, PolyAddress};
use field::{Fp, Fp2};
use gkr::{eval_gate, gate_values, insert_lookup_challenges, virtual_at_row, ExternalChallenges};
use poly::MultilinearPoly;
use prover::Program;
use trace::{IoStreams, PhaseTiming, TraceArchive};

const FAM: u32 = family::ADD_SUB_LUI_AUIPC;
/// The compact form's one height.
const VARS: u32 = add_sub::COMPACT_TRACE_VARS;
const ROWS: usize = 1 << VARS;
const T32: u64 = 1 << 32;

fn f(v: u64) -> Fp {
    Fp::from_u64(v)
}

// ---------------------------------------------------------------------------
// The guest
// ---------------------------------------------------------------------------

fn lui(rd: u32, imm20: u32) -> u32 {
    (imm20 << 12) | (rd << 7) | 0x37
}
fn auipc(rd: u32, imm20: u32) -> u32 {
    (imm20 << 12) | (rd << 7) | 0x17
}
fn addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x13
}
fn add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (rs2 << 20) | (rs1 << 15) | (rd << 7) | 0x33
}
fn sub(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (0x20 << 25) | add(rd, rs1, rs2)
}
/// `bne rs1, rs2, offset`: `JUMP_BRANCH_SLT`'s, the loop's back edge.
fn bne(rs1: u32, rs2: u32, offset: i32) -> u32 {
    let imm = offset as u32;
    (((imm >> 12) & 1) << 31)
        | (((imm >> 5) & 0x3f) << 25)
        | (rs2 << 20)
        | (rs1 << 15)
        | (1 << 12)
        | (((imm >> 1) & 0xf) << 8)
        | (((imm >> 11) & 1) << 7)
        | 0x63
}
/// `fence iorw, iorw`.
const FENCE: u32 = 0x0ff0_000f;
const ECALL: u32 = 0x0000_0073;
/// `c.addi t5, 1` then `c.addi t5, −1`: two compressed rows in one word,
/// each falling through by 2.
const C_ADDI_PAIR: u32 = 0x1f7d_0f05;

const ZERO: u32 = 0;
const T0: u32 = 5;
const T1: u32 = 6;
const T2: u32 = 7;
const S0: u32 = 8;
const S1: u32 = 9;
const A0: u32 = 10;
const A1: u32 = 11;
const A7: u32 = 17;
const T3: u32 = 28;
const T4: u32 = 29;
const T6: u32 = 31;

/// The loop's count, `lui a1, 3`: 12,288 rows of each of its two
/// instructions, so a read after it of a register written before it is about
/// `4·2^15` timestamps on.
const LOOPS: usize = 3 << 12;

/// The guest's words from `0x10000`, every instruction but the loop's `bne`
/// one of the family's.
fn guest() -> Vec<u32> {
    vec![
        lui(T0, 0x80000),   // t0 = 0xffff_ffff_8000_0000: a negative immediate
        addi(T1, T0, -1),   // both carries
        add(T2, T0, T0),    // both carries
        sub(S0, T1, T0),    // −1: both borrows
        auipc(S1, 0x12345), // s1 = 0x1_2355_5010
        addi(ZERO, T0, 5),  // a write to x0, which the x0 rule masks
        FENCE,
        add(T3, ZERO, ZERO),
        sub(T4, ZERO, T1),
        C_ADDI_PAIR,
        lui(A1, 3),
        addi(T6, T6, 1), // the loop: t6 counts to a1
        bne(T6, A1, -4),
        add(T3, S1, ZERO), // s1, t3 and x0, each last touched before the loop
        addi(A7, ZERO, 93),
        addi(A0, ZERO, 7),
        ECALL, // exit 7
    ]
}

/// The family's rows: the twelve before the loop, its `addi`s, the four
/// after it.
const LIVE: usize = 12 + LOOPS + 4;

/// A static RV64 executable holding `words` at `0x10000`, its one segment
/// readable and executable.
fn elf_of(words: &[u32]) -> Vec<u8> {
    let text: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for half in [2u16, 243] {
        out.extend_from_slice(&half.to_le_bytes()); // e_type ET_EXEC, e_machine RISC-V
    }
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version
    for word in [0x1_0000u64, 64, 0] {
        out.extend_from_slice(&word.to_le_bytes()); // entry, phoff, shoff
    }
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags
    for half in [64u16, 56, 1, 64, 0, 0] {
        out.extend_from_slice(&half.to_le_bytes()); // ehsize, phentsize, phnum, ...
    }
    let len = text.len() as u64;
    out.extend_from_slice(&1u32.to_le_bytes()); // one PT_LOAD
    out.extend_from_slice(&5u32.to_le_bytes()); // R|X
    for word in [120u64, 0x1_0000, 0x1_0000, len, len, 4] {
        out.extend_from_slice(&word.to_le_bytes()); // offset, vaddr, paddr, sizes, align
    }
    out.extend_from_slice(&text);
    out
}

/// The guest decoded with every family at `2^16`, the family's compact
/// height, traced to its exit into an archive.
fn traced() -> (Program, TraceArchive) {
    let image = loader::load_elf(&elf_of(&guest())).expect("the guest loads");
    let mut params = program::ProgramParams::defaults();
    params.heights.fill(1 << VARS);
    let (tables, config) =
        program::decode_program(&image, &params).expect("it decodes at the compact height");
    assert_eq!(config.height(FAM), Some(family::ADD_SUB_COMPACT_HEIGHT));
    let io = emulator::GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    };
    let (traces, log, profile, execution) =
        emulator::trace_run(&image, &io, &tables, &config).expect("the guest runs");
    assert_eq!(execution.exit_code, 7);
    let streams = IoStreams {
        input: execution.io.input,
        output: execution.io.output,
    };
    let archive = TraceArchive::from_execution(
        traces,
        log,
        profile,
        streams,
        Vec::new(),
        PhaseTiming { wall_nanos: 0 },
    );
    (
        Program {
            image,
            tables,
            config,
        },
        archive,
    )
}

// ---------------------------------------------------------------------------
// The shard
// ---------------------------------------------------------------------------

/// The family's filled shard 0 at `2^16`, with what a row needs to be judged
/// alone.
struct Shard {
    a: CircuitArtifact,
    /// The committed columns in layout order.
    columns: Vec<MultilinearPoly>,
    index: BTreeMap<PolyAddress, usize>,
    /// Each table channel's rows, as gated tuples: the decoder's.
    tables: BTreeMap<u32, HashSet<Vec<u64>>>,
    ch: ExternalChallenges,
    live: usize,
}

impl Shard {
    /// The compact form's fill of `archive`'s one shard, its setup columns
    /// held to the decoded table, and every channel's multiplicities counted
    /// over it.
    fn new(program: &Program, archive: &TraceArchive) -> Shard {
        let circuit = family_circuit(FAM, VARS).expect("the compact form");
        let fill = prover::family_fill(FAM).expect("the family's fill");
        let source = prover::ShardSource::archived(program, archive, FAM, 0, ROWS as u32, 0)
            .expect("the shard's rows");
        let filled = fill(&source).expect("the fill");
        let counts = trace::build_multiplicities(&circuit.artifact, &filled, &circuit.channels)
            .unwrap_or_else(|e| panic!("the compact form: {e}"));
        let n = filled.len() + counts.len();
        let mut filled: BTreeMap<PolyAddress, MultilinearPoly> =
            filled.into_iter().chain(counts).collect();
        assert_eq!(n, filled.len(), "the fill writes each column once");
        let a = circuit.artifact;
        assert_eq!(
            filled.len(),
            a.committed().len(),
            "one column per committed address"
        );
        let table = program.tables.family(FAM).expect("the family's table");
        assert_eq!(
            a.setup.len(),
            table.columns.len(),
            "the setup columns are the decoded table alone: no generic table"
        );
        for j in 0..a.setup.len() {
            let (got, want) = (&filled[&PolyAddress::Setup(j as u32)], table.column_poly(j));
            assert!(
                (0..ROWS).all(|i| got.get(i) == want.get(i)),
                "S[{j}] is not its table"
            );
        }
        let columns: Vec<MultilinearPoly> = a
            .committed()
            .iter()
            .map(|x| {
                filled
                    .remove(x)
                    .unwrap_or_else(|| panic!("the fill has no {x}"))
            })
            .collect();
        let index: BTreeMap<PolyAddress, usize> = a
            .committed()
            .into_iter()
            .enumerate()
            .map(|(i, x)| (x, i))
            .collect();
        let mut tables = BTreeMap::new();
        for spec in circuit
            .channels
            .iter()
            .filter(|s| !lookup_channel::IS_RANGE[s.channel as usize])
        {
            let at: Vec<&MultilinearPoly> = spec.table.iter().map(|x| &columns[index[x]]).collect();
            let rows = (0..ROWS).map(|r| at.iter().map(|c| c.get_base(r).to_u64()).collect());
            tables.insert(spec.channel, rows.collect::<HashSet<Vec<u64>>>());
        }
        let mut ch = ExternalChallenges::new();
        for (slot, v) in [
            (challenge_slot::MEM_GAMMA, 11),
            (challenge_slot::MEM_ALPHA_ADDR, 13),
            (challenge_slot::MEM_ALPHA_TS, 17),
            (challenge_slot::MEM_ALPHA_VAL, 19),
            (challenge_slot::MEM_ALPHA_HI, 23),
        ] {
            ch.insert(slot, f(v).into());
        }
        insert_lookup_challenges(&mut ch, f(29).into(), f(31).into(), &a);
        let live = archive
            .family_traces()
            .family(FAM)
            .expect("the family's buffer")
            .len();
        Shard {
            a,
            columns,
            index,
            tables,
            ch,
            live,
        }
    }

    fn row(&self, r: usize) -> Vec<Fp> {
        self.columns.iter().map(|c| c.get_base(r)).collect()
    }

    /// The layout position of the column `name`.
    fn at(&self, name: &str) -> usize {
        let x = self
            .a
            .column(name)
            .unwrap_or_else(|| panic!("no column `{name}`"));
        self.index[&x]
    }

    fn value(&self, g: &GateDef, row: &[Fp], r: usize) -> Fp2 {
        let operands: Vec<Fp2> = g
            .operands()
            .iter()
            .map(|x| match x {
                PolyAddress::Virtual(k) => virtual_at_row(*k, r).into(),
                x => row[self.index[x]].into(),
            })
            .collect();
        eval_gate(g, &operands, &self.ch)
    }

    /// Every row-local relation, range obligation and table lookup `row`
    /// breaks at `r`, its scratch computed from it.
    fn refused(&self, row: &[Fp], r: usize) -> Vec<String> {
        let a = &self.a;
        let virtuals: Vec<Fp2> = a
            .virtuals
            .iter()
            .map(|(k, _)| virtual_at_row(*k, r).into())
            .collect();
        let mut scratch = vec![Fp2::ZERO; a.scratch.len()];
        let mut lower: Vec<Fp2> = row.iter().map(|v| (*v).into()).collect();
        for k in (0..a.depth()).take_while(|k| !a.layers[*k].halving) {
            let v: &[Fp2] = if k == 0 { &virtuals } else { &[] };
            let values = gate_values(a, k, &lower, &[], v, &self.ch);
            let produced = values[..a.layers[k].producing.len()].to_vec();
            for (j, value) in produced.iter().enumerate() {
                let address = PolyAddress::Inner {
                    layer: k as u32 + 1,
                    offset: j as u32,
                };
                let slot = a.scratch.iter().position(|s| s.address == address);
                scratch[slot.expect("every inner column has a scratch slot")] = *value;
            }
            lower = produced;
        }
        let w = WitnessRow {
            committed: row.to_vec(),
            row: r,
            scratch,
        };
        let mut out = violated_relations(a, &w, &self.ch);
        out.extend(violated_lookups(a, &w));
        // A table channel's tuple, gated as `docs/spec/lookup.md` §4 gates it.
        for l in &a.lookups {
            let Some(table) = self.tables.get(&l.channel) else {
                continue;
            };
            let s = row[self.index[&l.selector]];
            let key: Vec<u64> = l
                .tuple
                .iter()
                .map(|g| {
                    let raw = self.value(g, row, r).c0;
                    match l.channel {
                        lookup_channel::DECODER => s * (raw + Fp::ONE) - Fp::ONE,
                        _ => s * raw,
                    }
                    .to_u64()
                })
                .collect();
            if !table.contains(&key) {
                out.push(l.name.clone());
            }
        }
        out
    }

    /// The row-local enforcing relations and every lookup, by name: what the
    /// edits of a dead-constraint search must make refuse.
    fn constraints(&self) -> BTreeSet<String> {
        let a = &self.a;
        let gates = (0..a.depth())
            .take_while(|k| !a.layers[*k].halving)
            .flat_map(|k| &a.layers[k].enforcing)
            .map(|e| a.relations[e.relation as usize].name.clone());
        gates
            .chain(a.lookups.iter().map(|l| l.name.clone()))
            .collect()
    }

    /// The kind column set on live row `row`.
    fn kind(&self, row: &[Fp]) -> String {
        let names = self.a.witness.iter().filter(|n| n.starts_with("kind_"));
        let set: Vec<&String> = names.filter(|n| row[self.at(n)] == Fp::ONE).collect();
        assert_eq!(set.len(), 1, "a live row has one kind");
        set[0].clone()
    }
}

// ---------------------------------------------------------------------------
// The tests
// ---------------------------------------------------------------------------

/// The registry's compact form round-trips through its wire form and keeps
/// every rule both enforcement points hold it to — the laws, the padding
/// contract and its product-tree clause, the memory rules and the discharge
/// rule — by `constraints` and, sharing no code, by this crate; and each
/// query's top gap chunk is paired with its direct bound under its mask.
#[test]
fn the_compact_form_keeps_every_rule() {
    let c = family_circuit(FAM, VARS).expect("the compact form");
    let a = &c.artifact;
    assert_eq!(CircuitArtifact::from_bytes(&a.to_bytes()).as_ref(), Ok(a));
    assert_eq!(a.validate(), Ok(()));
    assert_eq!(check_memory(a), Ok(()));
    assert_eq!(check_discharge(a, &c.channels), Ok(()));
    assert_eq!(check_laws(a), Ok(()));
    assert_eq!(check_padding(a), Ok(()));
    assert_eq!(check_padding_identity(a), Ok(()));
    assert_eq!(check_lookup_discharge(a, &c.channels), Ok(()));
    assert!(a.padding.zero_row_valid);
    let scaled: Vec<(PolyAddress, PolyAddress)> = (0..frame_queries(FAM).len())
        .map(|at| (gap_c1(at), frame(at, FIELD_MASK)))
        .collect();
    assert_eq!(check_copowers(a, &scaled), Ok(()));
    for vars in [17, 18] {
        assert!(family_circuit(FAM, vars).is_none(), "2^{vars}");
    }
}

/// The module header's suite over the guest: the fill is honest on every
/// row, every kind of the compact table runs and no W kind, `rd_lo_sign` is 0
/// throughout, some gap has a chunk `c0` of 1, every written word is pinned,
/// and no constraint is dead.
#[test]
fn every_compact_row_holds_and_every_constraint_bites() {
    let (program, archive) = traced();
    let s = Shard::new(&program, &archive);
    assert_eq!(s.live, LIVE, "the guest's rows of the family");
    for r in (0..s.live + 2).chain([ROWS - 1]) {
        let broken = s.refused(&s.row(r), r);
        assert!(broken.is_empty(), "row {r} breaks {broken:?}");
    }

    let kinds: BTreeSet<String> = (0..s.live).map(|r| s.kind(&s.row(r))).collect();
    let expected: BTreeSet<String> = ["system", "addi", "auipc", "add", "sub", "lui"]
        .map(|k| format!("kind_{k}"))
        .into();
    assert_eq!(
        kinds, expected,
        "every kind of the compact table, no W kind"
    );
    let sign = s.at("rd_lo_sign");
    assert!((0..ROWS).all(|r| s.columns[sign].get_base(r) == Fp::ZERO));
    let chunks = ["pc", "rs1", "rs2", "rd"].map(|q| s.at(&format!("{q}_gap_c0")));
    let c0: BTreeSet<u64> = (0..s.live)
        .flat_map(|r| chunks.map(|c| s.columns[c].get_base(r).to_u64()))
        .collect();
    assert_eq!(
        c0,
        BTreeSet::from([0, 1]),
        "the gaps after the loop pass 2^16"
    );

    // The rows before the loop, its first, the four after it, and the first
    // padding row.
    let samples: Vec<usize> = (0..13).chain(s.live - 4..=s.live).collect();
    let names: Vec<&String> = s.a.memory.iter().chain(&s.a.witness).collect();
    let mut refusing = BTreeSet::new();
    for r in samples {
        let honest = s.row(r);
        let edited = |i: usize, by: Fp| {
            let mut row = honest.clone();
            row[i] += by;
            s.refused(&row, r)
        };
        if r < s.live {
            for q in names
                .iter()
                .filter(|n| n.ends_with("_write_value") || n.ends_with("_write_hi"))
            {
                let query = q.split('_').next().expect("a query name");
                if honest[s.at(&format!("{query}_mask"))] == Fp::ONE {
                    let what = format!("row {r} ({}): {q} one off", s.kind(&honest));
                    assert!(!edited(s.at(q), Fp::ONE).is_empty(), "{what} is accepted");
                }
            }
        }
        for n in names.iter().filter(|n| !n.starts_with("mult_")) {
            for by in [Fp::ONE, -Fp::ONE, f(T32)] {
                refusing.extend(edited(s.at(n), by));
            }
        }
    }
    let every = s.constraints();
    let own =
        ["rd_lo_sign_zero", "rd_lo_hi_range"]
            .into_iter()
            .map(String::from)
            .chain(["pc", "rs1", "rs2", "rd"].into_iter().flat_map(|q| {
                ["gap_c0", "gap_c1", "gap_top", "gap_lo"].map(|o| format!("{o}_{q}"))
            }));
    for name in own {
        assert!(every.contains(&name), "the compact form has {name}");
    }
    let dead: Vec<&String> = every.difference(&refusing).collect();
    assert!(dead.is_empty(), "no single-cell edit makes {dead:?} refuse");
}

/// The compact form's twins, row by row. Each forgery `tests/tamper.rs`
/// proves over the driver breaks exactly one constraint of its row, the one
/// it is named for, and nothing else on the row. So the
/// `Lookup { RANGE16 }` the harness reports for the first two is that
/// obligation's.
///
/// - **A gap chunk moved** by one, `c0` or `c1`, on each live query of the
///   rows the suite samples, breaks `gap_lo_<q>` alone. The chunk is still a
///   halfword and `2^10·c1` still below `2^16`, but the remainder
///   `4·cycle + δ − read_ts − 2^16·c0 − 2^32·c1` is not a halfword.
/// - **`rd_lo_h16` out of range**: the halfword moved by `2^−16` breaks
///   `rd_lo_hi_range` alone. `sel − 2^16·rd_lo_h16` is then `sel`'s low
///   halfword plus or minus one, and the edit takes the sign that keeps it a
///   halfword.
/// - **`rd_lo_sign = 1`** breaks `rd_lo_sign_zero` alone. `w_extend` reads the
///   sign only on a `W` row, and the table has none.
///
/// On a padding row every mask is 0, so the gap and halfword edits break
/// nothing. The sign edit still breaks its gate, which no mask gates.
#[test]
fn each_compact_twin_breaks_exactly_the_constraint_it_names() {
    let (program, archive) = traced();
    let s = Shard::new(&program, &archive);
    let below = f(1 << 16).inverse().expect("2^16 is a unit");
    let set = |row: &[Fp], r: usize, name: &str, value: Fp| {
        let mut row = row.to_vec();
        row[s.at(name)] = value;
        s.refused(&row, r)
    };
    let queries = ["pc", "rs1", "rs2", "rd"];
    let mut chunks = 0;
    // The rows before the loop, its first, and the four after it.
    for r in (0..13).chain(s.live - 4..s.live) {
        let honest = s.row(r);
        let what = format!("row {r} ({})", s.kind(&honest));
        for q in queries {
            if honest[s.at(&format!("{q}_mask"))] != Fp::ONE {
                continue;
            }
            for chunk in ["c0", "c1"] {
                let name = format!("{q}_gap_{chunk}");
                let moved = honest[s.at(&name)] + Fp::ONE;
                assert_eq!(
                    set(&honest, r, &name, moved),
                    [format!("gap_lo_{q}")],
                    "{what}: {name} moved by one"
                );
                chunks += 1;
            }
        }
        // `2^−16` lower makes `sel − 2^16·rd_lo_h16` one more, `2^−16`
        // higher one less.
        let h = honest[s.at("rd_lo_h16")];
        let off = match honest[s.at("rd_selected")].to_u64() & 0xffff {
            0xffff => h + below,
            _ => h - below,
        };
        assert_eq!(
            set(&honest, r, "rd_lo_h16", off),
            ["rd_lo_hi_range"],
            "{what}: rd_lo_h16 out of range"
        );
        assert_eq!(
            set(&honest, r, "rd_lo_sign", Fp::ONE),
            ["rd_lo_sign_zero"],
            "{what}: rd_lo_sign set"
        );
    }
    assert!(chunks >= 2 * 17, "every sampled row's pc query is live");

    let r = s.live;
    let padding = s.row(r);
    for q in queries {
        assert_eq!(padding[s.at(&format!("{q}_mask"))], Fp::ZERO);
        for chunk in ["c0", "c1"] {
            let name = format!("{q}_gap_{chunk}");
            let broken = set(&padding, r, &name, f(5));
            assert!(
                broken.is_empty(),
                "padding row {r}: {name} breaks {broken:?}"
            );
        }
    }
    let broken = set(&padding, r, "rd_lo_h16", -below);
    assert!(
        broken.is_empty(),
        "padding row {r}: rd_lo_h16 breaks {broken:?}"
    );
    assert_eq!(
        set(&padding, r, "rd_lo_sign", Fp::ONE),
        ["rd_lo_sign_zero"],
        "padding row {r}: rd_lo_sign set"
    );
}
