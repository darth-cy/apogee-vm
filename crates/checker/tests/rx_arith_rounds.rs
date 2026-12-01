//! `RX_ARITH` and `RX_ROUNDS` (`docs/spec/rx.md` §5.3, §5.5) over entries
//! written by hand as the executor records them (§7), without the emulator
//! or a proof, as `tests/mpt.rs` holds `MPT_ROOT`'s circuits:
//!
//! - **the circuits** keep every rule at every menu height from `2^16`, and
//!   have none below it;
//! - **the arithmetic**: one call of nineteen ops, every kind once, operands
//!   at offsets, `READ`'s index and the ports among them, filled by
//!   `prover::family_fill`. Every row and the padding after them holds every
//!   gate and range obligation; `RANGE16`, `DECODER` and `RX_VALUE` each sum to
//!   0; the controls chain from the frame row's start to its end and the
//!   ports are the lanes the ops they pair with would write and read; every
//!   gate and lookup bites on some one-cell edit; and an entry its op does not
//!   give is refused by the fill;
//! - **the rounds**: an `RX_IO` op's permutation and a `CHECK`'s. Every row
//!   holds; boundary 1 to the output balances against `u` sent and `P(Y)`
//!   read, all eight pairs or pairs 0 and 1, and with `narrow` the other way
//!   does not, though every row still holds; every gate and lookup bites.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use checker::{
    channel_sums, check_laws, check_lookup_discharge, check_padding, check_padding_identity,
    violated_lookups, violated_relations, ChannelSum, WitnessRow,
};
use constants::{address_space, challenge_slot, ecall, family, guest_memory, lookup_channel};
use constraints::lookup::{check_discharge, ChannelSpec};
use constraints::memory::check_memory;
use constraints::rx::K;
use constraints::{family_circuit, CircuitArtifact, PolyAddress};
use field::{Fp, Fp2};
use gkr::{
    eval_gate, gate_values, insert_lookup_challenges, virtual_at_row, BaseLayer, ExternalChallenges,
};
use loader::{ProgramImage, RxRecord, Segment, Slot};
use poly::MultilinearPoly;
use program::rx::{ArithCarry, ArithKind, RoundsCarry};
use prover::{Program, ShardRows, ShardSource};
use trace::{DelegationTrace, FrameSlice};

const HEIGHT: u32 = 1 << 16;
/// The call's cycle, its every tuple's address.
const CALL: u64 = 0x5_4321;
/// The call's data pointer, which every control carries.
const DP: u64 = guest_memory::RAM_ORIGIN as u64 + 0x4000;
/// An earlier program's two ops, never run, come first: the call's op 0 is
/// rpc 2.
const RPC0: u64 = 2;
/// The lane `IN1` reads, which op 1 would squeeze at `K + 272`, and the
/// lanes `IN2` reads, which op 2 would write to its lane slots 4 and 5.
const Q: u64 = 0xdead_beef_0000_0001;
const Q2: [u64; 2] = [77, 0xffff_ffff_0000_0000];
/// The ops whose permutations `RX_ROUNDS` proves: an `RX_IO` op's, whose next
/// op reads all eight pairs, and a `CHECK`'s past `2^16` ops, which reads
/// pairs 0 and 1.
const WIDE: u64 = 3;
const NARROW: u64 = 70_000;

fn f(v: u64) -> Fp {
    Fp::from_u64(v)
}

/// `−v` as a canonical field element: an offset to a later op's slot.
fn neg(v: u64) -> u64 {
    (-f(v)).to_u64()
}

fn fp2(c0: u64, c1: u64) -> Fp2 {
    Fp2 {
        c0: f(c0),
        c1: f(c1),
    }
}

fn pair(v: Fp2) -> [u64; 2] {
    [v.c0.to_u64(), v.c1.to_u64()]
}

// ---------------------------------------------------------------------------
// The call
// ---------------------------------------------------------------------------

/// One op of the call: its kind, its operands' distances in ops (0 the op's
/// own value), its constants, and an `IN` op's lanes.
#[derive(Clone, Copy)]
struct Op {
    kind: ArithKind,
    back: [u64; 3],
    k0: u64,
    k1: u64,
    lanes: [u64; 2],
}

fn op(kind: ArithKind, back: [u64; 3], k0: u64, k1: u64) -> Op {
    Op {
        kind,
        back,
        k0,
        k1,
        lanes: [0, 0],
    }
}

/// Nineteen ops, every kind once (`docs/spec/rx.md` §2.2), each port a slot
/// of another op: `IN1` at op 15 reads op 1's squeeze slot `K + 272`, `IN2`
/// at op 16 op 2's lane slots `2K + 12` and `2K + 13`, `OUT1` at op 17
/// writes op 20's lane slot `20K + 8` and `OUT2` at op 18 op 21's `21K + 14`
/// and `21K + 15`.
fn ops() -> Vec<Op> {
    use ArithKind::*;
    let ops = vec![
        op(Const, [0; 3], 5, 7),                // 0  (5, 7)
        op(Const, [0; 3], 3, 0),                // 1  (3, 0)
        op(Add, [2, 1, 0], 0, 0),               // 2  v0 + v1 = (8, 7)
        op(Sub, [1, 2, 0], 0, 0),               // 3  v2 − v1 = (5, 7)
        op(Mul, [4, 2, 0], 0, 0),               // 4  v0·v2
        op(MulAdd, [5, 4, 1], 0, 0),            // 5  v0·v1 + v4
        op(Inv, [6, 0, 0], 0, 0),               // 6  1/v0, b its own value
        op(AssertEq, [4, 7, 0], 0, 0),          // 7  v3 = v0
        op(Sub, [8, 5, 0], 0, 0),               // 8  v0 − v3 = 0
        op(AssertZero, [1, 0, 0], 0, 0),        // 9  v8 = 0
        op(Const, [0; 3], 0x1_2345_6789, 0),    // 10 a base value past 2^32
        op(Split, [1, 0, 0], 1 << 20, 1 << 12), // 11 v10 >> 20, s = 20
        op(Range, [1, 0, 0], 0, 1 << 16),       // 12 v11 below 2^16
        op(Const, [0; 3], 2, 0),                // 13 an index
        op(Read, [1, 14, 0], 3, 0),             // 14 value 2 of ops 0..3: v2
        Op {
            lanes: [Q, 0],
            ..op(In1, [0; 3], 15 * K - (K + 272), 0) // 15
        },
        Op {
            lanes: Q2,
            ..op(In2, [0; 3], 16 * K - (2 * K + 12), 0) // 16
        },
        op(Out1, [16, 0, 0], neg(20 * K + 8 - 17 * K), 0), // 17 v1
        op(Out2, [18, 0, 0], neg(21 * K + 14 - 18 * K), 0), // 18 v0
    ];
    for kind in ArithKind::ALL {
        assert!(
            ops.iter().any(|o| o.kind == kind),
            "{kind:?} is among the ops"
        );
    }
    ops
}

/// Each op's `(a, b, c, o)`, as `docs/spec/rx.md` §2.2 defines them: an
/// operand at distance 0 is the op's own value.
fn values(ops: &[Op]) -> Vec<[Fp2; 4]> {
    use ArithKind::*;
    let mut out: Vec<[Fp2; 4]> = Vec::new();
    for (i, op) in ops.iter().enumerate() {
        let at = |j: usize, extra: u64| {
            (op.back[j] > 0).then(|| out[(i as u64 - op.back[j] + extra) as usize][3])
        };
        let a = at(0, 0);
        let idx = match op.kind {
            Read => a.expect("READ's index").c0.to_u64(),
            _ => 0,
        };
        let (b, c) = (at(1, idx), at(2, 0));
        let o = match op.kind {
            Const => fp2(op.k0, op.k1),
            Add => a.unwrap() + b.unwrap(),
            Sub => a.unwrap() - b.unwrap(),
            Mul => a.unwrap() * b.unwrap(),
            MulAdd => a.unwrap() * b.unwrap() + c.unwrap(),
            Inv => a.unwrap().inverse().expect("a nonzero value"),
            AssertEq | AssertZero | Range | Out1 | Out2 => a.unwrap(),
            Split => fp2(a.unwrap().c0.to_u64() >> op.k0.trailing_zeros(), 0),
            Read => b.unwrap(),
            In1 | In2 => fp2(op.lanes[0], op.lanes[1]),
        };
        out.push([a.unwrap_or(o), b.unwrap_or(o), c.unwrap_or(o), o]);
    }
    out
}

fn record(op: &Op) -> RxRecord {
    [
        family::RX_ARITH as u64,
        op.kind.mask(),
        K * op.back[0],
        K * op.back[1],
        K * op.back[2],
        op.k0,
        op.k1,
    ]
}

/// A program declaring `RX_RUN`, `exit(0)`, whose section holds an earlier
/// program of two `CONST`s and then the call's ops.
///
/// Its tables and config are derived from the image without the section:
/// `program::rx_check` holds a program to rules (`docs/spec/rx.md` §3.3) a
/// call of `RX_ARITH` ops alone cannot keep, its ports pairing with ops of
/// `RX_IO`, and the fills read the image's programs alone.
fn program(ops: &[Op]) -> Program {
    let (a0, a7) = (10, 17);
    let addi = |rd: u32, rs1: u32, imm: u32| imm << 20 | rs1 << 15 | rd << 7 | 0x13;
    let code = [addi(a7, 0, ecall::EXIT), addi(a0, 0, 0), 0x73];
    let code_at = guest_memory::RAM_ORIGIN;
    let earlier: Vec<RxRecord> = [ArithKind::Const; 2]
        .iter()
        .enumerate()
        .map(|(j, k)| record(&op(*k, [0; 3], 1 + j as u64, 1)))
        .collect();
    let image = ProgramImage {
        entry: code_at,
        segments: vec![Segment {
            vaddr: code_at,
            mem_len: 4 * code.len() as u32,
            bytes: code.iter().flat_map(|w| w.to_le_bytes()).collect(),
        }],
        slot_base: code_at,
        slots: code
            .iter()
            .flat_map(|&word| {
                let first = Slot::Instruction {
                    word,
                    compressed: false,
                };
                [first, Slot::MidInstruction]
            })
            .collect(),
        delegations: Vec::new(),
        rx: Vec::new(),
    };
    let params = program::ProgramParams::defaults();
    let (tables, config) = program::decode_program(&image, &params).expect("it decodes");
    Program {
        image: ProgramImage {
            delegations: vec![ecall::RX_RUN],
            rx: vec![earlier, ops.iter().map(record).collect()],
            ..image
        },
        tables,
        config,
    }
}

/// The call's `RX_ARITH` entries, as `delegation::Per::RxOp` says the
/// executor records them: no words, and an `ArithCarry` each.
fn arith_entries(ops: &[Op]) -> DelegationTrace {
    let mut t = DelegationTrace::new(family::RX_ARITH, HEIGHT, 0);
    for (i, [a, b, c, o]) in values(ops).into_iter().enumerate() {
        let carry = ArithCarry {
            i: i as u64,
            rpc: RPC0 + i as u64,
            dp: DP,
            a: pair(a),
            b: pair(b),
            c: pair(c),
            o: pair(o),
        };
        t.push(CALL, 0, &[], &carry.to_carry());
    }
    t
}

/// A permutation's input `Y`, sixteen arbitrary lanes.
fn input(seed: u64) -> [Fp; 16] {
    std::array::from_fn(|j| f((seed << 32 | j as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
}

/// The two permutations, `(i, narrow, Y)`, and their `RX_ROUNDS` entries,
/// `u = M_E·Y` carried, `narrow` the other way where `flip`.
fn rounds_entries(flip: bool) -> (DelegationTrace, [(u64, bool, [Fp; 16]); 2]) {
    let perms = [(WIDE, false, input(1)), (NARROW, true, input(2))];
    let mut t = DelegationTrace::new(family::RX_ROUNDS, HEIGHT, 0);
    for (i, narrow, y) in perms {
        let mut u = y;
        transcript::external(&mut u);
        let carry = RoundsCarry {
            i,
            narrow: narrow != flip,
            u: u.map(|x| x.to_u64()),
        };
        t.push(CALL, 0, &[], &carry.to_carry());
    }
    (t, perms)
}

// ---------------------------------------------------------------------------
// A filled shard
// ---------------------------------------------------------------------------

/// One family's filled shard 0, with what a row needs to be judged alone and
/// the channels summed.
struct Shard {
    fam: u32,
    a: CircuitArtifact,
    specs: Vec<ChannelSpec>,
    by: BTreeMap<PolyAddress, MultilinearPoly>,
    committed: Vec<PolyAddress>,
    index: BTreeMap<PolyAddress, usize>,
    tables: BTreeMap<u32, HashSet<Vec<u64>>>,
    ch: ExternalChallenges,
    live: usize,
}

fn source<'a>(program: &'a Program, buffer: &'a DelegationTrace) -> ShardSource<'a> {
    ShardSource {
        program,
        input: &[],
        advice: &[],
        rows: ShardRows::Invocations(FrameSlice::shard(buffer, 0, HEIGHT as usize)),
        index: 0,
        height: HEIGHT as usize,
        window: 0,
    }
}

/// What the fill says of `buffer`, which it must refuse.
fn refusal(program: &Program, buffer: &DelegationTrace) -> String {
    let fill = prover::family_fill(buffer.family).expect("its fill");
    match fill(&source(program, buffer)) {
        Ok(_) => panic!("the fill accepts it"),
        Err(e) => e,
    }
}

impl Shard {
    /// `buffer`'s family filled, multiplicities counted.
    fn new(program: &Program, buffer: &DelegationTrace) -> Shard {
        let fam = buffer.family;
        let circuit = family_circuit(fam, HEIGHT.trailing_zeros()).expect("its circuit");
        let fill = prover::family_fill(fam).expect("its fill");
        let mut columns =
            fill(&source(program, buffer)).unwrap_or_else(|e| panic!("family {fam}: {e}"));
        let counts = trace::build_multiplicities(&circuit.artifact, &columns, &circuit.channels)
            .unwrap_or_else(|e| panic!("family {fam}: {e}"));
        columns.extend(counts);
        let a = circuit.artifact;
        let by: BTreeMap<PolyAddress, MultilinearPoly> = columns.into_iter().collect();
        let committed = a.committed();
        for x in &committed {
            assert!(by.contains_key(x), "the fill has no {x}");
        }
        let index: BTreeMap<PolyAddress, usize> =
            committed.iter().enumerate().map(|(i, x)| (*x, i)).collect();
        // Each table channel's rows, as a row's lookup must find its tuple.
        let mut tables = BTreeMap::new();
        for spec in circuit
            .channels
            .iter()
            .filter(|s| !lookup_channel::IS_RANGE[s.channel as usize])
        {
            let set = (0..HEIGHT as usize).map(|r| {
                let row: Vec<u64> = spec
                    .table
                    .iter()
                    .map(|x| by[x].get_base(r).to_u64())
                    .collect();
                row
            });
            tables.insert(spec.channel, set.collect::<HashSet<Vec<u64>>>());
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
        insert_lookup_challenges(
            &mut ch,
            fp2(0x9e37_79b9_7f4a_7c15, 7),
            fp2(0xbf58_476d_1ce4_e5b9, 11),
            &a,
        );
        Shard {
            fam,
            a,
            specs: circuit.channels,
            by,
            committed,
            index,
            tables,
            ch,
            live: buffer.rows() as usize,
        }
    }

    fn row(&self, r: usize) -> Vec<Fp> {
        self.committed
            .iter()
            .map(|x| self.by[x].get_base(r))
            .collect()
    }

    fn at(&self, name: &str) -> usize {
        self.index[&self
            .a
            .column(name)
            .unwrap_or_else(|| panic!("no column `{name}`"))]
    }

    /// Every row-local relation, range obligation and table lookup `row`
    /// breaks at `r`, its scratch computed from it: a table lookup against the
    /// honest shard's table.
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
        for l in &a.lookups {
            let Some(table) = self.tables.get(&l.channel) else {
                continue;
            };
            let s = row[self.index[&l.selector]];
            let key: Vec<u64> = l
                .tuple
                .iter()
                .map(|g| {
                    let operands: Vec<Fp2> = g
                        .operands()
                        .iter()
                        .map(|x| row[self.index[x]].into())
                        .collect();
                    let raw = eval_gate(g, &operands, &self.ch).c0;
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

    /// The row-local enforcing relations and every lookup, by name.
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

    /// Every channel's sum over the shard.
    fn sums(&self) -> Vec<ChannelSum> {
        let base = BaseLayer::new(self.by.clone().into_iter().collect());
        channel_sums(&self.a, &base, &self.specs, &self.ch).unwrap_or_else(|e| panic!("{e}"))
    }

    /// `row`'s live memory leaves, decoded from the circuit's own gates: each
    /// with its side, a write or a read, and its tuple `(space, addr, ts, val,
    /// hi)`. A leaf is `1 + mask·(γ − 1 + space + Σ α·part)`, so with `γ = 1`
    /// and one `α` at 1 it gives its space and that part.
    fn leaves(&self, row: &[Fp]) -> Vec<(bool, [u64; 5])> {
        let slots = [
            challenge_slot::MEM_GAMMA,
            challenge_slot::MEM_ALPHA_ADDR,
            challenge_slot::MEM_ALPHA_TS,
            challenge_slot::MEM_ALPHA_VAL,
            challenge_slot::MEM_ALPHA_HI,
        ];
        let probes: Vec<ExternalChallenges> = (0..5)
            .map(|p| {
                let mut ch = ExternalChallenges::new();
                for (i, slot) in slots.iter().enumerate() {
                    ch.insert(*slot, f((i == 0 || i == p) as u64).into());
                }
                ch
            })
            .collect();
        let mut out = Vec::new();
        for e in &self.a.layers[0].producing {
            let relation = &self.a.relations[e.relation as usize].name;
            let Some(name) = relation.strip_prefix("define_") else {
                continue;
            };
            let write = name.starts_with("write_");
            if !write && !name.starts_with("read_") {
                continue;
            }
            let operands: Vec<Fp2> = e
                .gate
                .operands()
                .iter()
                .map(|x| row[self.index[x]].into())
                .collect();
            let v: Vec<Fp> = probes
                .iter()
                .map(|ch| eval_gate(&e.gate, &operands, ch).c0 - Fp::ONE)
                .collect();
            if v[0] == Fp::ZERO {
                continue;
            }
            out.push((
                write,
                std::array::from_fn(|i| match i {
                    0 => v[0].to_u64(),
                    _ => (v[i] - v[0]).to_u64(),
                }),
            ));
        }
        out
    }

    /// The tuples every live row reads and writes.
    fn tuples(&self) -> (Vec<[u64; 5]>, Vec<[u64; 5]>) {
        let (mut reads, mut writes) = (Vec::new(), Vec::new());
        for r in 0..self.live {
            for (write, t) in self.leaves(&self.row(r)) {
                match write {
                    true => writes.push(t),
                    false => reads.push(t),
                }
            }
        }
        (reads, writes)
    }

    /// Every row in `rows` holds every gate, range obligation and lookup.
    fn holds(&self, rows: impl IntoIterator<Item = usize>) {
        let label = program::family_name(self.fam);
        for r in rows {
            let broken = self.refused(&self.row(r), r);
            assert!(broken.is_empty(), "{label} row {r} breaks {broken:?}");
        }
    }

    /// Every channel sums to 0 over a nonzero denominator, no tuple
    /// unmatched.
    fn balanced_channels(&self) {
        for s in self.sums() {
            let name = lookup_channel::NAMES[s.channel as usize];
            assert_eq!(s.unmatched, Vec::new(), "{name}: unmatched tuples");
            assert_eq!(s.num, Fp2::ZERO, "{name}: the sum's numerator");
            assert_ne!(s.den, Fp2::ZERO, "{name}: its denominator");
        }
    }

    /// Every gate and lookup some one-cell edit of a row in `samples` makes
    /// refuse, each committed column but the multiplicities moved by `1`,
    /// `−1` and `2^32`; panics on any no edit reaches.
    fn every_constraint_bites(&self, samples: impl IntoIterator<Item = usize>) {
        let names: Vec<&String> = self
            .a
            .memory
            .iter()
            .chain(&self.a.witness)
            .filter(|n| !n.starts_with("mult_"))
            .collect();
        let mut refusing = BTreeSet::new();
        for r in samples {
            let honest = self.row(r);
            for n in &names {
                for by in [Fp::ONE, -Fp::ONE, f(1 << 32)] {
                    let mut row = honest.clone();
                    row[self.at(n)] += by;
                    refusing.extend(self.refused(&row, r));
                }
            }
        }
        let dead: Vec<String> = self.constraints().difference(&refusing).cloned().collect();
        assert!(dead.is_empty(), "no single-cell edit makes {dead:?} refuse");
    }
}

// ---------------------------------------------------------------------------
// The circuits
// ---------------------------------------------------------------------------

/// Both circuits at every menu height from `2^16`: the wire round trip, the
/// laws, the memory rules, both discharge checks and the padding contract.
/// Neither has a circuit below `RANGE16`'s floor.
#[test]
fn every_rx_circuit_keeps_every_rule() {
    for fam in [family::RX_ARITH, family::RX_ROUNDS] {
        for vars in [16, 18, 20, 22] {
            let c = family_circuit(fam, vars)
                .unwrap_or_else(|| panic!("family {fam} has a circuit at 2^{vars}"));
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
        }
        assert!(family_circuit(fam, 12).is_none(), "family {fam} at 2^12");
    }
}

// ---------------------------------------------------------------------------
// RX_ARITH
// ---------------------------------------------------------------------------

/// Every row of the call and the padding after it holds; every channel sums
/// to 0; and the call's tuples, with the frame row's start and end controls
/// and the ports' other ends, are one multiset.
#[test]
fn every_arith_row_holds_and_the_call_balances() {
    let ops = ops();
    let program = program(&ops);
    let s = Shard::new(&program, &arith_entries(&ops));
    assert_eq!(s.live, ops.len());
    s.holds((0..s.live + 2).chain([HEIGHT as usize - 1]));
    s.balanced_channels();

    let n = ops.len() as u64;
    let (control, rx) = (address_space::RX_CONTROL as u64, address_space::RX as u64);
    let (mut reads, mut writes) = s.tuples();
    assert_eq!(
        (reads.len(), writes.len()),
        (ops.len() + 3, ops.len() + 3),
        "a control a row, and three port lanes each way"
    );
    // The frame row starts the chain and ends it.
    writes.push([control, CALL, 0, RPC0, DP]);
    reads.push([control, CALL, K * n, RPC0 + n, DP]);
    // The lanes an op would squeeze or write to the ports the INs read, and
    // read from those the OUTs write: v1 = (3, 0), v0 = (5, 7).
    writes.push([rx, CALL, K + 272, Q, 0]);
    writes.push([rx, CALL, 2 * K + 12, Q2[0], 0]);
    writes.push([rx, CALL, 2 * K + 13, Q2[1], 0]);
    reads.push([rx, CALL, 20 * K + 8, 3, 0]);
    reads.push([rx, CALL, 21 * K + 14, 5, 0]);
    reads.push([rx, CALL, 21 * K + 15, 7, 0]);
    reads.sort();
    writes.sort();
    assert_eq!(reads, writes, "the call's tuples balance");
}

/// Every gate and every lookup of `RX_ARITH` bites: some one-cell edit of an
/// op's row, one of each kind, or of the first padding row makes it refuse.
#[test]
fn every_arith_constraint_bites() {
    let ops = ops();
    let program = program(&ops);
    let s = Shard::new(&program, &arith_entries(&ops));
    s.every_constraint_bites(0..=s.live);
}

/// An entry the executor got wrong is refused by the fill, which names its
/// cycle, its op and the rule it breaks: `ADD`'s value one off, and an rpc no
/// `RX_ARITH` op has.
#[test]
fn an_entry_its_op_does_not_give_is_refused_by_the_fill() {
    let ops = ops();
    let program = program(&ops);
    let mut sum_off = arith_entries(&ops);
    sum_off.carry[ArithCarry::O][2] += 1;
    let e = refusal(&program, &sum_off);
    assert!(
        e.contains(&format!("cycle {CALL}")) && e.contains("op 2") && e.contains("ADD"),
        "{e}"
    );
    let mut stray = arith_entries(&ops);
    stray.carry[ArithCarry::RPC][0] = 1 << 20;
    let e = refusal(&program, &stray);
    assert!(e.contains("no RX_ARITH op has the rpc"), "{e}");
}

// ---------------------------------------------------------------------------
// RX_ROUNDS
// ---------------------------------------------------------------------------

/// The tuples the permutations' ops exchange with their rounds: each op's
/// `u` sent as boundary 1, and `P(Y)` read as its output state, all eight
/// pairs of the `RX_IO` op's and pairs 0 and 1 of the `CHECK`'s.
fn ends(perms: &[(u64, bool, [Fp; 16])]) -> (Vec<[u64; 5]>, Vec<[u64; 5]>) {
    let rx = address_space::RX as u64;
    let (mut reads, mut writes) = (Vec::new(), Vec::new());
    for (i, narrow, y) in perms {
        let (mut u, mut out) = (*y, *y);
        transcript::external(&mut u);
        transcript::poseidon2_permute(&mut out);
        for m in 0..8u64 {
            let lanes = |v: &[Fp; 16]| {
                let j = 2 * m as usize;
                (v[j].to_u64(), v[j + 1].to_u64())
            };
            let (lo, hi) = lanes(&u);
            writes.push([rx, CALL, K * i + 16 + m, lo, hi]);
            if !narrow || m < 2 {
                let (lo, hi) = lanes(&out);
                reads.push([rx, CALL, K * i + 256 + m, lo, hi]);
            }
        }
    }
    (reads, writes)
}

/// Every row of both permutations, the idle rows and the padding after them
/// holds; `RANGE16` sums to 0; and the rounds' tuples with their ops' ends
/// are one multiset, so the rows compute `P(Y)` from `u`. With `narrow` the
/// other way every row still holds and they are not.
#[test]
fn every_rounds_row_holds_and_the_permutations_balance() {
    let program = program(&ops());
    let (buffer, perms) = rounds_entries(false);
    let s = Shard::new(&program, &buffer);
    assert_eq!(s.live, 32, "sixteen rows a permutation");
    s.holds((0..s.live + 2).chain([HEIGHT as usize - 1]));
    s.balanced_channels();
    let (mut reads, mut writes) = s.tuples();
    let (theirs_read, theirs_written) = ends(&perms);
    reads.extend(theirs_read);
    writes.extend(theirs_written);
    reads.sort();
    writes.sort();
    assert_eq!(reads, writes, "the permutations balance");

    let flipped = Shard::new(&program, &rounds_entries(true).0);
    flipped.holds(0..flipped.live);
    let (mut reads, mut writes) = flipped.tuples();
    let (theirs_read, theirs_written) = ends(&perms);
    reads.extend(theirs_read);
    writes.extend(theirs_written);
    reads.sort();
    writes.sort();
    assert_ne!(reads, writes, "narrow the other way balances");
}

/// Every gate and every lookup of `RX_ROUNDS` bites: some one-cell edit of a
/// row of the wide permutation, its idle row, the narrow one's row 14 or the
/// first padding row makes it refuse.
#[test]
fn every_rounds_constraint_bites() {
    let program = program(&ops());
    let s = Shard::new(&program, &rounds_entries(false).0);
    s.every_constraint_bites((0..16).chain([16 + 14, 32]));
}
