//! Tamper twins for RX's four families (`docs/spec/rx.md` §5, §6) over the
//! statements of `guests/rx-ops` and `guests/rx-chain`
//! (`crates/prover/tests/common`), as `tests/tamper.rs` holds the execution
//! families' (`docs/spec/circuits.md` §3).
//!
//! A twin is cells of one shard written as an honest prover would write the
//! changed witness: every cell its change makes inconsistent recomputed, so
//! that what refuses it is the one check it names. `verify_shard` reads the
//! circuit (step 7) before the channels (9) and the opening (11), and the
//! multiset (10b) is the block's (`docs/spec/proof.md` §6), so a twin keeps
//! whatever an earlier step reads consistent: one the multiset refuses keeps
//! every gate and every lookup holding. Each twin is stated twice:
//!
//! - **by the rows**, without a proof: each shard filled from the honest run,
//!   the twin's cells written over it, and every row it names judged alone
//!   against the shard's tables as the twin leaves them. It breaks exactly
//!   the constraints it names, a gate or a lookup, every other row it
//!   touches none; where the multiset refuses it, the memory tuples it names
//!   are the ones whose values move. These run in ordinary CI.
//! - **by the verifier**, `#[ignore]`d: `checker::TamperHarness` proves the
//!   statement again with the twin applied, and `verify_shard` refuses the
//!   twin's shard in the class it names, a `Lookup`'s channel too, never by
//!   a panic — or, for a twin the multiset refuses, `verify_block` refuses
//!   the block at B5, the memory argument being the block's alone; a cell
//!   nothing reads still verifies. Each statement's
//!   cycle-owning families are at `2^20`, so a proof is the heavy path: run
//!   by name with `--include-ignored --test-threads=1`.
//!
//! The twins, over `rx-ops`' one call (456 ops: 9 `RX_IO`, 304 `RX_ARITH`,
//! 143 `RX_CHAL`, three permutations) unless named:
//!
//! | family | twin | refused as (by) |
//! | --- | --- | --- |
//! | `RX_IO` | the frame's `ZERO` 1 | `Constraint` (`zero_rule`) |
//! | | the frame's `COUNT` one less, `last`, `end` and `cnt` with it | `MemoryArgument` |
//! | | a loaded lane's word, read and written back | `MemoryArgument` |
//! | | the duplex's squeezed lane, `Y` and `u` with it | `MemoryArgument` |
//! | | a state pair the storing op reads, `Y` and `u` with it | `MemoryArgument` |
//! | `RX_ARITH` | an `ADD`'s value | `Constraint` (`add_c0`) |
//! | | a `MUL`'s operand, its product and value with it | `Lookup { RX_VALUE }` (`value_a`) |
//! | | `INV`'s advice, `b` and the product with it | `Constraint` (`inv_c0`, `inv_c1`) |
//! | | the squeezed pair's lane, as its `IN2` takes and its `OUT2` sends it | `MemoryArgument` |
//! | `RX_CHAL` | a position, carried through the sums to the `CHECK` | `Constraint` (the rank's digits) |
//! | | a sign, carried to the `CHECK` | `Constraint` (`digit_0`) |
//! | | `FAMILY_64`'s tenth two dropped, carried to the `CHECK` | `Constraint` (`twos_64`, digits) |
//! | | a `CHECK`'s quotient `k` | `Constraint` (`digit_1` to `digit_4`) |
//! | | a binomial piece no lookup reads | `Opening` |
//! | | a binomial piece a `PICK` reads, its piece and sums with it | `Opening` |
//! | | an `α^c` entry, its `TABLE`'s own reads with it | `Lookup { RX_VALUE }` (the reading `PICK`'s `value_6`) |
//! | `RX_ROUNDS` | a `CHECK`'s permutation `narrow` flipped, `keep` with it | `MemoryArgument` |
//! | | `rx-chain`: a round state in shard 1 of three | `Constraint` there (`o3_rule`); `MemoryArgument` at shards 0 and 2 |
//! | controls | an op's `rpc` | `Lookup { DECODER }` (`decode_row`) |
//! | | an op's `dp` | `MemoryArgument` |
//! | none | `inv_0` of an `RX_IO` padding row, `inv_k` of an `RX_CHAL` one, `rl` of a live `ADD` | verifies |
//!
//! A challenge's twins carry their sums to its `CHECK`, which holds the
//! positions, signs and twos to its stream's index (§6.5): the `PICK` rows
//! all hold, and the `CHECK` refuses. The rows are found by their stamps,
//! op `t` at `K·t`, and the ops by their kinds in the guest's program.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::mem::discriminant;

use checker::{violated_lookups, violated_relations, Cell, Tamper, TamperHarness, WitnessRow};
use constants::delegation::rx::{binomial as bn, SQUEEZE};
use constants::family::{RX_ARITH, RX_CHAL, RX_IO, RX_ROUNDS};
use constants::{challenge_slot, lookup_channel};
use constraints::lookup::ChannelSpec;
use constraints::rx::K;
use constraints::rx_chal::{G128, K128, QUOTIENT, SUM_NAMES};
use constraints::{family_circuit, CircuitArtifact, PolyAddress};
use field::{Fp, Fp2};
use gkr::{eval_gate, gate_values, insert_lookup_challenges, virtual_at_row, ExternalChallenges};
use poly::MultilinearPoly;
use program::rx::{
    binomial_entry, binomial_key, binomial_pieces, ArithKind, ChalMask, IoMask, RxOp,
};
use program::FamilyId;
use prover::{Program, ShardSource};
use trace::TraceArchive;
use verifier::VerifyError;

/// The RX families' height in both statements, `RANGE16`'s floor.
const VARS: u32 = 16;
const HEIGHT: usize = 1 << VARS;

const CONSTRAINT: VerifyError = VerifyError::Constraint { layer: 0 };
const MEMORY: VerifyError = VerifyError::MemoryArgument("");
/// A twin only an opening of the committed columns refuses: a setup column
/// the key fixes.
const OPENING: VerifyError = VerifyError::Opening("");

fn lookup(channel: u32) -> VerifyError {
    VerifyError::Lookup { channel }
}

fn f(v: u64) -> Fp {
    Fp::from_u64(v)
}

fn fp2(c0: u64, c1: u64) -> Fp2 {
    Fp2 {
        c0: f(c0),
        c1: f(c1),
    }
}

// ---------------------------------------------------------------------------
// A shard, and a twin written over it
// ---------------------------------------------------------------------------

/// One shard of an RX family as the honest prover fills it, with what a row
/// needs to be judged alone: the circuit, its committed columns, each table
/// channel's rows as a multiset, and challenges to evaluate the gates at.
struct Shard {
    family: FamilyId,
    index: u32,
    a: CircuitArtifact,
    by: BTreeMap<PolyAddress, MultilinearPoly>,
    committed: Vec<PolyAddress>,
    at: BTreeMap<PolyAddress, usize>,
    /// Each table channel's spec and its rows, counted.
    tables: Vec<(ChannelSpec, HashMap<Vec<u64>, i64>)>,
    ch: ExternalChallenges,
}

/// A table channel's row `r`, `value` reading a column at it.
fn table_row(spec: &ChannelSpec, value: impl Fn(PolyAddress) -> Fp) -> Vec<u64> {
    spec.table.iter().map(|x| value(*x).to_u64()).collect()
}

/// The challenges the rows are judged at: the memory argument's and every
/// lookup channel's.
fn challenges(a: &CircuitArtifact) -> ExternalChallenges {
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
        a,
    );
    ch
}

/// A memory leaf is `1 + mask·(γ − 1 + space + Σ α·part)`: with `γ = 1` and
/// one `α` at 1, each probe gives the space or one part, so two rows' leaves
/// agree under every probe exactly where their tuples do.
fn probes() -> Vec<ExternalChallenges> {
    let slots = [
        challenge_slot::MEM_GAMMA,
        challenge_slot::MEM_ALPHA_ADDR,
        challenge_slot::MEM_ALPHA_TS,
        challenge_slot::MEM_ALPHA_VAL,
        challenge_slot::MEM_ALPHA_HI,
    ];
    (0..slots.len())
        .map(|p| {
            let mut ch = ExternalChallenges::new();
            for (i, slot) in slots.iter().enumerate() {
                ch.insert(*slot, f((i == 0 || i == p) as u64).into());
            }
            ch
        })
        .collect()
}

/// Row `r`'s scratch, the inner columns its row-local layers produce.
fn scratch(a: &CircuitArtifact, row: &[Fp], r: usize, ch: &ExternalChallenges) -> Vec<Fp2> {
    let virtuals: Vec<Fp2> = a
        .virtuals
        .iter()
        .map(|(k, _)| virtual_at_row(*k, r).into())
        .collect();
    let mut scratch = vec![Fp2::ZERO; a.scratch.len()];
    let mut lower: Vec<Fp2> = row.iter().map(|v| (*v).into()).collect();
    for k in (0..a.depth()).take_while(|k| !a.layers[*k].halving) {
        let v: &[Fp2] = if k == 0 { &virtuals } else { &[] };
        let values = gate_values(a, k, &lower, &[], v, ch);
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
    scratch
}

impl Shard {
    /// Shard `index` of `family`, filled from `archive` as the prover fills
    /// it, multiplicities counted.
    fn new(program: &Program, archive: &TraceArchive, family: FamilyId, index: u32) -> Shard {
        let name = program::family_name(family);
        let source = ShardSource::archived(program, archive, family, index, HEIGHT as u32, 0)
            .unwrap_or_else(|e| panic!("{name} shard {index}: {e}"));
        let fill = prover::family_fill(family).expect("an RX family has a fill");
        let mut columns = fill(&source).unwrap_or_else(|e| panic!("{name} shard {index}: {e}"));
        let circuit = family_circuit(family, VARS).expect("an RX family has a circuit at 2^16");
        let counts = trace::build_multiplicities(&circuit.artifact, &columns, &circuit.channels)
            .unwrap_or_else(|e| panic!("{name} shard {index}: {e}"));
        columns.extend(counts);
        let a = circuit.artifact;
        let by: BTreeMap<PolyAddress, MultilinearPoly> = columns.into_iter().collect();
        let committed = a.committed();
        for x in &committed {
            assert!(by.contains_key(x), "{name}: the fill has no {x}");
        }
        let at = committed.iter().enumerate().map(|(i, x)| (*x, i)).collect();
        let tables = circuit
            .channels
            .into_iter()
            .filter(|s| !lookup_channel::IS_RANGE[s.channel as usize])
            .map(|spec| {
                let mut rows: HashMap<Vec<u64>, i64> = HashMap::new();
                for r in 0..HEIGHT {
                    *rows
                        .entry(table_row(&spec, |x| by[&x].get_base(r)))
                        .or_default() += 1;
                }
                (spec, rows)
            })
            .collect();
        let ch = challenges(&a);
        Shard {
            family,
            index,
            a,
            by,
            committed,
            at,
            tables,
            ch,
        }
    }

    fn name(&self) -> &'static str {
        program::family_name(self.family)
    }

    fn address(&self, name: &str) -> PolyAddress {
        self.a
            .column(name)
            .unwrap_or_else(|| panic!("{} has no column `{name}`", self.name()))
    }

    fn column(&self, name: &str) -> &MultilinearPoly {
        &self.by[&self.address(name)]
    }

    /// The honest value of column `name` at row `r`.
    fn get(&self, name: &str, r: usize) -> Fp {
        self.column(name).get_base(r)
    }

    /// The first row `is` holds of.
    fn find(&self, what: &str, is: impl Fn(usize) -> bool) -> usize {
        (0..HEIGHT)
            .find(|&r| is(r))
            .unwrap_or_else(|| panic!("{} shard {}: no row is {what}", self.name(), self.index))
    }

    /// The first padding row.
    fn padding(&self) -> usize {
        let live = self.column("live");
        self.find("a padding row", |r| live.get_base(r) == Fp::ZERO)
    }

    /// The live row at stamp `stamp`, in `RX_IO` an op's, not the frame's.
    fn at_stamp(&self, what: &str, stamp: Fp) -> usize {
        let (live, at) = (self.column("live"), self.column("stamp"));
        let op = (self.family == RX_IO).then(|| self.column("op"));
        self.find(what, |r| {
            live.get_base(r) == Fp::ONE
                && at.get_base(r) == stamp
                && op.is_none_or(|op| op.get_base(r) == Fp::ONE)
        })
    }

    /// The row of the call's op `t`, at stamp `K·t`.
    fn op_row(&self, t: usize) -> usize {
        self.at_stamp(&format!("op {t}'s"), f(K * t as u64))
    }

    fn edit(&self) -> Edit<'_> {
        Edit {
            shard: self,
            cells: Vec::new(),
        }
    }

    /// Asserts that `twin`'s rows break what it names: each row a cell or
    /// its expectation names breaks exactly the constraints it lists, judged
    /// alone against the shard's tables as the twin leaves them, and each row
    /// its moves name has exactly those memory tuples moved.
    fn judge(&self, twin: &Twin) {
        assert_eq!(
            twin.target,
            (self.family, self.index),
            "{}: its shard",
            twin.what
        );
        assert!(!twin.cells.is_empty(), "{}: it changes a cell", twin.what);
        let view = View::new(self, &twin.cells);
        let mut rows: BTreeMap<usize, BTreeSet<String>> = twin
            .cells
            .iter()
            .map(|c| (c.row, BTreeSet::new()))
            .collect();
        for (r, names) in &twin.breaks {
            rows.entry(*r).or_default().extend(names.iter().cloned());
        }
        for (r, want) in rows {
            let want: Vec<String> = want.into_iter().collect();
            assert_eq!(view.refused(r), want, "{}: row {r} breaks", twin.what);
        }
        for (r, want) in &twin.moves {
            let mut want = want.clone();
            want.sort();
            assert_eq!(
                view.moved(*r),
                want,
                "{}: row {r}'s moved tuples",
                twin.what
            );
        }
    }
}

/// A shard with a twin's cells written over it, and its tables as the cells
/// leave them.
struct View<'s> {
    shard: &'s Shard,
    cells: BTreeMap<(PolyAddress, usize), Fp>,
    /// Each table channel's rows the cells moved: `−1` an honest row's
    /// tuple, `+1` the changed one.
    moved: HashMap<u32, HashMap<Vec<u64>, i64>>,
}

impl<'s> View<'s> {
    fn new(shard: &'s Shard, cells: &[Cell]) -> View<'s> {
        let cells: BTreeMap<(PolyAddress, usize), Fp> = cells
            .iter()
            .filter(|c| (c.family, c.shard) == (shard.family, shard.index))
            .map(|c| ((c.address, c.row), c.value))
            .collect();
        let mut view = View {
            shard,
            cells,
            moved: HashMap::new(),
        };
        let rows: BTreeSet<usize> = view.cells.keys().map(|(_, r)| *r).collect();
        let mut moved: HashMap<u32, HashMap<Vec<u64>, i64>> = HashMap::new();
        for (spec, _) in &shard.tables {
            let counts = moved.entry(spec.channel).or_default();
            for &r in &rows {
                let honest = table_row(spec, |x| shard.by[&x].get_base(r));
                let now = table_row(spec, |x| view.value(x, r));
                *counts.entry(honest).or_default() -= 1;
                *counts.entry(now).or_default() += 1;
            }
        }
        view.moved = moved;
        view
    }

    fn value(&self, x: PolyAddress, r: usize) -> Fp {
        match self.cells.get(&(x, r)) {
            Some(v) => *v,
            None => self.shard.by[&x].get_base(r),
        }
    }

    fn row(&self, r: usize) -> Vec<Fp> {
        self.shard
            .committed
            .iter()
            .map(|x| self.value(*x, r))
            .collect()
    }

    /// Whether channel `channel`'s table holds `tuple` as the cells leave it.
    fn holds(&self, channel: u32, tuple: &[u64]) -> bool {
        let (_, honest) = self
            .shard
            .tables
            .iter()
            .find(|(s, _)| s.channel == channel)
            .expect("a table channel");
        let moved = self
            .moved
            .get(&channel)
            .and_then(|m| m.get(tuple))
            .copied()
            .unwrap_or(0);
        honest.get(tuple).copied().unwrap_or(0) + moved > 0
    }

    /// Every row-local relation, range obligation and table lookup row `r`
    /// breaks, sorted: a table lookup against the table as the cells leave
    /// it.
    fn refused(&self, r: usize) -> Vec<String> {
        let (a, ch) = (&self.shard.a, &self.shard.ch);
        let row = self.row(r);
        let w = WitnessRow {
            committed: row.clone(),
            row: r,
            scratch: scratch(a, &row, r, ch),
        };
        let mut out = violated_relations(a, &w, ch);
        out.extend(violated_lookups(a, &w));
        for l in &a.lookups {
            if lookup_channel::IS_RANGE[l.channel as usize] {
                continue;
            }
            let s = row[self.shard.at[&l.selector]];
            let tuple: Vec<u64> = l
                .tuple
                .iter()
                .map(|g| {
                    let operands: Vec<Fp2> = g
                        .operands()
                        .iter()
                        .map(|x| row[self.shard.at[x]].into())
                        .collect();
                    let raw = eval_gate(g, &operands, ch).c0;
                    match l.channel {
                        lookup_channel::DECODER => s * (raw + Fp::ONE) - Fp::ONE,
                        _ => s * raw,
                    }
                    .to_u64()
                })
                .collect();
            if !self.holds(l.channel, &tuple) {
                out.push(l.name.clone());
            }
        }
        out.sort();
        out
    }

    /// Row `r`'s memory leaves by name, each under every probe.
    fn leaves(&self, r: usize) -> BTreeMap<String, Vec<Fp>> {
        let a = &self.shard.a;
        let row = self.row(r);
        let probes = probes();
        let mut out = BTreeMap::new();
        for e in &a.layers[0].producing {
            let relation = &a.relations[e.relation as usize].name;
            let Some(name) = relation.strip_prefix("define_") else {
                continue;
            };
            if !name.starts_with("read_") && !name.starts_with("write_") {
                continue;
            }
            let operands: Vec<Fp2> = e
                .gate
                .operands()
                .iter()
                .map(|x| row[self.shard.at[x]].into())
                .collect();
            let values = probes
                .iter()
                .map(|ch| eval_gate(&e.gate, &operands, ch).c0)
                .collect();
            out.insert(name.to_string(), values);
        }
        out
    }

    /// The memory leaves of row `r` whose tuples the cells moved, sorted.
    fn moved(&self, r: usize) -> Vec<String> {
        let honest = View::new(self.shard, &[]).leaves(r);
        self.leaves(r)
            .into_iter()
            .filter(|(name, values)| honest.get(name) != Some(values))
            .map(|(name, _)| name)
            .collect()
    }
}

/// A twin's cells in one shard, each set to a value other than its honest
/// one, as an honest prover would write the changed witness.
struct Edit<'s> {
    shard: &'s Shard,
    cells: Vec<Cell>,
}

impl Edit<'_> {
    /// Column `name` at row `r` as the edit leaves it.
    fn get(&self, name: &str, r: usize) -> Fp {
        let x = self.shard.address(name);
        match self.cells.iter().find(|c| (c.address, c.row) == (x, r)) {
            Some(c) => c.value,
            None => self.shard.by[&x].get_base(r),
        }
    }

    fn set(&mut self, name: &str, r: usize, value: Fp) {
        let x = self.shard.address(name);
        self.cells.retain(|c| (c.address, c.row) != (x, r));
        if self.shard.by[&x].get_base(r) != value {
            self.cells.push(Cell {
                family: self.shard.family,
                shard: self.shard.index,
                address: x,
                row: r,
                value,
            });
        }
    }

    fn add(&mut self, name: &str, r: usize, by: Fp) {
        let v = self.get(name, r);
        self.set(name, r, v + by);
    }

    /// `name0` and `name1` at row `r`, a value's two coordinates.
    fn fp2(&self, name: &str, r: usize) -> Fp2 {
        Fp2 {
            c0: self.get(&format!("{name}0"), r),
            c1: self.get(&format!("{name}1"), r),
        }
    }

    fn set_fp2(&mut self, name: &str, r: usize, v: Fp2) {
        self.set(&format!("{name}0"), r, v.c0);
        self.set(&format!("{name}1"), r, v.c1);
    }

    // `RX_IO` (`docs/spec/rx.md` §5.2).

    /// Lane slot `j` of row `r` holding the words `lo` and `hi`: written, and
    /// read too where `read_too`; their halfwords, the lane `v_j` and its top
    /// test; and where `j` is 0 and the words read move, `last = K·rv_1` and
    /// `end = rv_0 + rv_1`, which every row computes, and the frame's `cnt`.
    fn lane(&mut self, r: usize, j: usize, [lo, hi]: [u64; 2], read_too: bool) {
        for (w, value) in [(2 * j, lo), (2 * j + 1, hi)] {
            self.set(&format!("wv_{w}"), r, f(value));
            self.set(&format!("h_{w}"), r, f(value >> 16));
            if read_too {
                self.set(&format!("rv_{w}"), r, f(value));
            }
        }
        self.set(&format!("v_{j}"), r, f(lo) + f(hi) * f(1 << 32));
        let short = 3 * 0xffff - (lo >> 16) - (hi & 0xffff) - (hi >> 16);
        let (inv, top) = match f(short).inverse() {
            Some(i) => (i, Fp::ZERO),
            None => (Fp::ZERO, Fp::ONE),
        };
        self.set(&format!("inv_{j}"), r, inv);
        self.set(&format!("top_{j}"), r, top);
        if j == 0 && read_too {
            let (prog, count) = (self.get("rv_0", r), self.get("rv_1", r));
            self.set("last", r, count * f(K));
            self.set("end", r, prog + count);
            if self.get("frame", r) == Fp::ONE {
                self.set("cnt", r, count);
                self.set("cnt_c0", r, f(count.to_u64() >> 16));
            }
        }
    }

    /// Row `r`'s `Y` and `u = M_E·Y` from its `X`, its lane values and its
    /// `ar` and `ac` bits.
    fn restate(&mut self, r: usize) {
        let mut y: [Fp; 16] = std::array::from_fn(|k| self.get(&format!("x_{k}"), r));
        for j in 0..8 {
            let v = self.get(&format!("v_{j}"), r);
            if self.get(&format!("ar_{j}"), r) == Fp::ONE {
                y[j] = v;
            }
            if self.get(&format!("ac_{j}"), r) == Fp::ONE {
                y[8 + j] = v;
            }
        }
        let mut u = y;
        transcript::external(&mut u);
        for k in 0..16 {
            self.set(&format!("y_{k}"), r, y[k]);
            self.set(&format!("u_{k}"), r, u[k]);
        }
    }

    // `RX_ARITH` (`docs/spec/rx.md` §5.3).

    /// Row `r` defining `o` from the operands `a`, `b` and `c`, with what
    /// every row computes from them: the product `p = a·b`, and the bound's
    /// `ko = k0·o0`, which moves with `o` where `k0` is a port op's offset.
    fn values(&mut self, r: usize, [o, a, b, c]: [Fp2; 4]) {
        for (name, v) in [("o", o), ("a", a), ("b", b), ("c", c), ("p", a * b)] {
            self.set_fp2(name, r, v);
        }
        let k0 = self.get("k0", r);
        self.set("ko", r, k0 * o.c0);
    }

    // `RX_CHAL` (`docs/spec/rx.md` §5.4).

    /// Row `r`'s sums `side`, `ai` or `ao`, moved by `delta` in
    /// [`SUM_NAMES`]' order.
    fn shift(&mut self, side: &str, r: usize, delta: &[Fp; 8]) {
        for (name, d) in SUM_NAMES.iter().zip(delta) {
            if *d != Fp::ZERO {
                self.add(&format!("{side}_{name}"), r, *d);
            }
        }
    }

    /// Each row of `rows` reading sums moved by `delta`, and so writing them
    /// moved: every row's sums out are its sums in and its slots'.
    fn carry(&mut self, rows: &[usize], delta: &[Fp; 8]) {
        for &r in rows {
            self.shift("ai", r, delta);
            self.shift("ao", r, delta);
        }
    }
}

/// A twin: its cells, the shard the harness verifies and the class that
/// refuses it there, none where it still verifies; and what its rows break.
struct Twin {
    what: String,
    target: (FamilyId, u32),
    class: Option<VerifyError>,
    cells: Vec<Cell>,
    /// Rows of the target shard and the constraints each breaks; every other
    /// row a cell names breaks none.
    breaks: Vec<(usize, Vec<String>)>,
    /// Rows and the memory leaves whose tuples the cells move.
    moves: Vec<(usize, Vec<String>)>,
}

impl Twin {
    fn new(what: impl Into<String>, edit: Edit, class: Option<VerifyError>) -> Twin {
        Twin {
            what: what.into(),
            target: (edit.shard.family, edit.shard.index),
            class,
            cells: edit.cells,
            breaks: Vec::new(),
            moves: Vec::new(),
        }
    }

    fn breaks(mut self, r: usize, names: &[&str]) -> Twin {
        self.breaks
            .push((r, names.iter().map(|n| n.to_string()).collect()));
        self
    }

    fn breaks_all(mut self, r: usize, names: Vec<String>) -> Twin {
        self.breaks.push((r, names));
        self
    }

    fn moves(mut self, r: usize, names: &[&str]) -> Twin {
        self.moves
            .push((r, names.iter().map(|n| n.to_string()).collect()));
        self
    }

    fn moves_all(mut self, r: usize, names: Vec<String>) -> Twin {
        self.moves.push((r, names));
        self
    }
}

// ---------------------------------------------------------------------------
// rx-ops
// ---------------------------------------------------------------------------

fn io_mask(op: &RxOp) -> Option<IoMask> {
    match op {
        RxOp::Io(o) => IoMask::unpack(o.mask_a, o.mask_b),
        _ => None,
    }
}

fn arith_kind(op: &RxOp) -> Option<ArithKind> {
    match op {
        RxOp::Arith(a) => ArithKind::from_mask(a.mask),
        _ => None,
    }
}

fn chal_mask(op: &RxOp) -> Option<ChalMask> {
    match op {
        RxOp::Chal(c) => ChalMask::unpack(c.mask),
        _ => None,
    }
}

/// `rx-ops`' program and one shard of each RX family, its one call's rows:
/// what its twins are written over. Its one program is at rpc 0, so op `t`
/// is rpc `t`, at stamp `K·t`.
struct RxOps {
    ops: Vec<RxOp>,
    io: Shard,
    arith: Shard,
    chal: Shard,
    rounds: Shard,
}

/// A challenge's rows in `RX_CHAL`: its `PICK`s' in order, and its `CHECK`'s.
struct Challenge {
    picks: Vec<usize>,
    check: usize,
}

impl Challenge {
    /// Its rows after `r`, one of its `PICK`s': the later `PICK`s', then the
    /// `CHECK`'s.
    fn after(&self, r: usize) -> Vec<usize> {
        let at = self
            .picks
            .iter()
            .position(|&p| p == r)
            .expect("one of its PICKs");
        self.picks[at + 1..]
            .iter()
            .copied()
            .chain([self.check])
            .collect()
    }
}

impl RxOps {
    fn new(program: &Program, archive: &TraceArchive) -> RxOps {
        assert_eq!(program.image.rx.len(), 1, "rx-ops holds one program");
        RxOps {
            ops: program::rx::ops(&program.image),
            io: Shard::new(program, archive, RX_IO, 0),
            arith: Shard::new(program, archive, RX_ARITH, 0),
            chal: Shard::new(program, archive, RX_CHAL, 0),
            rounds: Shard::new(program, archive, RX_ROUNDS, 0),
        }
    }

    fn shard(&self, family: FamilyId) -> &Shard {
        match family {
            RX_IO => &self.io,
            RX_ARITH => &self.arith,
            RX_CHAL => &self.chal,
            RX_ROUNDS => &self.rounds,
            other => panic!("family {other} is not RX's"),
        }
    }

    /// The first op from `from` on that `is` holds of.
    fn op(&self, what: &str, from: usize, is: impl Fn(usize, &RxOp) -> bool) -> usize {
        (from..self.ops.len())
            .find(|&t| is(t, &self.ops[t]))
            .unwrap_or_else(|| panic!("rx-ops has no {what}"))
    }

    /// The first `RX_ARITH` op of `kind`.
    fn arith_op(&self, kind: ArithKind) -> usize {
        self.op(&format!("{kind:?}"), 0, |_, o| arith_kind(o) == Some(kind))
    }

    /// The challenge of `FAMILY_64` where `fam64`, else of `FAMILY_128`.
    fn challenge(&self, fam64: bool) -> Challenge {
        let first = self.op("a challenge's first PICK", 0, |_, o| {
            chal_mask(o).is_some_and(|m| m.pick && m.first && m.fam64 == fam64)
        });
        let check = self.op("its CHECK", first, |_, o| {
            chal_mask(o).is_some_and(|m| if fam64 { m.k64 } else { m.k128 })
        });
        Challenge {
            picks: (first..check).map(|t| self.chal.op_row(t)).collect(),
            check: self.chal.op_row(check),
        }
    }

    fn twins(&self) -> Vec<Twin> {
        [
            self.io_twins(),
            self.arith_twins(),
            self.chal_twins(),
            self.rounds_twins(),
            self.control_twins(),
            self.untouched(),
        ]
        .into_iter()
        .flatten()
        .collect()
    }

    /// `RX_IO`: the frame's `ZERO` and `COUNT`, a lane word, a squeezed lane,
    /// a state pair.
    fn io_twins(&self) -> Vec<Twin> {
        let io = &self.io;
        let frame = io.find("the frame's", |r| io.get("frame", r) == Fp::ONE);
        let [prog, count, data] = [0, 1, 2].map(|w| io.get(&format!("rv_{w}"), frame).to_u64());
        let mut twins = Vec::new();

        // The frame's lane 1 is DATA and ZERO: ZERO 1, as the executor
        // refuses (rx.md §4.1).
        let mut e = io.edit();
        e.lane(frame, 1, [data, 1], true);
        twins.push(
            Twin::new("the frame's ZERO 1", e, Some(CONSTRAINT)).breaks(frame, &["zero_rule"]),
        );

        // COUNT one less: the frame's end reads the control the last op
        // reads, and the one it writes no one reads; the word is not the
        // one the guest wrote.
        let mut e = io.edit();
        e.lane(frame, 0, [prog, count - 1], true);
        twins.push(
            Twin::new(
                "the frame's COUNT one less, last, end and cnt with it",
                e,
                Some(MEMORY),
            )
            .moves(frame, &["read_frame_end", "read_w1", "write_w1"]),
        );

        // Op 0 loads the input's eight lanes and sends each to its port: its
        // lane 1, a.c1, one more, read and written back, which the guest did
        // not write and the IN2 taking `a` does not read.
        let load = self.op("the first load", 0, |_, o| matches!(o, RxOp::Io(_)));
        let r = io.op_row(load);
        for bit in ["acc_1", "pout_1"] {
            assert_eq!(io.get(bit, r), Fp::ONE, "op {load}'s {bit}");
        }
        let [lo, hi] = [2, 3].map(|w| io.get(&format!("rv_{w}"), r).to_u64());
        let mut e = io.edit();
        e.lane(r, 1, [lo + 1, hi], true);
        twins.push(
            Twin::new("a loaded lane's word one more", e, Some(MEMORY))
                .moves(r, &["read_w2", "write_port1", "write_w2"]),
        );

        // The duplex's permuting op squeezes its lanes 0 and 1, which it
        // does not overwrite: its lane 0 one more, Y and u with it. Its state
        // read, its squeeze and its permutation's input each name the lane,
        // and none is what its other end holds.
        let permuted = self.op("the duplex's permuting op", 0, |_, o| {
            io_mask(o).is_some_and(|m| m.rd && m.perm)
        });
        let r = io.op_row(permuted);
        assert_eq!(io.get("sq_0", r), Fp::ONE, "op {permuted} squeezes lane 0");
        assert_eq!(io.get("ar_0", r), Fp::ZERO, "and absorbs nothing over it");
        let mut e = io.edit();
        e.add("x_0", r, Fp::ONE);
        e.restate(r);
        let mut moved = vec!["read_state0".to_string(), "write_squeeze0".to_string()];
        for m in 0..8 {
            if (2 * m..2 * m + 2).any(|k| {
                let name = format!("u_{k}");
                e.get(&name, r) != io.get(&name, r)
            }) {
                moved.push(format!("write_u{m}"));
            }
        }
        twins.push(
            Twin::new("the duplex's squeezed lane one more", e, Some(MEMORY)).moves_all(r, moved),
        );

        // The duplex's storing op reads the permutation's output and stores
        // its rate: its pair 7, capacity it neither stores nor outputs, one
        // more in each lane.
        let stores = self.op("the duplex's storing op", 0, |_, o| {
            io_mask(o).is_some_and(|m| m.rd && !m.perm && !m.keep)
        });
        let r = io.op_row(stores);
        let mut e = io.edit();
        e.add("x_14", r, Fp::ONE);
        e.add("x_15", r, Fp::ONE);
        e.restate(r);
        twins.push(
            Twin::new("a state pair the storing op reads", e, Some(MEMORY))
                .moves(r, &["read_state7"]),
        );
        twins
    }

    /// `RX_ARITH`: a value, a value read, `INV`'s advice, a port lane.
    fn arith_twins(&self) -> Vec<Twin> {
        let ar = &self.arith;
        let operands = |e: &Edit, r: usize| ["o", "a", "b", "c"].map(|n| e.fp2(n, r));
        let mut twins = Vec::new();

        // `a + b` one more; `c`, which ADD does not use, is read at offset
        // 0, its own value.
        let r = ar.op_row(self.arith_op(ArithKind::Add));
        let mut e = ar.edit();
        let [o, a, b, c] = operands(&e, r);
        assert_eq!(c, o, "ADD reads its unused c as its own value");
        let o = o + Fp2::ONE;
        e.values(r, [o, a, b, o]);
        twins
            .push(Twin::new("an ADD's value one more", e, Some(CONSTRAINT)).breaks(r, &["add_c0"]));

        // `a·b` read with `a + 1`: the product and the value follow, every
        // gate holds, and `a` is no value the store holds at its stamp.
        let r = ar.op_row(self.arith_op(ArithKind::Mul));
        let mut e = ar.edit();
        let [o, a, b, c] = operands(&e, r);
        assert_eq!(c, o, "MUL reads its unused c as its own value");
        let a = a + Fp2::ONE;
        let o = a * b;
        e.values(r, [o, a, b, o]);
        twins.push(
            Twin::new(
                "a MUL's operand a one more, its product and value with it",
                e,
                Some(lookup(lookup_channel::RX_VALUE)),
            )
            .breaks(r, &["value_a"]),
        );

        // INV's advice one more, `b` (its own value) and the product with
        // it: `a·o` is `1 + a`.
        let r = ar.op_row(self.arith_op(ArithKind::Inv));
        let mut e = ar.edit();
        let [o, a, b, c] = operands(&e, r);
        assert_eq!((b, c), (o, o), "INV reads b and c as its own value");
        assert_eq!(a * o, Fp2::ONE, "a·o = 1");
        let o = o + Fp2::ONE;
        e.values(r, [o, a, o, o]);
        let broken = [("inv_c0", a.c0), ("inv_c1", a.c1)]
            .into_iter()
            .filter(|(_, v)| *v != Fp::ZERO)
            .map(|(n, _)| n.to_string())
            .collect();
        twins.push(Twin::new("INV's advice one more", e, Some(CONSTRAINT)).breaks_all(r, broken));

        // The squeezed pair, which an IN2 takes from the duplex's squeeze
        // ports and an OUT2 sends on to a store: its lane 0 one more at
        // both, so the store holds it read, and neither port is the other
        // end's.
        let taken = self.op("the IN2 taking the squeezed pair", 0, |t, o| match o {
            RxOp::Arith(op) if ArithKind::from_mask(op.mask) == Some(ArithKind::In2) => {
                (f(K * t as u64) - f(op.k0)).to_u64() % K >= SQUEEZE
            }
            _ => false,
        });
        let sent = self.op("the OUT2 sending it on", taken + 1, |t, o| match o {
            RxOp::Arith(op) if ArithKind::from_mask(op.mask) == Some(ArithKind::Out2) => {
                f(K * t as u64) - f(op.da) == f(K * taken as u64)
            }
            _ => false,
        });
        let (r1, r2) = (ar.op_row(taken), ar.op_row(sent));
        let mut e = ar.edit();
        let [o, a, b, c] = operands(&e, r1);
        assert_eq!(
            (a, b, c),
            (o, o, o),
            "an IN2 reads every operand as its own value"
        );
        let [o2, a2, b2, c2] = operands(&e, r2);
        assert_eq!(
            (a2, o2, b2, c2),
            (o, o, o, o),
            "the OUT2 sends the IN2's value"
        );
        let moved = o + Fp2::ONE;
        e.values(r1, [moved; 4]);
        e.values(r2, [moved; 4]);
        twins.push(
            Twin::new(
                "the squeezed pair's lane one more, taken by its IN2 and sent by its OUT2",
                e,
                Some(MEMORY),
            )
            .moves(r1, &["read_port0"])
            .moves(r2, &["write_port0"]),
        );
        twins
    }

    /// `RX_CHAL`: a position, a sign, a two, `k`, a binomial piece twice, an
    /// `α^c` entry.
    fn chal_twins(&self) -> Vec<Twin> {
        let ch = &self.chal;
        let c128 = self.challenge(false);
        let c64 = self.challenge(true);
        let slot = |name: &str, q: usize| format!("{name}_{q}");
        let mut twins = Vec::new();

        // A position one on, where the next slot's is two or more above it:
        // its gaps, its power's read and its binomial entry follow, and the
        // sums carry the change to the CHECK, whose rank's digits (1–3) no
        // longer hold the stream's index.
        let (r, q) = c128
            .picks
            .iter()
            .flat_map(|&r| (0..6).map(move |q| (r, q)))
            .find(|&(r, q)| {
                let next = |n: &str| ch.get(&slot(n, q + 1), r);
                next("bin") == Fp::ONE
                    && next("c").to_u64() >= ch.get(&slot("c", q), r).to_u64() + 2
            })
            .expect("a FAMILY_128 position two below the next");
        let mut e = ch.edit();
        let pos = e.get(&slot("c", q), r).to_u64() + 1;
        let k = e.get("kb", r).to_u64() + q as u64 + 1;
        let tj = e.get(&slot("tj", q), r).to_u64();
        let (_, power) = self.power(r, pos);
        let old = Fp2 {
            c0: e.get(&format!("p_{q}0"), r),
            c1: e.get(&format!("p_{q}1"), r),
        };
        let m = e.get(&slot("m", q), r);
        let pieces = binomial_pieces(binomial_entry(false, k as u32, pos as u32, tj as u32)).map(f);
        let ds: [Fp; 3] = std::array::from_fn(|i| pieces[i] - e.get(&slot(&format!("b{i}"), q), r));
        let dacc = (power - old) * m;
        e.set(&slot("c", q), r, f(pos));
        e.add(&slot("x", q), r, Fp::ONE);
        e.add(&slot("x", q + 1), r, -Fp::ONE);
        e.set(&format!("p_{q}0"), r, power.c0);
        e.set(&format!("p_{q}1"), r, power.c1);
        for (i, piece) in pieces.iter().enumerate() {
            e.set(&slot(&format!("b{i}"), q), r, *piece);
        }
        let delta = [
            dacc.c0,
            dacc.c1,
            ds[0],
            ds[1],
            ds[2],
            Fp::ZERO,
            Fp::ZERO,
            Fp::ZERO,
        ];
        e.shift("ao", r, &delta);
        e.carry(&c128.after(r), &delta);
        let digits = (1..=3)
            .filter(|t| ds[t - 1] != Fp::ZERO)
            .map(|t| format!("digit_{t}"))
            .collect();
        twins.push(
            Twin::new(
                format!("FAMILY_128's position {k} one on, carried to the CHECK"),
                e,
                Some(CONSTRAINT),
            )
            .breaks_all(c128.check, digits),
        );

        // The first position's sign flipped: its weight and the sums' acc
        // and sb follow to the CHECK, whose index's digit 0 holds sb.
        let (r, q) = (c128.picks[0], 0);
        let mut e = ch.edit();
        let [sg, t, m] = ["sg", "t", "m"].map(|n| e.get(&slot(n, q), r));
        let flipped = Fp::ONE - sg;
        let weight = t - flipped - flipped - flipped * t - flipped * t + Fp::ONE;
        let read = Fp2 {
            c0: e.get(&format!("p_{q}0"), r),
            c1: e.get(&format!("p_{q}1"), r),
        };
        let dacc = read * (weight - m);
        let dsb = e.get("w", r) * f(1 << q) * (flipped - sg);
        e.set(&slot("sg", q), r, flipped);
        e.set(&slot("m", q), r, weight);
        let delta = [
            dacc.c0,
            dacc.c1,
            Fp::ZERO,
            Fp::ZERO,
            Fp::ZERO,
            dsb,
            Fp::ZERO,
            Fp::ZERO,
        ];
        e.shift("ao", r, &delta);
        e.carry(&c128.after(r), &delta);
        twins.push(
            Twin::new(
                "FAMILY_128's first sign flipped, carried to the CHECK",
                e,
                Some(CONSTRAINT),
            )
            .breaks(c128.check, &["digit_0"]),
        );

        // FAMILY_64's tenth two dropped: its weight, its count and its
        // binomial entry (j 0) follow, and the CHECK reads nine twos.
        let (r, q) = c64
            .picks
            .iter()
            .rev()
            .flat_map(|&r| (0..7).rev().map(move |q| (r, q)))
            .find(|&(r, q)| ch.get(&slot("t", q), r) == Fp::ONE)
            .expect("FAMILY_64's twos");
        let mut e = ch.edit();
        let k = e.get("kb", r).to_u64() + q as u64 + 1;
        let pos = e.get(&slot("c", q), r).to_u64();
        let [sg, m] = ["sg", "m"].map(|n| e.get(&slot(n, q), r));
        let weight = Fp::ONE - sg - sg;
        let read = Fp2 {
            c0: e.get(&format!("p_{q}0"), r),
            c1: e.get(&format!("p_{q}1"), r),
        };
        let pieces = binomial_pieces(binomial_entry(true, k as u32, pos as u32, 0)).map(f);
        let ds: [Fp; 3] = std::array::from_fn(|i| pieces[i] - e.get(&slot(&format!("b{i}"), q), r));
        let dacc = read * (weight - m);
        e.set(&slot("t", q), r, Fp::ZERO);
        e.set(&slot("tj", q), r, Fp::ZERO);
        e.set(&slot("m", q), r, weight);
        for (i, piece) in pieces.iter().enumerate() {
            e.set(&slot(&format!("b{i}"), q), r, *piece);
        }
        let delta = [
            dacc.c0,
            dacc.c1,
            ds[0],
            ds[1],
            ds[2],
            Fp::ZERO,
            Fp::ZERO,
            -Fp::ONE,
        ];
        e.shift("ao", r, &delta);
        e.carry(&c64.after(r), &delta);
        let mut broken = vec!["twos_64".to_string()];
        broken.extend(
            (1..=3)
                .filter(|t| ds[t - 1] != Fp::ZERO)
                .map(|t| format!("digit_{t}")),
        );
        twins.push(
            Twin::new(
                format!("FAMILY_64's tenth two, position {k}, dropped, carried to the CHECK"),
                e,
                Some(CONSTRAINT),
            )
            .breaks_all(c64.check, broken),
        );

        // FAMILY_128's quotient k moved by one in its low halfword, its
        // inverse below K with it: the product k·G moves in digits 1–4.
        let r = c128.check;
        let mut e = ch.edit();
        let low = format!("x_{QUOTIENT}");
        let by = match e.get(&low, r).to_u64() < 0xffff {
            true => Fp::ONE,
            false => -Fp::ONE,
        };
        e.add(&low, r, by);
        let quotient = (0..4).fold(Fp::ZERO, |k, i| {
            k + e.get(&format!("x_{}", QUOTIENT + i), r) * f(1 << (16 * i))
        });
        let inverse = (quotient - f(K128)).inverse().expect("k is not K");
        e.set("inv_k", r, inverse);
        let g = |j: usize| G128.get(j).copied().unwrap_or(0);
        let digits = (0..5)
            .filter(|u| g(2 * u) + (g(2 * u + 1) << 16) != 0)
            .map(|u| format!("digit_{}", u + 1))
            .collect();
        twins.push(
            Twin::new("FAMILY_128's quotient k moved by one", e, Some(CONSTRAINT))
                .breaks_all(r, digits),
        );

        // A binomial piece no PICK reads, one more: no gate and no lookup
        // sees it, and the key fixes the table.
        let reads = ch.column("mult_rx_binomial");
        let r = (1..bn::ROWS)
            .rev()
            .find(|&r| reads.get_base(r) == Fp::ZERO)
            .expect("a binomial entry rx-ops reads none of");
        let mut e = ch.edit();
        e.add("binomial_b0", r, Fp::ONE);
        twins.push(
            Twin::new("a binomial piece no PICK reads, one more", e, Some(OPENING))
                .breaks(r, &[])
                .moves(r, &[]),
        );

        // The piece the first PICK's slot 0 reads, one more in the table,
        // in the PICK's slot and in its sums out: every lookup finds its
        // tuple and every gate holds, and the opening, before the multiset,
        // refuses the table.
        let r = c128.picks[0];
        let key = binomial_key(
            false,
            ch.get("kb", r).to_u64() as u32 + 1,
            ch.get("c_0", r).to_u64() as u32,
            ch.get("tj_0", r).to_u64() as u32,
        );
        let keys = ch.column("binomial_key");
        let entry = ch.find("the slot's binomial entry", |t| keys.get_base(t) == f(key));
        let mut e = ch.edit();
        e.add("binomial_b0", entry, Fp::ONE);
        e.add("b0_0", r, Fp::ONE);
        e.add("ao_s0", r, Fp::ONE);
        twins.push(
            Twin::new(
                "a binomial piece the first PICK reads, one more there and in its sums",
                e,
                Some(OPENING),
            )
            .breaks(r, &[])
            .moves(r, &["write_sums1"]),
        );

        // The power the first PICK's slot 6 reads, α^c with c at least 6,
        // one more in its TABLE's entry and the TABLE's own seven reads:
        // its row holds, and the PICK reads an entry the store has not.
        let r = c128.picks[0];
        let pos = ch.get("c_6", r).to_u64();
        let (table, _) = self.power(r, pos);
        assert_eq!(ch.get("table", table), Fp::ONE, "α^{pos} is a TABLE's");
        let mut e = ch.edit();
        e.add("v0", table, Fp::ONE);
        for q in 0..7 {
            let read = format!("p_{q}0");
            assert_eq!(
                ch.get(&read, table),
                ch.get("v0", table),
                "a TABLE reads its own value"
            );
            e.add(&read, table, Fp::ONE);
        }
        twins.push(
            Twin::new(
                format!("the power α^{pos} one more, with its TABLE's own reads"),
                e,
                Some(lookup(lookup_channel::RX_VALUE)),
            )
            .breaks(table, &[])
            .breaks(r, &["value_6"]),
        );
        twins
    }

    /// The `TABLE` row PICK row `r` reads for position `c`, and its value:
    /// the one at stamp `stamp − d + K·c`, `α^c` of its power block.
    fn power(&self, r: usize, c: u64) -> (usize, Fp2) {
        let ch = &self.chal;
        let stamp = ch.get("stamp", r) - ch.get("d", r) + f(K * c);
        let t = ch.at_stamp(&format!("α^{c}'s"), stamp);
        (
            t,
            Fp2 {
                c0: ch.get("v0", t),
                c1: ch.get("v1", t),
            },
        )
    }

    /// `RX_ROUNDS`: FAMILY_128's CHECK's permutation narrow flipped.
    fn rounds_twins(&self) -> Vec<Twin> {
        let ro = &self.rounds;
        let check = self.op("FAMILY_128's CHECK", 0, |_, o| {
            chal_mask(o).is_some_and(|m| m.k128)
        });
        // Row 14 of op `i`'s permutation reads boundary 15, at `K·i + 240`.
        let r = ro.at_stamp("its permutation's row 14", f(K * check as u64 + 16 * 15));
        assert_eq!(
            (ro.get("narrow", r), ro.get("keep", r)),
            (Fp::ONE, Fp::ZERO),
            "a CHECK's permutation writes pairs 0 and 1 alone"
        );
        let mut e = ro.edit();
        e.set("narrow", r, Fp::ZERO);
        e.set("keep", r, Fp::ONE);
        let pairs: Vec<String> = (2..8).map(|j| format!("write_o{j}")).collect();
        vec![Twin::new(
            "a CHECK's permutation narrow flipped, keep with it: pairs 2–7 no one reads",
            e,
            Some(MEMORY),
        )
        .moves_all(r, pairs)]
    }

    /// The controls: an op's `rpc` and its `dp`, on the `ADD`'s row.
    fn control_twins(&self) -> Vec<Twin> {
        let ar = &self.arith;
        let r = ar.op_row(self.arith_op(ArithKind::Add));
        let mut e = ar.edit();
        e.add("rpc", r, Fp::ONE);
        let rpc = Twin::new(
            "an ADD's rpc one on: the next op's row of the table",
            e,
            Some(lookup(lookup_channel::DECODER)),
        )
        .breaks(r, &["decode_row"]);
        let mut e = ar.edit();
        e.add("dp", r, Fp::ONE);
        let dp = Twin::new("an ADD's dp one on", e, Some(MEMORY))
            .breaks(r, &[])
            .moves(r, &["read_control", "write_control"]);
        vec![rpc, dp]
    }

    /// Cells nothing reads: an `RX_IO` padding row's `inv_0`, which
    /// multiplies a shortfall of 0; an `RX_CHAL` padding row's `inv_k`,
    /// which multiplies a quotient of 0; a live `ADD`'s `rl`, which only
    /// its range reads.
    fn untouched(&self) -> Vec<Twin> {
        let mut twins = Vec::new();
        let r = self.io.padding();
        let mut e = self.io.edit();
        e.set("inv_0", r, f(7));
        twins.push(
            Twin::new("an RX_IO padding row's inv_0", e, None)
                .breaks(r, &[])
                .moves(r, &[]),
        );
        let r = self.chal.padding();
        let mut e = self.chal.edit();
        e.set("inv_k", r, f(7));
        twins.push(
            Twin::new("an RX_CHAL padding row's inv_k", e, None)
                .breaks(r, &[])
                .moves(r, &[]),
        );
        let r = self.arith.op_row(self.arith_op(ArithKind::Add));
        let mut e = self.arith.edit();
        assert_eq!(e.get("rl", r), Fp::ZERO, "an ADD bounds nothing");
        e.set("rl", r, f(5));
        twins.push(
            Twin::new("a live ADD's rl, in range", e, None)
                .breaks(r, &[])
                .moves(r, &[]),
        );
        twins
    }
}

// ---------------------------------------------------------------------------
// rx-chain
// ---------------------------------------------------------------------------

/// `rx-chain`'s `RX_ROUNDS` shard 1 of three, and a round state in it moved:
/// row 5 of the shard's first permutation, a full round, its output lane 3
/// one more.
fn rx_chain_twin(program: &Program, archive: &TraceArchive) -> (Shard, Twin) {
    let ro = Shard::new(program, archive, RX_ROUNDS, 1);
    let r = 5;
    assert_eq!(
        (ro.get("live", r), ro.get("row5", r)),
        (Fp::ONE, Fp::ONE),
        "shard 1 starts with a permutation"
    );
    let mut e = ro.edit();
    e.add("o3", r, Fp::ONE);
    let twin = Twin::new(
        "a round state in RX_ROUNDS' shard 1 of 3",
        e,
        Some(CONSTRAINT),
    )
    .breaks(r, &["o3_rule"]);
    (ro, twin)
}

// ---------------------------------------------------------------------------
// By the rows
// ---------------------------------------------------------------------------

/// Every twin over `rx-ops` breaks, row by row, exactly what it names: a
/// gate or a lookup, at the rows it names and no other row it touches; or,
/// where the multiset or the opening refuses it, nothing a row checks, the
/// moved tuples being the ones it names. A cell nothing reads breaks and
/// moves nothing.
#[test]
fn each_rx_ops_twin_breaks_what_it_names() {
    let program = common::rx_program("rx-ops");
    let archive = common::rx_archive(&program, "rx-ops");
    let x = RxOps::new(&program, &archive);
    let twins = x.twins();
    let families: BTreeSet<FamilyId> = twins.iter().map(|t| t.target.0).collect();
    assert_eq!(
        families,
        BTreeSet::from([RX_IO, RX_ARITH, RX_CHAL, RX_ROUNDS]),
        "a twin in every RX family"
    );
    for twin in &twins {
        x.shard(twin.target.0).judge(twin);
    }
}

/// `rx-chain`'s round state twin breaks its round's gate alone.
#[test]
fn rx_chain_round_state_twin_breaks_its_round() {
    let program = common::rx_program("rx-chain");
    let archive = common::rx_archive(&program, "rx-chain");
    let (ro, twin) = rx_chain_twin(&program, &archive);
    ro.judge(&twin);
}

// ---------------------------------------------------------------------------
// By the verifier
// ---------------------------------------------------------------------------

/// `TamperHarness`' comparison: the variant, and a `Lookup`'s channel.
fn same_class(e: &VerifyError, expected: &VerifyError) -> bool {
    match expected {
        VerifyError::Lookup { .. } => e == expected,
        _ => discriminant(e) == discriminant(expected),
    }
}

/// What is wrong with the verdict on `twin` at shard `target` — on its block,
/// for a multiset twin — refused in `class`'s class or, `None`, verifying.
fn wrong(
    h: &TamperHarness,
    twin: &Twin,
    target: (FamilyId, u32),
    class: Option<&VerifyError>,
) -> Option<String> {
    let tamper = Tamper {
        cells: twin.cells.clone(),
        boundary: None,
    };
    // A multiset fault is the block's: `verify_shard` runs no memory
    // argument, which reads every shard's roots (`docs/spec/proof.md` §6).
    let verdict = match class {
        Some(VerifyError::MemoryArgument(_)) => h.run_block(&tamper),
        _ => h.run(&tamper, target),
    };
    match (verdict, class) {
        (Ok(()), None) => None,
        (Err(e), Some(want)) if same_class(&e, want) => None,
        (got, want) => Some(format!(
            "{}: at {target:?}, expected {want:?}, got {got:?}",
            twin.what
        )),
    }
}

/// Every twin over `rx-ops` is refused at its shard in its class, and every
/// cell nothing reads still verifies: proved again as an honest prover would
/// prove the changed witness (`docs/spec/circuits.md` §3). Every verdict is
/// read before the test fails, so one run names every wrong one.
#[test]
#[ignore = "proves rx-ops' statement, then again for each twin: execution families at 2^20"]
fn rx_ops_twins_are_refused_in_their_classes() {
    let setup = common::rx_setup("rx-ops");
    let archive = common::rx_archive(&setup.program, "rx-ops");
    let h = TamperHarness::new(&setup, &archive);
    let x = RxOps::new(&setup.program, &archive);
    let failures: Vec<String> = x
        .twins()
        .iter()
        .filter_map(|twin| wrong(&h, twin, twin.target, twin.class.as_ref()))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `rx-chain`'s state chain crosses three `RX_ROUNDS` shards. A round state
/// moved in shard 1 is refused there by its round's gate, `Constraint`; and
/// the block, whose shards 0 and 2 are honest, is refused by the multiset,
/// `MemoryArgument`: the moved state is written and never read.
#[test]
#[ignore = "proves rx-chain's statement, then again with the twin: execution families at 2^20, three RX_ROUNDS shards"]
fn rx_chain_round_state_is_refused_at_its_shard_and_by_the_multiset_at_the_others() {
    let setup = common::rx_setup("rx-chain");
    let archive = common::rx_archive(&setup.program, "rx-chain");
    let h = TamperHarness::new(&setup, &archive);
    let (_, twin) = rx_chain_twin(&setup.program, &archive);
    let failures: Vec<String> = [(1, CONSTRAINT), (0, MEMORY), (2, MEMORY)]
        .iter()
        .filter_map(|(shard, class)| wrong(&h, &twin, (RX_ROUNDS, *shard), Some(class)))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
