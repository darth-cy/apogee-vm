//! The table channels a delegation circuit carries (`docs/spec/precompiles.md`
//! §1) over the table-channel toy, `constraints/tests/common/table_toy.rs`:
//! `RANGE16`, `DECODER`, the witness table `RX_VALUE` and `RX_BINOMIAL`, one
//! lookup each, six live rows filled by hand at `2^16`.
//!
//! - **the circuit** keeps the laws and the padding contract, and both
//!   discharge checks, `constraints`' and this crate's, accept it; the witness
//!   table's fraction moved into the binomial table's tree, both refuse it,
//!   and this crate refuses specs of the wrong shape as construction does;
//! - **the honest rows** hold every gate, every channel sums to 0 over a
//!   nonzero denominator, and the circuit's own root pairs, folded over the
//!   rows, are those sums;
//! - **an absent tuple**, one a channel, is named by `channel_sums` with its
//!   row and lookup, and by `violated_lookups` only where it is a range
//!   obligation; the witness table's entry moved instead names the lookup that
//!   read it. The circuit's roots still agree with the sums, and that channel
//!   alone no longer holds.

#[path = "../../constraints/tests/common/table_toy.rs"]
mod table_toy;

use std::collections::BTreeMap;

use checker::{
    channel_sums, check_channel_roots, check_laws, check_lookup_discharge, check_padding,
    check_padding_identity, evaluate_rows, violated_lookups, ChannelSum, WitnessRow,
};
use constants::delegation::rx::K;
use constants::lookup_channel::{self, DECODER, RANGE16, RX_BINOMIAL, RX_VALUE};
use constraints::lookup::{check_discharge, ChannelSpec};
use constraints::memory::check_memory;
use constraints::{CircuitArtifact, PolyAddress};
use field::{Fp, Fp2};
use gkr::{channel_holds, insert_lookup_challenges, BaseLayer, ExternalChallenges};
use poly::{MultilinearPoly, PolyBacking};
use table_toy::{table_toy, table_toy_channels, TOY_VARS};

const ROWS: usize = 1 << TOY_VARS;
/// The live rows, ops 0 to 5; every row after them is padding.
const LIVE: usize = 6;
/// Every live row's `call`, the requesting cycle's.
const CALL: u64 = 0x1234;
/// Op 0's rpc; op `i`'s is `RPC0 + i`.
const RPC0: u64 = 40;
/// How many ops back each op's read reaches: op 0 reads its own entry, as a
/// `TABLE` row does.
const BACK: [usize; LIVE] = [0, 1, 1, 3, 2, 5];
/// Each op's mask bits, `(bin, flag)`.
const BITS: [(u64, u64); LIVE] = [(1, 0), (0, 1), (1, 1), (0, 0), (1, 0), (0, 1)];
/// The binomial table's rows 1 to 4, `(key, b0, b1, b2)`; row 0 and every row
/// past them are zero. Op `i` under `bin` looks up `BINOMIAL[i % 4]`.
const BINOMIAL: [[u64; 4]; 4] = [[5, 1, 2, 3], [9, 4, 5, 6], [13, 7, 8, 9], [17, 10, 11, 12]];

fn f(v: u64) -> Fp {
    Fp::from_u64(v)
}

/// Op `i`'s value, `(v0, v1)`.
fn value(i: usize) -> (u64, u64) {
    (1000 + 17 * i as u64, 3 * i as u64 + 1)
}

fn at(a: &CircuitArtifact, name: &str) -> PolyAddress {
    a.column(name)
        .unwrap_or_else(|| panic!("the toy has no column `{name}`"))
}

/// The toy's committed columns but the multiplicities, by name, as an honest
/// prover writes them.
fn rows() -> BTreeMap<&'static str, Vec<Fp>> {
    let names = [
        "live",
        "call",
        "stamp",
        "rpc",
        "v0",
        "v1",
        "mask",
        "bin",
        "flag",
        "d",
        "a0",
        "a1",
        "key",
        "b0",
        "b1",
        "b2",
        "x",
        "table_rpc",
        "table_mask",
        "table_d",
        "binomial_key",
        "binomial_b0",
        "binomial_b1",
        "binomial_b2",
    ];
    let mut out: BTreeMap<&'static str, Vec<Fp>> =
        names.iter().map(|n| (*n, vec![Fp::ZERO; ROWS])).collect();
    let mut put = |name: &str, row: usize, v: Fp| {
        out.get_mut(name).expect("a toy column")[row] = v;
    };
    let k = K as u64;
    for i in 0..LIVE {
        let (bin, flag) = BITS[i];
        let (v0, v1) = value(i);
        let (a0, a1) = value(i - BACK[i]);
        let mask = bin + 2 * flag;
        let d = k * BACK[i] as u64;
        for (name, v) in [
            ("live", 1),
            ("call", CALL),
            ("stamp", k * i as u64),
            ("rpc", RPC0 + i as u64),
            ("v0", v0),
            ("v1", v1),
            ("mask", mask),
            ("bin", bin),
            ("flag", flag),
            ("d", d),
            ("a0", a0),
            ("a1", a1),
            ("x", 17 * i as u64 + 3),
            ("table_rpc", RPC0 + i as u64),
            ("table_mask", mask),
            ("table_d", d),
        ] {
            put(name, i, f(v));
        }
        if bin == 1 {
            for (name, v) in ["key", "b0", "b1", "b2"].iter().zip(BINOMIAL[i % 4]) {
                put(name, i, f(v));
            }
        }
    }
    // The program table keeps `−1` below its ops, the neutral tuple of every
    // row the decoder lookup switches off; the binomial table its zero row 0.
    for row in LIVE..ROWS {
        for name in ["table_rpc", "table_mask", "table_d"] {
            put(name, row, Fp::MINUS_ONE);
        }
    }
    for (r, entry) in BINOMIAL.iter().enumerate() {
        for (name, v) in BINOMIAL_COLUMNS.iter().zip(entry) {
            put(name, r + 1, f(*v));
        }
    }
    out
}

const BINOMIAL_COLUMNS: [&str; 4] = constraints::delegation::BINOMIAL_TABLE;

/// The filled toy: its circuit and specs, its rows, the multiplicities an
/// honest prover counts over them, and the shard's challenges.
struct Toy {
    a: CircuitArtifact,
    specs: Vec<ChannelSpec>,
    rows: BTreeMap<&'static str, Vec<Fp>>,
    counts: Vec<(PolyAddress, MultilinearPoly)>,
    ch: ExternalChallenges,
}

impl Toy {
    fn new() -> Toy {
        let a = table_toy(TOY_VARS);
        let specs = table_toy_channels();
        let rows = rows();
        let columns = columns(&a, &rows);
        let counts = trace::build_multiplicities(&a, &columns, &specs)
            .unwrap_or_else(|e| panic!("the honest rows: {e}"));
        let mut ch = ExternalChallenges::new();
        let fp2 = |c0: u64, c1: u64| Fp2 {
            c0: f(c0),
            c1: f(c1),
        };
        insert_lookup_challenges(
            &mut ch,
            fp2(0x9e37_79b9_7f4a_7c15, 7),
            fp2(0xbf58_476d_1ce4_e5b9, 11),
            &a,
        );
        Toy {
            a,
            specs,
            rows,
            counts,
            ch,
        }
    }

    /// The base over `rows`, the multiplicities the honest ones.
    fn base(&self, rows: &BTreeMap<&'static str, Vec<Fp>>) -> BaseLayer {
        let mut all = columns(&self.a, rows);
        all.extend(self.counts.iter().cloned());
        BaseLayer::new(all)
    }

    /// The honest rows with `name` at `row` moved by `by`.
    fn moved(&self, name: &str, row: usize, by: Fp) -> BTreeMap<&'static str, Vec<Fp>> {
        let mut rows = self.rows.clone();
        rows.get_mut(name).expect("a toy column")[row] += by;
        rows
    }

    /// Every channel's native sum over `base`.
    fn sums(&self, base: &BaseLayer) -> Vec<ChannelSum> {
        channel_sums(&self.a, base, &self.specs, &self.ch).unwrap_or_else(|e| panic!("{e}"))
    }

    /// The circuit's own root pairs over `base`, its halving lists folded over
    /// the rows, every row held to every gate on the way.
    fn roots(&self, base: &BaseLayer) -> Vec<(Fp2, Fp2)> {
        let outputs = evaluate_rows(&self.a, base, &self.ch)
            .unwrap_or_else(|e| panic!("a row breaks a gate: {e:?}"));
        let first = outputs.len() - 2 * self.specs.len();
        (0..self.specs.len())
            .map(|i| (outputs[first + 2 * i], outputs[first + 2 * i + 1]))
            .collect()
    }

    /// Row `r` of `base`, as the native evaluators read one.
    fn row(&self, base: &BaseLayer, r: usize) -> WitnessRow {
        let committed = self
            .a
            .committed()
            .into_iter()
            .map(|x| base.get(x).expect("a committed column").get_base(r))
            .collect();
        WitnessRow {
            committed,
            row: r,
            scratch: Vec::new(),
        }
    }
}

fn columns(
    a: &CircuitArtifact,
    rows: &BTreeMap<&'static str, Vec<Fp>>,
) -> Vec<(PolyAddress, MultilinearPoly)> {
    rows.iter()
        .map(|(name, v)| {
            let column = MultilinearPoly::new(PolyBacking::Fp(v.clone()));
            (at(a, name), column)
        })
        .collect()
}

/// Swap what two gate-list-0 columns compute, in the producing entry and in
/// the relation it encodes, as a builder that wired a leaf into the wrong tree
/// would.
fn swap_leaf_gates(a: &mut CircuitArtifact, j: usize, k: usize) {
    let (rj, rk) = (
        a.layers[0].producing[j].relation as usize,
        a.layers[0].producing[k].relation as usize,
    );
    let gj = a.layers[0].producing[j].gate.clone();
    let gk = a.layers[0].producing[k].gate.clone();
    a.layers[0].producing[j].gate = gk.clone();
    a.layers[0].producing[k].gate = gj.clone();
    a.relations[rj].gate = gk;
    a.relations[rk].gate = gj;
}

/// Gate list 0's column named `name`.
fn leaf(a: &CircuitArtifact, name: &str) -> usize {
    a.scratch
        .iter()
        .position(|s| s.name == name)
        .unwrap_or_else(|| panic!("the toy has no column `{name}`"))
}

// ---------------------------------------------------------------------------
// The circuit
// ---------------------------------------------------------------------------

/// The toy keeps every rule, and both discharge checks accept it. With the
/// witness table's fraction and the binomial table's swapped between their
/// trees — numerators and denominators, relations and all — it is still a
/// lawful circuit whose every lookup is discharged once in its own tree, and
/// both checks refuse it, each at `rx_value`. And this crate refuses what
/// construction refuses of the specs: `RX_VALUE`'s table named as setup
/// columns, and the channels out of id order.
#[test]
fn the_toy_keeps_every_rule_and_both_discharge_checks_agree() {
    let a = table_toy(TOY_VARS);
    let specs = table_toy_channels();
    assert_eq!(a.validate(), Ok(()));
    assert_eq!(check_laws(&a), Ok(()));
    assert_eq!(check_memory(&a), Ok(()));
    assert_eq!(check_padding(&a), Ok(()));
    assert_eq!(check_padding_identity(&a), Ok(()));
    assert!(a.padding.zero_row_valid);
    assert_eq!(check_discharge(&a, &specs), Ok(()));
    assert_eq!(check_lookup_discharge(&a, &specs), Ok(()));

    let mut swapped = a.clone();
    for half in ["num", "den"] {
        let rx_value = leaf(&a, &format!("rx_value_table_{half}"));
        let rx_binomial = leaf(&a, &format!("rx_binomial_table_{half}"));
        swap_leaf_gates(&mut swapped, rx_value, rx_binomial);
    }
    assert_eq!(swapped.validate(), Ok(()), "still a lawful circuit");
    assert_eq!(
        check_discharge(&swapped, &[]),
        Ok(()),
        "every lookup in place"
    );
    assert_eq!(check_lookup_discharge(&swapped, &[]), Ok(()));
    let e = check_discharge(&swapped, &specs).expect_err("the witness table moved");
    assert!(
        e.contains("channel `rx_value`'s table fraction is a column outside its own fraction tree"),
        "{e}"
    );
    let e = check_lookup_discharge(&swapped, &specs).expect_err("the witness table moved");
    assert!(
        e.contains(
            "channel `rx_value`'s table is the denominator of 0 columns of its fraction tree"
        ),
        "{e}"
    );

    let mut setup = specs.clone();
    setup[2].table = (0..4).map(PolyAddress::Setup).collect();
    let e = check_lookup_discharge(&a, &setup).expect_err("a witness table named as S");
    assert!(
        e.contains("channel `rx_value`'s table [S[0], S[1], S[2], S[3]] is not its kind's"),
        "{e}"
    );
    let mut descending = specs.clone();
    descending.swap(2, 3);
    let e = check_lookup_discharge(&a, &descending).expect_err("channels out of order");
    assert!(
        e.contains("channel 5 follows channel 6, and a circuit's channels ascend strictly by id"),
        "{e}"
    );
}

// ---------------------------------------------------------------------------
// The honest rows
// ---------------------------------------------------------------------------

/// Every row holds every gate; every channel, the witness table's included,
/// sums to 0 over a nonzero denominator with no tuple unmatched; the circuit's
/// own root pairs are the native sums and each holds; and no row of any kind
/// breaks a range obligation.
#[test]
fn every_honest_channel_sums_to_zero_and_the_circuit_agrees() {
    let toy = Toy::new();
    let base = toy.base(&toy.rows);
    let sums = toy.sums(&base);
    let channels: Vec<u32> = sums.iter().map(|s| s.channel).collect();
    assert_eq!(channels, [RANGE16, DECODER, RX_VALUE, RX_BINOMIAL]);
    for s in &sums {
        let name = lookup_channel::NAMES[s.channel as usize];
        assert_eq!(s.unmatched, Vec::new(), "{name}: unmatched tuples");
        assert_eq!(s.num, Fp2::ZERO, "{name}: the sum's numerator");
        assert_ne!(s.den, Fp2::ZERO, "{name}: its denominator");
    }
    let roots = toy.roots(&base);
    assert_eq!(check_channel_roots(&roots, &sums), Ok(()));
    for (s, root) in sums.iter().zip(&roots) {
        let name = lookup_channel::NAMES[s.channel as usize];
        assert!(channel_holds(*root), "{name}: root {root:?}");
    }
    // A read of its own entry, a bin row, the last op, the first padding row
    // and the last row.
    for r in [0, 2, LIVE - 1, LIVE, ROWS - 1] {
        let w = toy.row(&base, r);
        assert_eq!(
            violated_lookups(&toy.a, &w),
            Vec::<String>::new(),
            "row {r}"
        );
    }
}

// ---------------------------------------------------------------------------
// An absent tuple
// ---------------------------------------------------------------------------

/// The cell moved, its row and by how much, the channel whose tuple it moves,
/// and the row and lookup that channel names.
type Absent = (&'static str, usize, Fp, u32, (usize, &'static str));

/// One cell moved, the multiplicities left as the honest prover counted them,
/// and the tuple it moves is no row of its channel's table: `x` past `2^16`,
/// an rpc no op has, a value its entry does not hold, the witness table's own
/// entry under a read of it (op 2 reads op 1's), and a binomial piece. Each is
/// named by `channel_sums` at its channel alone, its row and its lookup; only
/// the range obligation by `violated_lookups` too, a table's membership being
/// no one row's. No gate reads the cell, so every row still holds, the
/// circuit's roots still agree with the sums, and that channel alone no longer
/// holds.
#[test]
fn an_absent_tuple_is_named_by_its_own_channel_alone() {
    let toy = Toy::new();
    let cases: [Absent; 5] = [
        ("x", 1, f(1 << 16), RANGE16, (1, "x_range")),
        ("rpc", 2, f(100), DECODER, (2, "decode_row")),
        ("a0", 3, Fp::ONE, RX_VALUE, (3, "read_value")),
        ("v0", 1, Fp::ONE, RX_VALUE, (2, "read_value")),
        ("b1", 0, Fp::ONE, RX_BINOMIAL, (0, "binomial")),
    ];
    for (cell, row, by, channel, named) in cases {
        let label = format!("{cell} at row {row}");
        let base = toy.base(&toy.moved(cell, row, by));
        let sums = toy.sums(&base);
        for s in &sums {
            let name = lookup_channel::NAMES[s.channel as usize];
            if s.channel == channel {
                let want = vec![(named.0, named.1.to_string())];
                assert_eq!(s.unmatched, want, "{label}: {name}");
                assert_ne!(s.num, Fp2::ZERO, "{label}: {name} still sums to 0");
            } else {
                assert_eq!(s.unmatched, Vec::new(), "{label}: {name}");
                assert_eq!(s.num, Fp2::ZERO, "{label}: {name}");
            }
        }
        let roots = toy.roots(&base);
        assert_eq!(check_channel_roots(&roots, &sums), Ok(()), "{label}");
        for (s, root) in sums.iter().zip(&roots) {
            let holds = s.channel != channel;
            assert_eq!(
                channel_holds(*root),
                holds,
                "{label}: channel {}",
                s.channel
            );
        }
        let range: Vec<String> = match channel {
            RANGE16 => vec![named.1.to_string()],
            _ => Vec::new(),
        };
        let w = toy.row(&base, named.0);
        assert_eq!(violated_lookups(&toy.a, &w), range, "{label}");
    }
}
