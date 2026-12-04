//! `RX_CHAL` (`docs/spec/rx.md` §5.4) over entries written by hand as the
//! executor records them (§7), without the emulator or a proof, as
//! `tests/rx_io.rs` holds `RX_IO`:
//!
//! - **the circuit** keeps every rule at `2^16`, `2^18` and `2^20`, and has
//!   none below `RANGE16`'s floor or above its cap;
//! - **the call**: a block of 128 powers of `α`, a root and a nonce, each a
//!   `TABLE`, then one challenge for every accepted draw of the whole-shell
//!   sampler's known answers (`crates/pcs-verify/tests/vectors/shell.txt`),
//!   30 of `FAMILY_128` and 31 of `FAMILY_64`: its `PICK`s over the draw's
//!   member and a `CHECK` whose lanes and quotient are the draw's. Filled by
//!   `prover::family_fill`, every row and the padding after them holds; every
//!   channel sums to 0; the controls chain, the sums pass from op to op, and
//!   the `RX` tuples balance with the other families' ends — the ports an
//!   `OUT2` writes and an `IN` reads, and the permutation's input `u` and its
//!   output's pairs 0 and 1, which stand in for `RX_ROUNDS`' rows (the draws'
//!   lanes are the vectors', not a permutation's: `tests/rx_arith_rounds.rs`
//!   holds the rounds). Each `CHECK` sends `c(α)` of its draw's member, and a
//!   `CHECK` filled here by hand — its halfwords, bounds, quotient, carries
//!   and inverses computed from the draw alone — is the fill's, cell for
//!   cell. Every odd draw's `CHECK` is in the data mode (§5.4): its `i` 0,
//!   its coordinate, a full lane `p − 1 − n`, at its port `s + 10`, which an
//!   `OUT1` of another family writes. Every gate and lookup bites on some
//!   one-cell edit;
//! - **the refusals**: each of the plan's, by the rule the page names, the
//!   row's dependent cells recomputed so that nothing else sees it — `k = K`,
//!   a lane `v < 59` split as `v + p`, a sign flipped, two positions swapped,
//!   a two moved, `FAMILY_128` with a two, `FAMILY_64` with nine twos, a
//!   carry's chunk out of its range; and an entry the circuit cannot hold,
//!   refused by the fill.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use checker::{
    channel_sums, check_laws, check_lookup_discharge, check_padding, check_padding_identity,
    violated_lookups, violated_relations, ChannelSum, WitnessRow,
};
use constants::{address_space, challenge_slot, ecall, family, guest_memory, lookup_channel};
use constraints::lookup::{check_discharge, ChannelSpec};
use constraints::memory::check_memory;
use constraints::rx::K;
use constraints::rx_chal::{G128, G64, K128, K64};
use constraints::{family_circuit, CircuitArtifact, PolyAddress};
use field::{Fp, Fp2};
use gkr::{
    eval_gate, gate_values, insert_lookup_challenges, virtual_at_row, BaseLayer, ExternalChallenges,
};
use loader::{ProgramImage, RxRecord, Segment, Slot};
use poly::MultilinearPoly;
use program::rx::{
    binomial_entry, binomial_pieces, ChalCarry, ChalMask, ChalOp, ChalSlot, ChalSums, RxOp,
};
use prover::{Program, ShardRows, ShardSource};
use trace::{DelegationTrace, FrameSlice};

const HEIGHT: u32 = 1 << 16;
/// The call's cycle, its every tuple's address.
const CALL: u64 = 0x5_4321;
/// The call's data pointer, which every control carries.
const DP: u64 = guest_memory::RAM_ORIGIN as u64 + 0x4000;
/// An earlier program's two `TABLE`s, never run, come first: the call's op 0
/// is rpc 2.
const RPC0: u64 = 2;
/// The power block, `α^0 … α^127`, is ops 0 to 127; the root op 128 and the
/// nonce op 129.
const DIM: usize = 128;
const ROOT_OP: usize = DIM;
const ROOT: [u64; 2] = [0x0123_4567_89ab_cdef, 0x0fed_cba9_8765_4321];
const NONCE: u64 = 0x2a;
const SLOTS: usize = 7;
const SUMS: [&str; 8] = ["acc0", "acc1", "s0", "s1", "s2", "sb", "last", "j"];
const VECTORS: &str = include_str!("../../pcs-verify/tests/vectors/shell.txt");

fn f(v: u64) -> Fp {
    Fp::from_u64(v)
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

fn alpha() -> Fp2 {
    fp2(0x9e37_79b9_7f4a_7c15, 3)
}

/// `a^e` by repeated multiplication, beside the power block the call reads.
fn pow(a: Fp2, e: u32) -> Fp2 {
    (0..e).fold(Fp2::ONE, |x, _| x * a)
}

/// `(−1)^sign·(1 + two)`, a position's weight.
fn weight(sign: bool, two: bool) -> Fp {
    let m = f(1 + two as u64);
    if sign {
        -m
    } else {
        m
    }
}

/// Lane 3 of challenge `n`'s stream, which a `CHECK` receives and nothing
/// reads.
fn lane3(n: usize) -> u64 {
    0x1_0000_0000 + n as u64
}

/// Challenge `n`'s coordinate, and whether its `CHECK` takes it in the data
/// mode: an even draw's `n`, its op's `i`; an odd draw's a full lane,
/// `p − 1 − n`, at its port.
fn coordinate(n: usize) -> (u64, bool) {
    match n % 2 {
        0 => (n as u64, false),
        _ => ((Fp::MINUS_ONE - f(n as u64)).to_u64(), true),
    }
}

// ---------------------------------------------------------------------------
// The draws
// ---------------------------------------------------------------------------

/// One accepted draw of the vectors: its family, its lanes, its quotient
/// `k`, and its member, `signs`, `support` and `twos`.
#[derive(Clone, Debug)]
struct Draw {
    fam64: bool,
    lanes: [u64; 3],
    k: u64,
    signs: u64,
    support: Vec<u32>,
    twos: Vec<u32>,
}

impl Draw {
    /// Position `k`, counted from 1: its column, its sign, whether it is a
    /// two, and the twos through it where it is one, else 0.
    fn at(&self, k: usize) -> (u32, bool, bool, u32) {
        let two = self.twos.contains(&(k as u32 - 1));
        let count = self.twos.iter().filter(|e| (**e as usize) < k).count() as u32;
        (
            self.support[k - 1],
            (self.signs >> (k - 1)) & 1 == 1,
            two,
            if two { count } else { 0 },
        )
    }

    /// The rank's sums `s0 s1 s2`: each position's `RX_BINOMIAL` pieces,
    /// added.
    fn rank_sums(&self) -> [u64; 3] {
        let mut s = [0u64; 3];
        for k in 1..=self.support.len() {
            let (c, _, _, j) = self.at(k);
            let pieces = binomial_pieces(binomial_entry(self.fam64, k as u32, c, j));
            for (s, piece) in s.iter_mut().zip(pieces) {
                *s += piece;
            }
        }
        s
    }

    /// `c(α) = Σ_k (−1)^{sign_k}·m_k·α^{c_k}`, evaluated directly.
    fn value(&self, a: Fp2) -> Fp2 {
        (1..=self.support.len()).fold(Fp2::ZERO, |acc, k| {
            let (c, sign, two, _) = self.at(k);
            acc + pow(a, c) * weight(sign, two)
        })
    }
}

/// The vectors' draw lines, each split.
fn lines() -> Vec<Vec<&'static str>> {
    VECTORS
        .lines()
        .filter(|l| l.starts_with("draw "))
        .map(|l| l.split_whitespace().collect())
        .collect()
}

fn list(s: &str) -> Vec<u32> {
    match s {
        "-" => Vec::new(),
        _ => s.split(',').map(|x| x.parse().expect("a number")).collect(),
    }
}

/// Every accepted draw of the vectors, in their order.
fn draws() -> Vec<Draw> {
    lines()
        .into_iter()
        .filter(|w| w[5] != "refuse")
        .map(|w| Draw {
            fam64: w[1] == "FAMILY_64",
            lanes: [w[2], w[3], w[4]].map(|x| x.parse().expect("a lane")),
            k: w[5].parse().expect("a quotient below 2^64"),
            signs: w[7].parse().expect("the signs"),
            support: list(w[8]),
            twos: list(w[9]),
        })
        .collect()
}

/// The lanes of the vectors' first `FAMILY_128` refusal, `N = K·|C_0|`: the
/// line after the last accepted index, `K·|C_0| − 1`, whose `l0` is one less.
fn boundary() -> [u64; 3] {
    let lines: Vec<Vec<&str>> = lines()
        .into_iter()
        .filter(|w| w[1] == "FAMILY_128")
        .collect();
    let at = lines
        .iter()
        .position(|w| w[5] == "refuse")
        .expect("a refusal");
    let (last, refused) = (&lines[at - 1], &lines[at]);
    assert_eq!(
        last[5],
        (K128 - 1).to_string(),
        "the line before is K·|C_0| − 1"
    );
    let lane = |w: &[&str], i: usize| -> u64 { w[i].parse().expect("a lane") };
    let lanes = [2, 3, 4].map(|i| lane(refused, i));
    assert_eq!(
        lanes,
        [lane(last, 2) + 1, lane(last, 3), lane(last, 4)],
        "one more than K·|C_0| − 1"
    );
    lanes
}

/// The `n`-th draw of a family, the first that is neither an end of the
/// index nor at a lane's boundary when `n` is past them.
fn nth(draws: &[Draw], fam64: bool, n: usize) -> usize {
    let at: Vec<usize> = (0..draws.len())
        .filter(|i| draws[*i].fam64 == fam64)
        .collect();
    at[n]
}

// ---------------------------------------------------------------------------
// The call
// ---------------------------------------------------------------------------

/// The call as the executor runs it: its ops, its entries, what the other
/// families hold of it, and each challenge's first `PICK` and `CHECK`.
struct Call {
    ops: Vec<ChalOp>,
    entries: DelegationTrace,
    /// The `RX` tuples other families write that the call's rows read: the
    /// `TABLE`s' ports, and each `CHECK`'s stream lanes.
    theirs_written: Vec<[u64; 5]>,
    /// The `RX` tuples other families read that the call's rows write: each
    /// `CHECK`'s `u` and `c(α)`'s ports.
    theirs_read: Vec<[u64; 5]>,
    challenges: Vec<(usize, usize)>,
}

fn carry(
    i: usize,
    sums: ChalSums,
    reads: [[u64; 2]; SLOTS],
    slots: [ChalSlot; SLOTS],
    lanes: [u64; 4],
    k: u64,
    ic: u64,
) -> ChalCarry {
    ChalCarry {
        i: i as u64,
        rpc: RPC0 + i as u64,
        dp: DP,
        sums,
        reads,
        slots,
        lanes,
        k,
        ic,
    }
}

/// The call's ops and entries (`docs/spec/rx.md` §2.4, §7): the `TABLE`s,
/// then each draw's challenge, its `PICK`s reading the power block and its
/// `CHECK` the root and the nonce.
fn call(draws: &[Draw]) -> Call {
    let rx = address_space::RX as u64;
    let powers: Vec<Fp2> = (0..DIM as u32).map(|c| pow(alpha(), c)).collect();
    let root = fp2(ROOT[0], ROOT[1]);
    let mut t = DelegationTrace::new(family::RX_CHAL, HEIGHT, 0);
    let mut ops = Vec::new();
    let (mut theirs_written, mut theirs_read, mut challenges) =
        (Vec::new(), Vec::new(), Vec::new());

    let table = ChalMask {
        table: true,
        ..ChalMask::default()
    };
    let values: Vec<Fp2> = powers
        .iter()
        .copied()
        .chain([root, fp2(NONCE, 0)])
        .collect();
    for (i, v) in values.iter().enumerate() {
        ops.push(ChalOp {
            mask: table.pack(),
            ..ChalOp::default()
        });
        let reads = [pair(*v); SLOTS];
        let entry = carry(
            i,
            ChalSums::default(),
            reads,
            Default::default(),
            [0; 4],
            0,
            0,
        );
        t.push(CALL, 0, &[], &entry.to_carry());
        for (j, c) in pair(*v).into_iter().enumerate() {
            theirs_written.push([rx, CALL, K * i as u64 + 8 + j as u64, c, 0]);
        }
    }

    for (n, d) in draws.iter().enumerate() {
        let s = d.support.len();
        let first = ops.len();
        let mut sums = ChalSums::START;
        let mut acc = Fp2::ZERO;
        for r in 0..s.div_ceil(SLOTS) {
            let i = ops.len();
            let used = (s - SLOTS * r).min(SLOTS);
            let sums_in = sums;
            let mut slots = [ChalSlot::default(); SLOTS];
            // An unused slot reads the block's entry 0.
            let mut reads = [pair(powers[0]); SLOTS];
            for q in 0..used {
                let k = SLOTS * r + q + 1;
                let (c, sign, two, j) = d.at(k);
                slots[q] = ChalSlot {
                    c: c as u64,
                    sg: sign,
                    t: two,
                };
                reads[q] = pair(powers[c as usize]);
                acc += powers[c as usize] * weight(sign, two);
                let pieces = binomial_pieces(binomial_entry(d.fam64, k as u32, c, j));
                for (s, piece) in sums.s.iter_mut().zip(pieces) {
                    *s += piece;
                }
                sums.sb += (sign as u64) << (k - 1);
                sums.j += two as u64;
            }
            sums.acc = pair(acc);
            sums.last = slots[SLOTS - 1].c;
            let mask = ChalMask {
                pick: true,
                first: r == 0,
                fam64: d.fam64,
                bin: std::array::from_fn(|q| q < used),
                ..ChalMask::default()
            };
            ops.push(ChalOp {
                mask: mask.pack(),
                d: K * i as u64,
                kb: (SLOTS * r) as u64,
                w: 1 << (SLOTS * r),
                i: 0,
            });
            let entry = carry(i, sums_in, reads, slots, [0; 4], 0, 0);
            t.push(CALL, 0, &[], &entry.to_carry());
        }

        let i = ops.len();
        let (at, data) = coordinate(n);
        let mask = ChalMask {
            k128: !d.fam64,
            k64: d.fam64,
            data,
            ..ChalMask::default()
        };
        ops.push(ChalOp {
            mask: mask.pack(),
            d: K * (i - ROOT_OP) as u64,
            kb: 0,
            w: 0,
            i: if data { 0 } else { at },
        });
        let ic = if data { at } else { 0 };
        let mut slots = [ChalSlot::default(); SLOTS];
        slots[1].c = 1;
        let mut reads = [pair(root); SLOTS];
        reads[1] = [NONCE, 0];
        let lanes = [d.lanes[0], d.lanes[1], d.lanes[2], lane3(n)];
        t.push(
            CALL,
            0,
            &[],
            &carry(i, sums, reads, slots, lanes, d.k, ic).to_carry(),
        );

        // The stream's block: the permutation of `[root, nonce, coordinate,
        // 0, 2, 0, …]`, its input `u = M_E·Y` read by `RX_ROUNDS`' row 0, its
        // output's pairs 0 and 1 written by row 14; a data `CHECK`'s
        // coordinate at its port, an `OUT1`'s.
        let mut u = [Fp::ZERO; 16];
        u[..4].copy_from_slice(&[root.c0, root.c1, f(NONCE), f(at)]);
        u[5] = f(2);
        transcript::external(&mut u);
        let at = K * i as u64;
        if data {
            theirs_written.push([rx, CALL, at + 10, ic, 0]);
        }
        for m in 0..8 {
            let (a, b) = (u[2 * m].to_u64(), u[2 * m + 1].to_u64());
            theirs_read.push([rx, CALL, at + 16 + m as u64, a, b]);
        }
        theirs_written.push([rx, CALL, at + 256, lanes[0], lanes[1]]);
        theirs_written.push([rx, CALL, at + 257, lanes[2], lanes[3]]);
        for (j, c) in pair(acc).into_iter().enumerate() {
            theirs_read.push([rx, CALL, at + 8 + j as u64, c, 0]);
        }
        challenges.push((first, i));
    }
    Call {
        ops,
        entries: t,
        theirs_written,
        theirs_read,
        challenges,
    }
}

/// A program declaring `RX_RUN`, `exit(0)`, whose section holds an earlier
/// program of two `TABLE`s and then the call's ops.
///
/// Its tables and config are derived from the image without the section, as
/// `tests/rx_io.rs`' are: a call of `RX_CHAL` ops alone pairs its ports with
/// ops of other families, which `program::rx_check` holds a program to, and
/// the fill reads the image's programs alone.
fn program(ops: &[ChalOp]) -> Program {
    let (a0, a7) = (10, 17);
    let addi = |rd: u32, rs1: u32, imm: u32| imm << 20 | rs1 << 15 | rd << 7 | 0x13;
    let code = [addi(a7, 0, ecall::EXIT), addi(a0, 0, 0), 0x73];
    let code_at = guest_memory::RAM_ORIGIN;
    let table = ChalOp {
        mask: ChalMask {
            table: true,
            ..ChalMask::default()
        }
        .pack(),
        ..ChalOp::default()
    };
    let earlier: Vec<RxRecord> = vec![RxOp::Chal(table).record(); 2];
    let call: Vec<RxRecord> = ops.iter().map(|o| RxOp::Chal(*o).record()).collect();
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
            rx: vec![earlier, call],
            ..image
        },
        tables,
        config,
    }
}

// ---------------------------------------------------------------------------
// A filled shard
// ---------------------------------------------------------------------------

/// `RX_CHAL`'s filled shard 0, with what a row needs to be judged alone and
/// the channels summed.
struct Shard {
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
    let fill = prover::family_fill(family::RX_CHAL).expect("its fill");
    match fill(&source(program, buffer)) {
        Ok(_) => panic!("the fill accepts it"),
        Err(e) => e,
    }
}

impl Shard {
    /// `buffer` filled, multiplicities counted.
    fn new(program: &Program, buffer: &DelegationTrace) -> Shard {
        let circuit =
            family_circuit(family::RX_CHAL, HEIGHT.trailing_zeros()).expect("its circuit");
        let fill = prover::family_fill(family::RX_CHAL).expect("its fill");
        let mut columns = fill(&source(program, buffer)).unwrap_or_else(|e| panic!("RX_CHAL: {e}"));
        let counts = trace::build_multiplicities(&circuit.artifact, &columns, &circuit.channels)
            .unwrap_or_else(|e| panic!("RX_CHAL: {e}"));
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

    fn cell(&self, row: &[Fp], name: &str) -> Fp {
        row[self.at(name)]
    }

    fn set(&self, row: &mut [Fp], name: &str, v: Fp) {
        row[self.at(name)] = v;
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
        out.sort();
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

    /// Every channel sums to 0 over a nonzero denominator, no tuple
    /// unmatched.
    fn balanced_channels(&self) {
        let base = BaseLayer::new(self.by.clone().into_iter().collect());
        let sums: Vec<ChannelSum> =
            channel_sums(&self.a, &base, &self.specs, &self.ch).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(sums.len(), 4, "RANGE16, DECODER, RX_VALUE and RX_BINOMIAL");
        for s in sums {
            let name = lookup_channel::NAMES[s.channel as usize];
            assert_eq!(s.unmatched, Vec::new(), "{name}: unmatched tuples");
            assert_eq!(s.num, Fp2::ZERO, "{name}: the sum's numerator");
            assert_ne!(s.den, Fp2::ZERO, "{name}: its denominator");
        }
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

    /// The tuples every live row reads and writes in `space`, each side
    /// sorted.
    fn tuples(&self, space: u8) -> (Vec<[u64; 5]>, Vec<[u64; 5]>) {
        let (mut reads, mut writes) = (Vec::new(), Vec::new());
        for r in 0..self.live {
            for (write, t) in self.leaves(&self.row(r)) {
                if t[0] != space as u64 {
                    continue;
                }
                match write {
                    true => writes.push(t),
                    false => reads.push(t),
                }
            }
        }
        reads.sort();
        writes.sort();
        (reads, writes)
    }

    /// What every row's gates give from its sums in, slots and reads: each
    /// slot's `tj_q` and `m_q`, and the sums out (`docs/spec/rx.md` §5.4).
    fn resum(&self, row: &mut [Fp]) {
        let at = |row: &[Fp], name: String| row[self.at(&name)];
        let ai: Vec<Fp> = SUMS.iter().map(|n| at(row, format!("ai_{n}"))).collect();
        let w = self.cell(row, "w");
        let mut acc = Fp2 {
            c0: ai[0],
            c1: ai[1],
        };
        let (mut s, mut sb, mut j) = ([ai[2], ai[3], ai[4]], ai[5], ai[7]);
        let mut twos = ai[7];
        for q in 0..SLOTS {
            let (sg, t) = (at(row, format!("sg_{q}")), at(row, format!("t_{q}")));
            twos += t;
            let m = t - sg - sg - sg * t - sg * t + at(row, format!("bin_{q}"));
            self.set(row, &format!("tj_{q}"), t * twos);
            self.set(row, &format!("m_{q}"), m);
            let p = Fp2 {
                c0: at(row, format!("p_{q}0")),
                c1: at(row, format!("p_{q}1")),
            };
            acc += p * m;
            for (r, s) in s.iter_mut().enumerate() {
                *s += at(row, format!("b{r}_{q}"));
            }
            sb += w * sg * f(1 << q);
            j += t;
        }
        let last = at(row, format!("c_{}", SLOTS - 1));
        let ao = [acc.c0, acc.c1, s[0], s[1], s[2], sb, last, j];
        for (n, v) in SUMS.iter().zip(ao) {
            self.set(row, &format!("ao_{n}"), v);
        }
    }

    /// A `CHECK` row filled by hand (`docs/spec/rx.md` §5.4) from its lanes
    /// as integers below `2^64` (`raw`, each its lane's value or that plus
    /// `p`), lane 3, the quotient `k` and the sums the row reads: the lanes
    /// and their halfwords, the canonical tests and bounds (a bound below
    /// zero where a lane is not canonical), the quotient's halfwords, the
    /// identity's carries — each the floor of its digit's, where a digit does
    /// not divide — and the quotient's inverse below `K`; then the sums out.
    fn hand_check(&self, row: &mut [Fp], raw: [u64; 3], l3: u64, k: u64) {
        let fam64 = self.cell(row, "k64") == Fp::ONE;
        let (g, big_k, scale) = match fam64 {
            false => (G128, K128, 2),
            true => (G64, K64, 1),
        };
        let mut x = [0u64; 29];
        for (j, lane) in raw.into_iter().enumerate() {
            for a in 0..4 {
                x[4 * j + a] = (lane >> (16 * a)) & 0xffff;
            }
            let short = 3 * 0xffff - x[4 * j + 1] - x[4 * j + 2] - x[4 * j + 3];
            let top = short == 0;
            self.set(row, &format!("top_{j}"), f(top as u64));
            let inv = f(short).inverse().unwrap_or(Fp::ZERO);
            self.set(row, &format!("inv_{j}"), inv);
            let bound = f(0xffff) - f(59 * top as u64) - f(x[4 * j]);
            self.set(row, &format!("x_{}", 12 + j), bound);
            let value = f(lane & 0xffff_ffff) + f(lane >> 32) * f(1 << 32);
            self.set(row, &format!("l{j}"), value);
        }
        self.set(row, "l3", f(l3));
        for a in 0..4 {
            x[15 + a] = (k >> (16 * a)) & 0xffff;
        }
        let h: [i128; 6] = std::array::from_fn(|n| (x[2 * n] + (x[2 * n + 1] << 16)) as i128);
        let s: [i128; 3] =
            std::array::from_fn(|r| self.cell(row, &format!("ai_s{r}")).to_u64() as i128);
        let sb = self.cell(row, "ai_sb").to_u64() as i128;
        let nu = [
            h[0] - 59 * h[2] + 3481 * h[4] - sb,
            h[1] - 59 * h[3] + 3481 * h[5],
            h[2] - 118 * h[4],
            h[3] - 118 * h[5],
        ];
        let mut pi = [0i128; 5];
        for a in 0..4 {
            for (j, gj) in g.iter().enumerate() {
                let weight = if (a + j) % 2 == 1 { 1 << 16 } else { 1 };
                pi[(a + j) / 2] += x[15 + a] as i128 * *gj as i128 * weight;
            }
        }
        let mut carry = 0i128;
        for t in 0..5 {
            let nu_t = if t < 4 { nu[t] } else { h[4] };
            let mut e = scale * nu_t + carry;
            if t > 0 {
                e -= pi[t - 1];
            }
            if (1..=3).contains(&t) {
                e -= s[t - 1];
            }
            carry = e >> 32;
            let held = (carry + (1 << 31)) as u64 & 0xffff_ffff;
            x[19 + 2 * t] = held & 0xffff;
            x[20 + 2 * t] = held >> 16;
        }
        for (n, v) in x.iter().enumerate().filter(|(n, _)| !(12..15).contains(n)) {
            self.set(row, &format!("x_{n}"), f(*v));
        }
        let inv_k = (f(k) - f(big_k)).inverse().unwrap_or(Fp::ZERO);
        self.set(row, "inv_k", inv_k);
        self.resum(row);
    }
}

// ---------------------------------------------------------------------------
// The circuit
// ---------------------------------------------------------------------------

/// The circuit at every menu height from `2^16` to its cap: the wire round
/// trip, the laws, the memory rules, both discharge checks and the padding
/// contract. It has none below `RANGE16`'s floor or above `2^20`.
#[test]
fn rx_chal_keeps_every_rule() {
    for vars in [16, 18, 20] {
        let c = family_circuit(family::RX_CHAL, vars)
            .unwrap_or_else(|| panic!("RX_CHAL has a circuit at 2^{vars}"));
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
    for vars in [12, 22] {
        assert!(family_circuit(family::RX_CHAL, vars).is_none(), "2^{vars}");
    }
}

// ---------------------------------------------------------------------------
// The call
// ---------------------------------------------------------------------------

/// Every row of the call and the padding after it holds; every channel sums
/// to 0; the controls balance with the frame row's start and end; the `RX`
/// tuples, the sums from op to op among them, balance with the other
/// families' ends; each `CHECK` sends `c(α)` of its draw's member; and each
/// `CHECK` filled by hand from its draw is the fill's row.
#[test]
fn every_row_holds_and_the_call_balances() {
    let draws = draws();
    let count = |fam64: bool| draws.iter().filter(|d| d.fam64 == fam64).count();
    assert_eq!((count(false), count(true)), (30, 31), "every accepted draw");
    let c = call(&draws);
    let program = program(&c.ops);
    let s = Shard::new(&program, &c.entries);
    assert_eq!(s.live, DIM + 2 + 30 * 6 + 31 * 7);
    for r in (0..s.live + 2).chain([HEIGHT as usize - 1]) {
        let broken = s.refused(&s.row(r), r);
        assert!(broken.is_empty(), "RX_CHAL row {r} breaks {broken:?}");
    }
    s.balanced_channels();

    let n = c.ops.len() as u64;
    let control = address_space::RX_CONTROL as u64;
    let (mut reads, mut writes) = s.tuples(address_space::RX_CONTROL);
    writes.push([control, CALL, 0, RPC0, DP]);
    reads.push([control, CALL, K * n, RPC0 + n, DP]);
    reads.sort();
    writes.sort();
    assert_eq!(reads, writes, "the controls chain from start to end");

    let (mut reads, mut writes) = s.tuples(address_space::RX);
    reads.extend(c.theirs_read.iter().copied());
    writes.extend(c.theirs_written.iter().copied());
    reads.sort();
    writes.sort();
    assert_eq!(
        reads, writes,
        "the call's RX tuples balance with the others'"
    );

    for (i, (d, (_, check))) in draws.iter().zip(&c.challenges).enumerate() {
        let row = s.row(*check);
        let sent = [s.cell(&row, "ai_acc0"), s.cell(&row, "ai_acc1")];
        let direct = d.value(alpha());
        assert_eq!(sent, [direct.c0, direct.c1], "draw {i}: c(α)");
        let mut hand = row.clone();
        s.hand_check(&mut hand, d.lanes, lane3(i), d.k);
        assert_eq!(hand, row, "draw {i}: its CHECK, by hand");
    }
}

/// Every gate and every lookup of `RX_CHAL` bites: some one-cell edit of a
/// sampled row makes it refuse, each committed column but the
/// multiplicities moved by `1`, `−1` and `2^32`. The samples: a `TABLE`, a
/// `FAMILY_128` challenge's first `PICK`, its last with unused slots and its
/// `CHECK`, a `FAMILY_64` `CHECK`, the first padding row, and for each slot
/// the first `PICK` using it whose sign, two or piece is not 0, where moving
/// `bin_q` makes the slot's unused rules see it.
#[test]
fn every_constraint_bites() {
    let draws = draws();
    let c = call(&draws);
    let program = program(&c.ops);
    let s = Shard::new(&program, &c.entries);
    let (first128, check128) = c.challenges[nth(&draws, false, 6)];
    let (_, check64) = c.challenges[nth(&draws, true, 7)];
    let rows: Vec<Vec<Fp>> = (0..s.live).map(|r| s.row(r)).collect();
    let mut samples = BTreeSet::from([0, first128, check128 - 1, check128, check64, s.live]);
    // A data `CHECK` of each family, whichever of the two above is not.
    for fam64 in [false, true] {
        let data = (0..draws.len()).find(|n| draws[*n].fam64 == fam64 && coordinate(*n).1);
        samples.extend(data.map(|n| c.challenges[n].1));
    }
    for q in 0..SLOTS {
        let bin = s.at(&format!("bin_{q}"));
        for name in ["sg", "t", "b0", "b1", "b2"] {
            let cell = s.at(&format!("{name}_{q}"));
            let found =
                (0..s.live).find(|r| rows[*r][bin] == Fp::ONE && rows[*r][cell] != Fp::ZERO);
            samples.extend(found);
        }
    }
    let names: Vec<&String> =
        s.a.memory
            .iter()
            .chain(&s.a.witness)
            .filter(|n| !n.starts_with("mult_"))
            .collect();
    let mut refusing = BTreeSet::new();
    for r in samples {
        let honest = s.row(r);
        for n in &names {
            for by in [Fp::ONE, -Fp::ONE, f(1 << 32)] {
                let mut row = honest.clone();
                row[s.at(n)] += by;
                refusing.extend(s.refused(&row, r));
            }
        }
    }
    let dead: Vec<String> = s.constraints().difference(&refusing).cloned().collect();
    assert!(dead.is_empty(), "no single-cell edit makes {dead:?} refuse");
}

// ---------------------------------------------------------------------------
// The refusals
// ---------------------------------------------------------------------------

/// What the sampler refuses, or a member it does not draw, has no row: each
/// edit below, its dependent cells recomputed so that only the rule it
/// breaks can see it, is refused by the checker's row checks by that rule
/// alone (`docs/spec/rx.md` §5.4, §6.5).
///
/// - `k = K`: the `FAMILY_128` draw of `N = 0` (rank 0, no sign) holding the
///   lanes of `N = K·|C_0|`, the vectors' first refusal, at quotient `K`,
///   which its identity gives: `below`;
/// - the lane `58` split as `58 + p = 2^64 − 1`: the draw of `(58, 0, 0)`
///   reading the sums of index `2^64 − 1`, so its identity holds: the
///   canonical bound, `x_12_range`;
/// - a sign flipped, and a two moved: a `CHECK` reading the sums of the
///   member so changed, against its draw's lanes and quotient: its digits;
/// - two positions swapped, slots 2 and 3 of a `PICK`, with their reads and
///   pieces: slot 3's gap, `x_3_range`;
/// - a `FAMILY_128` slot marked a two: no binomial entry, `binomial_2`;
/// - a `FAMILY_64` `CHECK` reading nine twos: `twos_64`;
/// - a carry's low chunk `2^16` more and its high chunk one less, the carry
///   the same: `x_19_range`.
#[test]
fn the_row_checks_refuse_what_the_sampler_refuses() {
    let draws = draws();
    let c = call(&draws);
    let program = program(&c.ops);
    let s = Shard::new(&program, &c.entries);
    let check_of = |i: usize| c.challenges[i].1;
    let lanes = |d: &Draw| -> [u64; 3] { d.lanes };

    let zero = nth(&draws, false, 0);
    assert_eq!((draws[zero].lanes, draws[zero].k), ([0; 3], 0), "N = 0");
    let mut row = s.row(check_of(zero));
    s.hand_check(&mut row, boundary(), 0, K128);
    assert_eq!(s.refused(&row, check_of(zero)), ["below"]);

    let low = nth(&draws, false, 5);
    assert_eq!(lanes(&draws[low]), [58, 0, 0], "the draw of (58, 0, 0)");
    let mut row = s.row(check_of(low));
    for (n, v) in [
        ("ai_s0", (1 << 32) - 1),
        ("ai_s1", 1),
        ("ai_s2", 0),
        ("ai_sb", (1 << 31) - 1),
    ] {
        s.set(&mut row, n, f(v));
    }
    s.hand_check(&mut row, [u64::MAX, 0, 0], lane3(low), 0);
    assert_eq!(s.cell(&row, "l0"), f(58), "2^64 − 1 is 58 mod p");
    assert_eq!(s.refused(&row, check_of(low)), ["x_12_range"]);

    let some128 = nth(&draws, false, 6);
    let d = &draws[some128];
    let mut row = s.row(check_of(some128));
    s.set(&mut row, "ai_sb", f(d.signs ^ 1));
    s.hand_check(&mut row, d.lanes, lane3(some128), d.k);
    let broken = s.refused(&row, check_of(some128));
    assert!(
        !broken.is_empty() && broken.iter().all(|n| n.starts_with("digit_")),
        "a sign flipped: {broken:?}"
    );

    let some64 = nth(&draws, true, 7);
    let mut moved = draws[some64].clone();
    let free = (0..41).find(|e| !moved.twos.contains(e)).expect("a one");
    moved.twos[0] = free;
    moved.twos.sort();
    let mut row = s.row(check_of(some64));
    for (r, v) in moved.rank_sums().into_iter().enumerate() {
        s.set(&mut row, &format!("ai_s{r}"), f(v));
    }
    let d = &draws[some64];
    s.hand_check(&mut row, d.lanes, lane3(some64), d.k);
    let broken = s.refused(&row, check_of(some64));
    assert!(
        !broken.is_empty() && broken.iter().all(|n| n.starts_with("digit_")),
        "a two moved: {broken:?}"
    );

    let first = c.challenges[some128].0;
    let honest = s.row(first);
    let mut row = honest.clone();
    for name in ["c", "sg", "t"] {
        let (a, b) = (s.at(&format!("{name}_2")), s.at(&format!("{name}_3")));
        row.swap(a, b);
    }
    for j in 0..2 {
        let (a, b) = (s.at(&format!("p_2{j}")), s.at(&format!("p_3{j}")));
        row.swap(a, b);
    }
    let position = |row: &[Fp], q: usize| s.cell(row, &format!("c_{q}"));
    for q in 2..5 {
        let gap = position(&row, q) - position(&row, q - 1) - Fp::ONE;
        s.set(&mut row, &format!("x_{q}"), gap);
    }
    for q in [2, 3] {
        let c = position(&row, q).to_u64() as u32;
        let pieces = binomial_pieces(binomial_entry(false, q as u32 + 1, c, 0));
        for (r, piece) in pieces.into_iter().enumerate() {
            s.set(&mut row, &format!("b{r}_{q}"), f(piece));
        }
    }
    s.resum(&mut row);
    assert_eq!(s.refused(&row, first), ["x_3_range"]);

    let mut row = honest;
    s.set(&mut row, "t_2", Fp::ONE);
    s.resum(&mut row);
    assert_eq!(s.refused(&row, first), ["binomial_2"]);

    let mut row = s.row(check_of(some64));
    assert_eq!(s.cell(&row, "ai_j"), f(10));
    s.set(&mut row, "ai_j", f(9));
    s.resum(&mut row);
    assert_eq!(s.refused(&row, check_of(some64)), ["twos_64"]);

    let mut row = s.row(check_of(some128));
    assert_ne!(
        s.cell(&row, "x_20"),
        Fp::ZERO,
        "y_0 + 2^31 is at least 2^16"
    );
    row[s.at("x_19")] += f(1 << 16);
    row[s.at("x_20")] -= Fp::ONE;
    assert_eq!(s.refused(&row, check_of(some128)), ["x_19_range"]);
}

/// An entry the circuit cannot hold is refused by the fill, naming its cycle,
/// its op and what it breaks: a `CHECK` at quotient `K`, a `CHECK` reading
/// one sign off, a `PICK` whose slots 2 and 3 are swapped, a `FAMILY_128`
/// slot marked a two, and an rpc no `RX_CHAL` op has.
#[test]
fn an_entry_the_circuit_cannot_hold_is_refused_by_the_fill() {
    let draws = draws();
    let c = call(&draws);
    let program = program(&c.ops);
    let (first, check) = c.challenges[nth(&draws, false, 6)];
    let refused = |edit: &dyn Fn(&mut DelegationTrace)| {
        let mut t = c.entries.clone();
        edit(&mut t);
        refusal(&program, &t)
    };

    let e = refused(&|t| t.carry[ChalCarry::K][check] = K128);
    let op = format!("op {check}");
    assert!(
        e.contains(&format!("cycle {CALL}")) && e.contains(&op) && e.contains("not below K"),
        "{e}"
    );

    let e = refused(&|t| t.carry[ChalCarry::SUMS + 5][check] ^= 1);
    assert!(
        e.contains(&op) && e.contains("do not give its lanes' index"),
        "{e}"
    );

    let slot = |q: usize| ChalCarry::SLOTS + 3 * q;
    let e = refused(&|t| {
        let (a, b) = (t.carry[slot(2)][first], t.carry[slot(3)][first]);
        t.carry[slot(2)][first] = b;
        t.carry[slot(3)][first] = a;
    });
    assert!(
        e.contains(&format!("op {first}")) && e.contains("slot 3's position"),
        "{e}"
    );

    let e = refused(&|t| t.carry[slot(2) + 2][first] = 1);
    assert!(e.contains("is no RX_BINOMIAL entry"), "{e}");

    let e = refused(&|t| t.carry[ChalCarry::RPC][check] = 1 << 20);
    assert!(e.contains("no RX_CHAL op has the rpc"), "{e}");

    // `ic` is a data `CHECK`'s alone, and a lane below `p`.
    let constant = c.challenges[(0..draws.len()).find(|n| !coordinate(*n).1).unwrap()].1;
    let e = refused(&|t| t.carry[ChalCarry::IC][constant] = 7);
    assert!(e.contains("carries the coordinate lane 0x7"), "{e}");
    let data = c.challenges[(0..draws.len()).find(|n| coordinate(*n).1).unwrap()].1;
    let e = refused(&|t| t.carry[ChalCarry::IC][data] = u64::MAX);
    assert!(e.contains("carries the coordinate lane"), "{e}");
}
