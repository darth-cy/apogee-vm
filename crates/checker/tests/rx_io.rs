//! `RX_IO` (`docs/spec/rx.md` §5.2) over entries written by hand as the
//! executor records them (§7), without the emulator or a proof, as
//! `tests/rx_arith_rounds.rs` holds `RX_ARITH` and `RX_ROUNDS`:
//!
//! - **the circuit** keeps every rule at every menu height from `2^16`, and
//!   has none below it;
//! - **the call**: a frame and three IO ops. Op 0 starts a fresh state,
//!   squeezes two lanes, loads a lane, takes the constants and a port's lane,
//!   stores the state's lane 12 and sends it to a port, and keeps its
//!   output; op 1 reads it, stores its lane 0 at an absolute address, loads
//!   a lane into lane 9, takes `kb` into lane 13, sends `ka` and permutes; op
//!   2 reads the permutation's output, squeezes its lane 2 and loads six
//!   lanes, the last `p − 1`, the largest canonical lane, which it sends.
//!   Filled by `prover::family_fill`, every row and the padding after them
//!   holds every gate and obligation; `RANGE16` and `DECODER` sum to 0; the
//!   controls chain from the frame's start to its end; the `RX` tuples
//!   balance with the other families' ends — the ports and squeezes an `IN`
//!   op reads, the port an `OUT` op writes, `u` and `P(Y)` — and the RAM
//!   tuples are the words the entries name; every gate and lookup bites on
//!   some one-cell edit;
//! - **the refusals**: a frame whose `ZERO` is not 0, a load's word written
//!   back changed, a lane at or above `p` and a squeeze moved to another slot
//!   are each refused by the checker's row checks alone, by the rule the
//!   page names; and an entry the circuit cannot hold is refused by the fill.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use checker::{
    channel_sums, check_laws, check_lookup_discharge, check_padding, check_padding_identity,
    violated_lookups, violated_relations, ChannelSum, WitnessRow,
};
use constants::delegation::rx::{io as iok, IO_WORDS};
use constants::{address_space, challenge_slot, ecall, family, guest_memory, lookup_channel};
use constraints::lookup::{check_discharge, ChannelSpec};
use constraints::memory::check_memory;
use constraints::rx::K;
use constraints::rx_io::FRAME_MASK_A;
use constraints::{family_circuit, CircuitArtifact, PolyAddress};
use field::{Fp, Fp2};
use gkr::{
    eval_gate, gate_values, insert_lookup_challenges, virtual_at_row, BaseLayer, ExternalChallenges,
};
use loader::{ProgramImage, RxRecord, Segment, Slot};
use poly::MultilinearPoly;
use program::rx::{IoCarry, IoLane, IoMask, IoOp, RxOp};
use prover::{Program, ShardRows, ShardSource};
use trace::{DelegationTrace, FrameSlice, Query};

const HEIGHT: u32 = 1 << 16;
/// The call's cycle, its every tuple's address: `4·CALL` takes the gap's
/// two upper chunks off zero.
const CALL: u64 = 0x5_4321_0123;
/// The frame's address.
const FRAME_AT: u32 = guest_memory::RAM_ORIGIN + 0x1000;
/// The call's data pointer, which every control carries.
const DP: u64 = guest_memory::RAM_ORIGIN as u64 + 0x4000;
/// Op 1's lanes, addressed absolutely.
const ABS_AT: u64 = guest_memory::RAM_ORIGIN as u64 + 0x8000;
/// Op 2's lanes are at `DP + BASE2`.
const BASE2: u64 = 0x40;
/// An earlier program's two ops, never run, come first: the call's op 0 is
/// rpc 2.
const RPC0: u64 = 2;
/// Op 0's constants, a message's tag and length, and op 1's.
const TAG: u64 = 7;
const LEN: u64 = 3;
const KA1: u64 = 0x1111_2222_3333;
const KB1: u64 = 0x4444_5555;
/// The lane op 0 reads at its port `8 + 3`, which an `OUT` op writes.
const PORT: u64 = 0xdead_beef_0000_0001;
/// The lanes op 0 and op 1 load.
const L0: u64 = 0x1234_5678_9abc_def0;
const L1: u64 = 0x0fed_cba9_8765_4321;
/// `p − 1`, the largest canonical lane: every halfword but the lowest all
/// ones, so its top test is 1.
const TOP: u64 = 0xffff_ffff_ffff_ffc4;
/// What a store overwrites: op 0's lane 4 and op 1's lane 0, before.
const OLD4: [u64; 2] = [0x1357_9bdf, 0x2468_ace0];
const OLD10: [u64; 2] = [0xfeed_face, 0xcafe_babe];

fn f(v: u64) -> Fp {
    Fp::from_u64(v)
}

fn fp2(c0: u64, c1: u64) -> Fp2 {
    Fp2 {
        c0: f(c0),
        c1: f(c1),
    }
}

/// A canonical lane's two words.
fn words(lane: Fp) -> [u64; 2] {
    let v = lane.to_u64();
    [v & 0xffff_ffff, v >> 32]
}

/// Op 2's lane `j`, `2 ≤ j < 8`: `p − 1` for the last, arbitrary below.
fn op2_lane(j: usize) -> Fp {
    match j {
        7 => f(TOP),
        _ => f((j as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)),
    }
}

fn op(mask: &IoMask, base: u64, prev: u64, ka: u64, kb: u64) -> IoOp {
    let (mask_a, mask_b) = mask.pack();
    IoOp {
        mask_a,
        mask_b,
        base,
        prev,
        ka,
        kb,
    }
}

/// The call's three ops (`docs/spec/rx.md` §2.3), each in its program's
/// forms (§5.2).
fn ops() -> [(IoMask, IoOp); 3] {
    let none = IoLane::NONE;
    let mut m0 = IoMask {
        fresh: true,
        keep: true,
        ..IoMask::default()
    };
    m0.lanes[0] = IoLane {
        acc: true,
        ar: true,
        sq: true,
        ..none
    };
    m0.lanes[1] = IoLane {
        ka: true,
        ar: true,
        sq: true,
        ..none
    };
    m0.lanes[2] = IoLane {
        kb: true,
        ar: true,
        ..none
    };
    m0.lanes[3] = IoLane {
        pin: true,
        ar: true,
        ..none
    };
    m0.lanes[4] = IoLane {
        acc: true,
        st: true,
        xc: true,
        pout: true,
        ..none
    };
    let mut m1 = IoMask {
        rd: true,
        perm: true,
        abs: true,
        ..IoMask::default()
    };
    m1.lanes[0] = IoLane {
        acc: true,
        st: true,
        xr: true,
        ..none
    };
    m1.lanes[1] = IoLane {
        acc: true,
        ac: true,
        ..none
    };
    m1.lanes[5] = IoLane {
        kb: true,
        ac: true,
        ..none
    };
    m1.lanes[6] = IoLane {
        ka: true,
        pout: true,
        ..none
    };
    let mut m2 = IoMask {
        rd: true,
        ..IoMask::default()
    };
    for lane in &mut m2.lanes[2..] {
        lane.acc = true;
    }
    m2.lanes[2].sq = true;
    m2.lanes[7].pout = true;
    [
        (m0, op(&m0, 0, 0, TAG, LEN)),
        (m1, op(&m1, ABS_AT, K, KA1, KB1)),
        (m2, op(&m2, BASE2, K, 0, 0)),
    ]
}

/// A program declaring `RX_RUN`, `exit(0)`, whose section holds an earlier
/// program of two IO ops and then the call's.
///
/// Its tables and config are derived from the image without the section,
/// as `tests/rx_arith_rounds.rs`' are: the call's ports and states pair with
/// ops of other families, which a program of `RX_IO` ops alone cannot keep
/// (`docs/spec/rx.md` §3.3), and the fill reads the image's programs alone.
fn program() -> Program {
    let (a0, a7) = (10, 17);
    let addi = |rd: u32, rs1: u32, imm: u32| imm << 20 | rs1 << 15 | rd << 7 | 0x13;
    let code = [addi(a7, 0, ecall::EXIT), addi(a0, 0, 0), 0x73];
    let code_at = guest_memory::RAM_ORIGIN;
    let fresh = IoMask {
        fresh: true,
        keep: true,
        ..IoMask::default()
    };
    let earlier: Vec<RxRecord> = (0..2)
        .map(|_| RxOp::Io(op(&fresh, 0, 0, 0, 0)).record())
        .collect();
    let call: Vec<RxRecord> = ops().iter().map(|(_, o)| RxOp::Io(*o).record()).collect();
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

/// The call as the executor runs it: its entries, and what the other
/// families and RAM hold of it.
struct Call {
    entries: DelegationTrace,
    /// The `RX` tuples other families write that the call's rows read: the
    /// port an `OUT` op writes and `P(Y)`, op 1's rounds' output.
    theirs_written: Vec<[u64; 5]>,
    /// The `RX` tuples other families read that the call's rows write: the
    /// ports and squeezes an `IN` op reads, and `u`, op 1's rounds' input.
    theirs_read: Vec<[u64; 5]>,
    ram_reads: Vec<[u64; 5]>,
    ram_writes: Vec<[u64; 5]>,
}

/// A word last written well before the call, the `k`-th accessed.
fn read_ts(k: u64) -> u64 {
    4 * (CALL - 1000 - 37 * k) + k % 4
}

fn tuple(space: u8, addr: u64, ts: u64, x: u64, y: u64) -> [u64; 5] {
    [space as u64, addr, ts, x, y]
}

/// The call's entries (`docs/spec/rx.md` §7): the frame's, its four words and
/// [`IoCarry::FRAME`], then an IO op's each, its accessed lanes' words at
/// `addr + 4w` and its `IoCarry`.
fn call() -> Call {
    let ops = ops();
    let (rx, ram) = (address_space::RX, address_space::RAM);
    let iv = transcript::initial_state();
    // Op 0: the fresh state, lanes 0–3 overwritten.
    let x0 = iv;
    let mut v0 = [Fp::ZERO; 8];
    v0[..5].copy_from_slice(&[f(L0), f(TAG), f(LEN), f(PORT), x0[12]]);
    let mut y0 = x0;
    y0[..4].copy_from_slice(&v0[..4]);
    // Op 1: op 0's output, lanes 9 and 13 overwritten, permuted.
    let x1 = y0;
    let v1 = [
        x1[0],
        f(L1),
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
        f(KB1),
        f(KA1),
        Fp::ZERO,
    ];
    let mut y1 = x1;
    y1[9] = f(L1);
    y1[13] = f(KB1);
    let mut u1 = y1;
    transcript::external(&mut u1);
    // Op 2: op 1's permutation's output, its lanes 2–7 loaded.
    let mut x2 = y1;
    transcript::poseidon2_permute(&mut x2);
    let v2: [Fp; 8] = std::array::from_fn(|j| if j < 2 { Fp::ZERO } else { op2_lane(j) });

    let mut t = DelegationTrace::new(family::RX_IO, HEIGHT, IO_WORDS);
    let (mut ram_reads, mut ram_writes) = (Vec::new(), Vec::new());
    let mut k = 0;
    let mut access = |addr: u64, old: u64, new: u64| {
        k += 1;
        ram_reads.push(tuple(ram, addr, read_ts(k), old, 0));
        ram_writes.push(tuple(ram, addr, 4 * CALL, new, 0));
        Query {
            addr: addr as u32,
            read_ts: read_ts(k),
            read_value: old,
            write_value: new,
        }
    };
    let frame = [RPC0, ops.len() as u64, DP, 0];
    let mut entry: Vec<Query> = (0..4)
        .map(|w| access(FRAME_AT as u64 + 4 * w as u64, frame[w], frame[w]))
        .collect();
    entry.resize(IO_WORDS, Query::ABSENT);
    t.push(CALL, FRAME_AT, &entry, &IoCarry::FRAME.to_carry());

    let states = [x0, x1, x2];
    let values = [v0, v1, v2];
    // A store's words before the call; a load's are its lane's.
    let old = |i: usize, j: usize| match (i, j) {
        (0, 4) => Some(OLD4),
        (1, 0) => Some(OLD10),
        _ => None,
    };
    for (i, (mask, o)) in ops.iter().enumerate() {
        let addr = match mask.abs {
            true => o.base,
            false => o.base + DP,
        };
        let mut entry = vec![Query::ABSENT; IO_WORDS];
        for (j, lane) in mask.lanes.iter().enumerate().filter(|(_, l)| l.acc) {
            let new = words(values[i][j]);
            let before = old(i, j).unwrap_or(new);
            for h in 0..2 {
                let at = addr + 8 * j as u64 + 4 * h as u64;
                entry[2 * j + h] = access(at, before[h], new[h]);
            }
            assert_eq!(lane.st, old(i, j).is_some(), "op {i} stores lane {j}");
        }
        let mut ports = [0; 8];
        if i == 0 {
            ports[3] = PORT;
        }
        let carry = IoCarry {
            i: i as u64,
            rpc: RPC0 + i as u64,
            dp: DP,
            op: true,
            x: states[i].map(|x| x.to_u64()),
            ports,
        };
        t.push(CALL, addr as u32, &entry, &carry.to_carry());
    }

    let at = |i: u64, slot: u64| K * i + slot;
    let mut theirs_read = vec![
        tuple(rx, CALL, at(0, 12), x0[12].to_u64(), 0),
        tuple(rx, CALL, at(0, 272), x0[0].to_u64(), 0),
        tuple(rx, CALL, at(0, 273), x0[1].to_u64(), 0),
        tuple(rx, CALL, at(1, 14), KA1, 0),
        tuple(rx, CALL, at(2, 274), x2[2].to_u64(), 0),
        tuple(rx, CALL, at(2, 15), TOP, 0),
    ];
    let mut theirs_written = vec![tuple(rx, CALL, at(0, 11), PORT, 0)];
    for m in 0..8 {
        let pair = |v: &[Fp; 16]| (v[2 * m].to_u64(), v[2 * m + 1].to_u64());
        let (a, b) = pair(&u1);
        theirs_read.push(tuple(rx, CALL, at(1, 16 + m as u64), a, b));
        let (a, b) = pair(&x2);
        theirs_written.push(tuple(rx, CALL, at(1, 256 + m as u64), a, b));
    }
    Call {
        entries: t,
        theirs_written,
        theirs_read,
        ram_reads,
        ram_writes,
    }
}

// ---------------------------------------------------------------------------
// A filled shard
// ---------------------------------------------------------------------------

/// `RX_IO`'s filled shard 0, with what a row needs to be judged alone and the
/// channels summed.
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
    let fill = prover::family_fill(family::RX_IO).expect("its fill");
    match fill(&source(program, buffer)) {
        Ok(_) => panic!("the fill accepts it"),
        Err(e) => e,
    }
}

impl Shard {
    /// `buffer` filled, multiplicities counted.
    fn new(program: &Program, buffer: &DelegationTrace) -> Shard {
        let circuit = family_circuit(family::RX_IO, HEIGHT.trailing_zeros()).expect("its circuit");
        let fill = prover::family_fill(family::RX_IO).expect("its fill");
        let mut columns = fill(&source(program, buffer)).unwrap_or_else(|e| panic!("RX_IO: {e}"));
        let counts = trace::build_multiplicities(&circuit.artifact, &columns, &circuit.channels)
            .unwrap_or_else(|e| panic!("RX_IO: {e}"));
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

    /// The tuples every live row reads and writes, in `space`.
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
        (reads, writes)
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

    /// Lane `j` of `row` holding the words `lo` and `hi`, read and written
    /// where `read_too`, else written alone: the words, their halfwords, the
    /// lane `v_j` mod `p` and its top test; and where `j` is 0 and the words
    /// read move, `last = K·rv_1` and `end = rv_0 + rv_1`, which every row
    /// computes, and the frame's `cnt`.
    fn set_lane(&self, row: &mut [Fp], j: usize, [lo, hi]: [u64; 2], read_too: bool) {
        for (w, value) in [(2 * j, lo), (2 * j + 1, hi)] {
            row[self.at(&format!("wv_{w}"))] = f(value);
            row[self.at(&format!("h_{w}"))] = f(value >> 16);
            if read_too {
                row[self.at(&format!("rv_{w}"))] = f(value);
            }
        }
        row[self.at(&format!("v_{j}"))] = f(lo) + f(hi) * f(1 << 32);
        let short = 3 * 0xffff - (lo >> 16) - (hi & 0xffff) - (hi >> 16);
        let (inv, top) = match f(short).inverse() {
            Some(i) => (i, Fp::ZERO),
            None => (Fp::ZERO, Fp::ONE),
        };
        row[self.at(&format!("inv_{j}"))] = inv;
        row[self.at(&format!("top_{j}"))] = top;
        if j == 0 && read_too {
            let (prog, count) = (f(lo), f(hi));
            row[self.at("last")] = count * f(K);
            row[self.at("end")] = prog + count;
            if row[self.at("frame")] == Fp::ONE {
                row[self.at("cnt")] = count;
                row[self.at("cnt_c0")] = f(hi >> 16);
            }
        }
    }

    /// `row`'s `Y` and `u` from its `X`, its slots' values and its `ar` and
    /// `ac` bits.
    fn restate(&self, row: &mut [Fp]) {
        let cell = |row: &[Fp], name: String| row[self.at(&name)];
        let mut y: [Fp; 16] = std::array::from_fn(|k| cell(row, format!("x_{k}")));
        for j in 0..8 {
            let v = cell(row, format!("v_{j}"));
            if cell(row, format!("ar_{j}")) == Fp::ONE {
                y[j] = v;
            }
            if cell(row, format!("ac_{j}")) == Fp::ONE {
                y[8 + j] = v;
            }
        }
        let mut u = y;
        transcript::external(&mut u);
        for k in 0..16 {
            row[self.at(&format!("y_{k}"))] = y[k];
            row[self.at(&format!("u_{k}"))] = u[k];
        }
    }
}

// ---------------------------------------------------------------------------
// The circuit
// ---------------------------------------------------------------------------

/// The circuit at every menu height from `2^16`: the wire round trip, the
/// laws, the memory rules, both discharge checks and the padding contract.
/// It has none below `RANGE16`'s floor.
#[test]
fn rx_io_keeps_every_rule() {
    for vars in [16, 18, 20, 22] {
        let c = family_circuit(family::RX_IO, vars)
            .unwrap_or_else(|| panic!("RX_IO has a circuit at 2^{vars}"));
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
    assert!(family_circuit(family::RX_IO, 12).is_none());
    assert_eq!(IoMask::FRAME.pack(), (FRAME_MASK_A, 0), "frame_masks");
}

// ---------------------------------------------------------------------------
// The call
// ---------------------------------------------------------------------------

/// Every row of the call and the padding after it holds; both channels sum
/// to 0; the controls balance alone; the `RX` tuples balance with the other
/// families' ends; and the RAM and anchor tuples are what the entries name.
#[test]
fn every_row_holds_and_the_call_balances() {
    let program = program();
    let c = call();
    let s = Shard::new(&program, &c.entries);
    assert_eq!(s.live, 4, "the frame's row and an op's each");
    for r in (0..s.live + 2).chain([HEIGHT as usize - 1]) {
        let broken = s.refused(&s.row(r), r);
        assert!(broken.is_empty(), "RX_IO row {r} breaks {broken:?}");
    }
    s.balanced_channels();
    // Op 2's last lane is `p − 1`: its top test is 1, and it holds.
    assert_eq!(s.row(3)[s.at("top_7")], Fp::ONE);

    let (reads, writes) = s.tuples(address_space::RX_CONTROL);
    let (mut reads, mut writes) = (reads, writes);
    reads.sort();
    writes.sort();
    assert_eq!(reads.len(), 4, "a control an op and the frame's end");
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

    let (mut reads, mut writes) = s.tuples(address_space::RAM);
    let (mut want_reads, mut want_writes) = (c.ram_reads.clone(), c.ram_writes.clone());
    for v in [&mut reads, &mut writes, &mut want_reads, &mut want_writes] {
        v.sort();
    }
    assert_eq!(reads, want_reads, "the words read where they were");
    assert_eq!(writes, want_writes, "the words written at 4·call");

    let anchor = [
        address_space::DELEGATION as u64,
        FRAME_AT as u64,
        CALL,
        ecall::RX_RUN as u64,
        0,
    ];
    assert_eq!(
        s.tuples(address_space::DELEGATION),
        (vec![anchor], Vec::new()),
        "the frame row reads its anchor"
    );
}

/// Every gate and every lookup of `RX_IO` bites: some one-cell edit of the
/// frame's row, an op's or the first padding row makes it refuse, each
/// committed column but the multiplicities moved by `1`, `−1` and `2^32`.
#[test]
fn every_constraint_bites() {
    let program = program();
    let s = Shard::new(&program, &call().entries);
    let names: Vec<&String> =
        s.a.memory
            .iter()
            .chain(&s.a.witness)
            .filter(|n| !n.starts_with("mult_"))
            .collect();
    let mut refusing = BTreeSet::new();
    for r in 0..=s.live {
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

/// What the executor refuses has no row: each edit below, its dependent
/// cells recomputed so that only the rule it breaks can see it, is refused
/// by the checker's row checks by that rule alone (`docs/spec/rx.md` §4.1,
/// §5.2).
///
/// - the frame's `ZERO` 1, its lane 1 `DATA + 2^32`: `zero_rule`;
/// - op 2's load of lane 2 writing back its low word one more than it read:
///   `write_back_4`;
/// - op 0's load of lane 0 holding the words of `p`, its lane 0 mod `p`: the
///   canonical bound, `canonical_0`;
/// - op 0's squeeze moved from slot 0 to slot 2: the packing, `mask_a_bits`;
///   and with its mask packed again, the program table, `decode_row`.
#[test]
fn the_row_checks_refuse_what_the_executor_refuses() {
    let program = program();
    let s = Shard::new(&program, &call().entries);

    let mut row = s.row(0);
    assert_eq!(row[s.at("frame")], Fp::ONE, "row 0 is the frame's");
    s.set_lane(&mut row, 1, [DP, 1], true);
    assert_eq!(s.refused(&row, 0), ["zero_rule"]);

    let mut row = s.row(3);
    let lane = words(op2_lane(2));
    s.set_lane(&mut row, 2, [lane[0] + 1, lane[1]], false);
    assert_eq!(s.refused(&row, 3), ["write_back_4"]);

    let mut row = s.row(1);
    s.set_lane(&mut row, 0, [0xffff_ffc5, 0xffff_ffff], true);
    assert_eq!(row[s.at("v_0")], Fp::ZERO, "the words of p are 0 mod p");
    s.restate(&mut row);
    assert_eq!(s.refused(&row, 1), ["canonical_0"]);

    let mut row = s.row(1);
    assert_eq!(row[s.at("sq_0")], Fp::ONE, "op 0 squeezes lane 0");
    assert_eq!(row[s.at("sq_2")], Fp::ZERO);
    row[s.at("sq_0")] = Fp::ZERO;
    row[s.at("sq_2")] = Fp::ONE;
    assert_eq!(s.refused(&row, 1), ["mask_a_bits"]);
    let moved = |j: u32| f(1 << (iok::LANES_A + iok::LANE_BITS * j + iok::SQ));
    row[s.at("mask_a")] += moved(2) - moved(0);
    assert_eq!(s.refused(&row, 1), ["decode_row"]);
}

/// An entry the circuit cannot hold is refused by the fill, naming its cycle
/// and what it breaks: the frame's `ZERO` 1, its `COUNT` `2^20`, a load
/// writing back a word it did not read, a loaded lane at or above `p`, an op
/// whose rpc names a fresh op though its state is not the initial one, and
/// an rpc no `RX_IO` op has.
#[test]
fn an_entry_the_circuit_cannot_hold_is_refused_by_the_fill() {
    let program = program();
    let honest = call().entries;
    let cycle = format!("cycle {CALL}");

    let mut t = honest.clone();
    t.words[3].read_value[0] = 1;
    t.words[3].write_value[0] = 1;
    let e = refusal(&program, &t);
    assert!(e.contains(&cycle) && e.contains("ZERO is 1"), "{e}");

    let mut t = honest.clone();
    t.words[1].read_value[0] = 1 << 20;
    t.words[1].write_value[0] = 1 << 20;
    let e = refusal(&program, &t);
    assert!(e.contains("not below 2^20"), "{e}");

    let mut t = honest.clone();
    t.words[4].write_value[3] += 1;
    let e = refusal(&program, &t);
    assert!(e.contains("op 2") && e.contains("not what it read"), "{e}");

    let mut t = honest.clone();
    for (w, v) in [(0, 0xffff_ffc5), (1, 0xffff_ffff)] {
        t.words[w].read_value[1] = v;
        t.words[w].write_value[1] = v;
    }
    let e = refusal(&program, &t);
    assert!(e.contains("op 0") && e.contains("at or above p"), "{e}");

    // Op 1 at rpc 0, the earlier program's first op, which reads a fresh
    // state: op 1 carries op 0's output.
    let mut t = honest.clone();
    t.carry[IoCarry::RPC][2] = 0;
    let e = refusal(&program, &t);
    assert!(e.contains("op 1") && e.contains("fresh state"), "{e}");

    let mut t = honest;
    t.carry[IoCarry::RPC][2] = 1 << 20;
    let e = refusal(&program, &t);
    assert!(e.contains("no RX_IO op has the rpc"), "{e}");
}
