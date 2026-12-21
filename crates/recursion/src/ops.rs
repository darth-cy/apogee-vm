//! The op list, the verifier compiler's third back end
//! (`docs/spec/recursion.md` §6.7): W's verification as ops over BN254's
//! `Fr`, each one R1CS pattern, for the circuit a Groth16 proof attests
//! (`docs/spec/proof.md` §10.5).
//!
//! [`Ops`] implements the [`Builder`] under P2BN254, the one suite W's proof
//! is under (`docs/spec/transcript.md` §6). A value is two wires, `c0` and
//! `c1`. A wire holds an integer below a bound the back end tracks, in bits:
//! a representative of an `F_p` element, reduced only where a product would
//! pass [`LIMIT`] bits, where a lane must be canonical, absorbed or read as
//! bytes, and where a value many products take is made, once rather than at
//! each product (`Ops::reduce`). The back end decides every reduction and
//! range check, so the list's reader maps each op to its constraints and
//! decides nothing.
//! [`eval`] is the list's reference: every wire a witness gives, or the
//! first op that refuses it.

use std::collections::{BTreeMap, BTreeSet};

use constants::guest_memory::{PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use constants::transcript_tags::NODE_SEAL;
use field::{Fp, Fp2, Fr, A64_C5 as P};
use pcs_verify::sample::Family;
use transcript::{poseidon2_bn254_permute, Tag, P2BN254_PROTOCOL_ID, RATE, WIDTH};
use verifier_core::wrap::{FIXED_LANES, INPUT_LANES, IN_LANES, JOURNAL_LANES, OUT_LANES};

use crate::builder::{At, Builder, Class, Lane, Ledger, Saved, LANE_BYTES};

pub mod akita;
mod sample;
pub mod statement;

/// A wire: the value an op defines, numbered from 0 in the list's order.
pub type Wire = u32;

/// An op. Op `i` defines [`Op::outs`] wires, numbered on from those the ops
/// before it define; an operand names an earlier wire. A check refuses the
/// witness where it fails; a hint is a value the ops after it hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    /// The constant `k`.
    Const(Fr),
    /// Lane `j` of the proof's data, as the witness gives it.
    Input(u32),
    /// Lane `j` of W's record (`verifier_core::wrap`, W17), as the witness
    /// gives it: what the circuit unpacks and hashes into `d`.
    Record(u32),
    Add(Wire, Wire),
    Sub(Wire, Wire),
    Mul(Wire, Wire),
    /// A hint: `⌊a/b⌋` of the canonical values, `b` a nonzero constant below
    /// `2^64`.
    Div(Wire, Wire),
    /// A hint: `a⁻¹ mod p` of `a mod p`, 0 for 0.
    Inv(Wire),
    /// Checks `a < 2^bits`, `a`'s canonical value.
    Range(Wire, u32),
    /// Checks `a = b`.
    Equal(Wire, Wire),
    /// Poseidon2-BN254 of `(a, b, c)`: three wires.
    Perm(Wire, Wire, Wire),
    /// `a mod 2^127` and `⌊a/2^127⌋`: two wires, checked their sum
    /// `lo + 2^127·hi` is `a` and below `r`, each below `2^127`.
    Halves(Wire),
    /// `Σ k·a` over its terms `(a, k)`, each `k` a constant below `2^64`.
    Lin(Vec<(Wire, u64)>),
}

impl Op {
    /// The wires it defines.
    pub fn outs(&self) -> u32 {
        match self {
            Op::Range(..) | Op::Equal(..) => 0,
            Op::Perm(..) => 3,
            Op::Halves(_) => 2,
            _ => 1,
        }
    }

    /// Its code and operands: equal for equal ops but constants.
    fn key(&self) -> [u32; 4] {
        match *self {
            Op::Const(_) | Op::Input(_) | Op::Record(_) | Op::Lin(_) => [u32::MAX; 4],
            Op::Add(a, b) => [3, a, b, 0],
            Op::Sub(a, b) => [4, a, b, 0],
            Op::Mul(a, b) => [5, a, b, 0],
            Op::Div(a, b) => [6, a, b, 0],
            Op::Inv(a) => [7, a, 0, 0],
            Op::Range(a, bits) => [8, a, bits, 0],
            Op::Equal(a, b) => [9, a, b, 0],
            Op::Perm(a, b, c) => [10, a, b, c],
            Op::Halves(a) => [11, a, 0, 0],
        }
    }

    /// The op over `f` of each wire it reads.
    fn map(self, f: impl Fn(Wire) -> Wire) -> Op {
        match self {
            Op::Add(a, b) => Op::Add(f(a), f(b)),
            Op::Sub(a, b) => Op::Sub(f(a), f(b)),
            Op::Mul(a, b) => Op::Mul(f(a), f(b)),
            Op::Div(a, b) => Op::Div(f(a), f(b)),
            Op::Inv(a) => Op::Inv(f(a)),
            Op::Range(a, bits) => Op::Range(f(a), bits),
            Op::Equal(a, b) => Op::Equal(f(a), f(b)),
            Op::Perm(a, b, c) => Op::Perm(f(a), f(b), f(c)),
            Op::Halves(a) => Op::Halves(f(a)),
            Op::Lin(terms) => Op::Lin(terms.into_iter().map(|(a, k)| (f(a), k)).collect()),
            op @ (Op::Const(_) | Op::Input(_) | Op::Record(_)) => op,
        }
    }

    /// The wires it reads.
    fn operands(&self) -> Vec<Wire> {
        if let Op::Lin(terms) = self {
            return terms.iter().map(|t| t.0).collect();
        }
        match self.key() {
            [8, a, ..] | [7 | 11, a, ..] => vec![a],
            [10, a, b, c] => vec![a, b, c],
            [u32::MAX, ..] => vec![],
            [_, a, b, _] => vec![a, b],
        }
    }
}

/// The list's file begins with these 16 bytes, then its op count, a `u32`.
pub const MAGIC: &[u8; 16] = b"apogee-ops/v1\0\0\0";

/// The list's file: [`MAGIC`], the op count, then each op as its code
/// byte, its `u32` operands and its constant, little-endian; a `LIN` as its
/// code, 12, its term count, a `u32`, and each term's wire and constant, a
/// `u32` and a `u64`.
pub fn encode(ops: &[Op]) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    out.extend((ops.len() as u32).to_le_bytes());
    for op in ops {
        if let Op::Lin(terms) = op {
            out.push(12);
            out.extend((terms.len() as u32).to_le_bytes());
            for &(w, k) in terms {
                out.extend(w.to_le_bytes().into_iter().chain(k.to_le_bytes()));
            }
            continue;
        }
        let (code, words, k) = match *op {
            Op::Const(k) => (0u8, vec![], Some(k)),
            Op::Input(j) => (1, vec![j], None),
            Op::Record(j) => (2, vec![j], None),
            Op::Add(a, b) => (3, vec![a, b], None),
            Op::Sub(a, b) => (4, vec![a, b], None),
            Op::Mul(a, b) => (5, vec![a, b], None),
            Op::Div(a, b) => (6, vec![a, b], None),
            Op::Inv(a) => (7, vec![a], None),
            Op::Range(a, bits) => (8, vec![a, bits], None),
            Op::Equal(a, b) => (9, vec![a, b], None),
            Op::Perm(a, b, c) => (10, vec![a, b, c], None),
            Op::Halves(a) => (11, vec![a], None),
            Op::Lin(_) => unreachable!("a LIN is written above"),
        };
        out.push(code);
        out.extend(words.iter().flat_map(|w| w.to_le_bytes()));
        out.extend(k.map(Fr::to_bytes).into_iter().flatten());
    }
    out
}

/// The ops [`encode`] wrote, or `None` for any other bytes: an unknown code,
/// a constant at or above `r`, an operand that names no earlier wire, a
/// divisor not a nonzero constant below `2^64`, or bytes left over.
pub fn decode(bytes: &[u8]) -> Option<Vec<Op>> {
    let mut at = bytes.strip_prefix(MAGIC)?;
    let mut take = |n: usize| {
        let (head, rest) = at.split_at_checked(n)?;
        at = rest;
        Some(head)
    };
    let word = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("4 bytes"));
    let count = word(take(4)?);
    let (mut ops, mut wires, mut small) = (Vec::new(), 0u32, BTreeSet::new());
    for _ in 0..count {
        let code = take(1)?[0];
        if code == 12 {
            let n = word(take(4)?) as usize;
            let terms: Vec<(Wire, u64)> = (take(12 * n)?.chunks(12))
                .map(|t| {
                    (
                        word(&t[..4]),
                        u64::from_le_bytes(t[4..].try_into().expect("8")),
                    )
                })
                .collect();
            if terms.iter().any(|t| t.0 >= wires) {
                return None;
            }
            wires += 1;
            ops.push(Op::Lin(terms));
            continue;
        }
        let n = [0usize, 1, 1, 2, 2, 2, 2, 1, 2, 2, 3, 1].get(code as usize)?;
        let w: Vec<u32> = take(4 * n)?.chunks(4).map(word).collect();
        let op = match code {
            0 => Op::Const(Fr::from_bytes(take(32)?.try_into().ok()?)?),
            1 => Op::Input(w[0]),
            2 => Op::Record(w[0]),
            3 => Op::Add(w[0], w[1]),
            4 => Op::Sub(w[0], w[1]),
            5 => Op::Mul(w[0], w[1]),
            6 => Op::Div(w[0], w[1]),
            7 => Op::Inv(w[0]),
            8 => Op::Range(w[0], w[1]),
            9 => Op::Equal(w[0], w[1]),
            10 => Op::Perm(w[0], w[1], w[2]),
            _ => Op::Halves(w[0]),
        };
        let operands = match op {
            Op::Const(_) | Op::Input(_) | Op::Record(_) => &w[..0],
            Op::Range(..) => &w[..1],
            _ => &w[..],
        };
        if operands.iter().any(|&x| x >= wires)
            || matches!(op, Op::Div(_, b) if !small.contains(&b))
        {
            return None;
        }
        if let Op::Const(k) = op {
            if k.to_canonical()[1..] == [0; 3] && k != Fr::ZERO {
                small.insert(wires);
            }
        }
        wires += op.outs();
        ops.push(op);
    }
    at.is_empty().then_some(ops)
}

/// The bits a product's operands may hold together (DA2 §3): a few such
/// products summed stay below `r`, above `2^253`.
pub const LIMIT: u32 = 250;

/// The widest bound, in bits, that [`Ops::red`] and [`Ops::hold_zero`] take.
/// With the quotient `q` held below `2^(bits − 63)` and the remainder `rem`
/// below `2^64`, `q·p + rem` stays below `2^253`, under `r`, so `a = q·p +
/// rem`, checked in `Fr`, holds as integers and `rem ≡ a (mod p)` (a zero
/// check's `rem` is 0). At 253 bits a hinted `q` could carry `q·p` past `r`
/// and pass its range check with `rem` of another class. Every `F_p` wire is
/// below `2^251`: [`LIMIT`], and a bit for a difference.
const REDUCIBLE: u32 = 252;

/// A sponge lane's bound: an `Fr` element, never a lane.
const FR: u8 = 255;

/// The wire every list defines first: the constant 0.
const ZERO: Wire = 0;

fn fr(x: u128) -> Fr {
    Fr::from_canonical([x as u64, (x >> 64) as u64, 0, 0]).expect("below 2^128")
}

/// `2^k`, `k < 254`.
fn pow2(k: u32) -> Fr {
    let mut limbs = [0u64; 4];
    limbs[k as usize / 64] = 1 << (k % 64);
    Fr::from_canonical(limbs).expect("below r")
}

/// The least `b` with `x < 2^b`.
fn bitlen(x: Fr) -> u32 {
    let l = x.to_canonical();
    (0..4)
        .rev()
        .find(|&i| l[i] != 0)
        .map_or(0, |i| 64 * i as u32 + 64 - l[i].leading_zeros())
}

/// A value: its `c0` and `c1` wires.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X(pub [Wire; 2]);

/// A P2BN254 sponge over wires (`transcript::p2bn254`): its three `Fr`
/// lanes, its duplex positions, and the lanes it holds until three make an
/// `Fr`.
#[derive(Clone, Debug)]
pub struct Sponge {
    state: [Wire; 3],
    absorbed: u8,
    squeezed: u8,
    held: Vec<Wire>,
    /// The lanes absorbed since `fresh`, while each is a constant: what
    /// [`Builder::key_digest`] digests under A64.
    log: Option<Vec<Fp>>,
}

/// The third back end: a program recorded as an op list.
#[derive(Clone, Debug)]
pub struct Ops {
    ops: Vec<Op>,
    /// Each wire's bound: its value is below `2^bits`.
    bits: Vec<u8>,
    /// Whether each wire is canonical, below `p`.
    canon: Vec<bool>,
    consts: BTreeMap<[u64; 4], Wire>,
    values: BTreeMap<Wire, Fr>,
    /// The data's and the record's lanes read so far, each once.
    lanes: BTreeMap<(bool, u32), Wire>,
    /// Each op's wires, by [`Op::key`]: an op recorded twice is recorded
    /// once.
    memo: BTreeMap<[u32; 4], Vec<Wire>>,
    /// The lanes at the call's data pointer, where a driver lays them.
    frame: Option<Vec<Wire>>,
    /// The data tape's lanes so far ([`Ops::tape`]).
    data: Vec<u64>,
    /// `R`, the node's record, which the list holds between calls in place
    /// of the ledger.
    ledger: Vec<X>,
    /// Each sponge saved, by its lanes: what restoring them restores.
    parked: BTreeMap<Vec<Wire>, Sponge>,
    /// W's record lanes the list is built over ([`Ops::solve_over`]).
    record: Vec<u64>,
    /// The ops solved so far and their wires' values ([`Ops::solve`]).
    solved: (usize, Vec<Fr>),
    /// Each coordinate's member, by its root's, nonce's and index's wires.
    members: BTreeMap<(Wire, Wire, Wire, u32), Vec<Wire>>,
    /// Each reduction's input and quotient, by its output ([`Ops::red`]).
    reduced: BTreeMap<Wire, (Wire, Wire)>,
    /// A reduction's own checks, by [`Op::key`]: each the reduction's
    /// quotient, whose readers need them ([`Ops::whole`]).
    tags: BTreeMap<[u32; 4], Wire>,
    /// Whether [`Ops::finish`] drops what no check needs ([`Ops::whole`]).
    whole: bool,
}

impl Default for Ops {
    fn default() -> Ops {
        Ops::new()
    }
}

impl Ops {
    /// An empty list but [`ZERO`].
    pub fn new() -> Ops {
        let mut o = Ops {
            ops: Vec::new(),
            bits: Vec::new(),
            canon: Vec::new(),
            consts: BTreeMap::new(),
            values: BTreeMap::new(),
            lanes: BTreeMap::new(),
            memo: BTreeMap::new(),
            frame: None,
            data: Vec::new(),
            ledger: Vec::new(),
            parked: BTreeMap::new(),
            record: Vec::new(),
            solved: (0, Vec::new()),
            members: BTreeMap::new(),
            reduced: BTreeMap::new(),
            tags: BTreeMap::new(),
            whole: false,
        };
        o.konst(Fr::ZERO);
        o
    }

    /// W's record lanes, which the list's hints taken from the data tape are
    /// solved over: a list's ops are its class's, whatever they are.
    pub fn solve_over(&mut self, record: Vec<u64>) {
        self.record = record;
    }

    /// `w`'s value over the data tape so far and the record, as [`eval`]
    /// computes it, a check that fails passed over: what a hint the data
    /// tape holds is computed from.
    fn solve(&mut self, w: Wire) -> Fr {
        let (ops, data, record) = (&self.ops, &self.data, &self.record);
        let (next, vals) = &mut self.solved;
        while vals.len() <= w as usize {
            let lane = |xs: &[u64], j: u32| fr(xs.get(j as usize).copied().unwrap_or(0).into());
            let out = match ops[*next] {
                Op::Input(j) => vec![lane(data, j)],
                Op::Record(j) => vec![lane(record, j)],
                ref op => apply(op, |x| vals[x as usize]).unwrap_or_default(),
            };
            vals.extend(out);
            *next += 1;
        }
        vals[w as usize]
    }

    /// The list: after [`Ops::whole`], only what its checks need.
    pub fn finish(self) -> Vec<Op> {
        match self.whole {
            true => needed(self.ops, &self.tags),
            false => self.ops,
        }
    }

    /// The ops recorded so far, all of them: after [`Ops::whole`], the list
    /// [`Ops::finish`] keeps what its checks need of.
    pub fn recorded(&self) -> &[Op] {
        &self.ops
    }

    /// Marks the list W's whole check ([`akita::wrap`]): [`Ops::finish`]
    /// then drops every op no check needs. An op is kept where it is the
    /// constant 0, a lane of the data or the record, or a check, with every
    /// op it reads; but a reduction's own checks, which hold its quotient
    /// and remainder to what its input makes them, are kept only where a
    /// kept op reads its quotient, as every op that reads its remainder or
    /// `q·p` does. Dropped are values nothing kept reads, and the checks of
    /// reductions nothing kept reads: each holds for every value of the
    /// wires kept, its wires given their honest values, so the list accepts
    /// what it did. Its wires are numbered anew, so a wire named before
    /// `finish` names no wire of it.
    pub fn whole(&mut self) {
        self.whole = true;
    }

    /// Records `op`, its wires each below `2^bits`: an op over constants as
    /// the constants it defines, or nothing for a check they pass; an op
    /// recorded before as its wires.
    fn emit(&mut self, op: Op, bits: u32, canon: bool) -> Vec<Wire> {
        let args = op.operands();
        if !args.is_empty() && args.iter().all(|w| self.values.contains_key(w)) {
            match apply(&op, |w| self.values[&w]) {
                Some(out) => return out.into_iter().map(|k| self.konst(k)).collect(),
                None => debug_assert_eq!(op.outs(), 0, "only a check refuses"),
            }
        }
        let (key, outs) = (op.key(), op.outs());
        let memo = key != [u32::MAX; 4];
        if let Some(ws) = self.memo.get(&key).filter(|_| memo) {
            return ws.clone();
        }
        let w = self.bits.len() as Wire;
        let bits = u8::try_from(bits).expect("a bound below 2^255");
        for _ in 0..outs {
            self.bits.push(bits);
            self.canon.push(canon);
        }
        self.ops.push(op);
        let ws: Vec<Wire> = (w..w + outs).collect();
        if memo {
            self.memo.insert(key, ws.clone());
        }
        ws
    }

    fn push(&mut self, op: Op, bits: u32, canon: bool) -> Wire {
        match op {
            Op::Const(_) | Op::Input(_) | Op::Record(_) => {
                let w = self.bits.len() as Wire;
                self.bits
                    .push(u8::try_from(bits).expect("a bound below 2^255"));
                self.canon.push(canon);
                self.ops.push(op);
                w
            }
            _ => self.emit(op, bits, canon)[0],
        }
    }

    fn check(&mut self, op: Op) {
        self.check_for(op, None);
    }

    /// [`Ops::check`], a reduction's own check where `anchor` is its
    /// quotient: what [`Ops::whole`] drops where no op kept reads `anchor`. A
    /// check also recorded for another reason, or of a constant, is kept.
    fn check_for(&mut self, op: Op, anchor: Option<Wire>) {
        debug_assert_eq!(op.outs(), 0, "a check defines no wire");
        let key = op.key();
        let first = !self.memo.contains_key(&key);
        self.emit(op, 0, false);
        match anchor.filter(|a| !self.values.contains_key(a)) {
            Some(a) if first => self.tags.insert(key, a),
            Some(a) if self.tags.get(&key) == Some(&a) => None,
            _ => self.tags.remove(&key),
        };
    }

    fn bits(&self, w: Wire) -> u32 {
        u32::from(self.bits[w as usize])
    }

    /// Holds `x < 2^bits`, which the ops after it may rely on.
    fn below(&mut self, x: Wire, bits: u32) {
        self.below_for(x, bits, None);
    }

    /// [`Ops::below`], a reduction's own check where `anchor` is its
    /// quotient ([`Ops::check_for`]).
    fn below_for(&mut self, x: Wire, bits: u32, anchor: Option<Wire>) {
        self.check_for(Op::Range(x, bits), anchor);
        if bits < self.bits(x) {
            self.bits[x as usize] = bits as u8;
        }
        if bits < 64 {
            self.canon[x as usize] = true;
        }
    }

    fn konst(&mut self, k: Fr) -> Wire {
        if let Some(&w) = self.consts.get(&k.to_canonical()) {
            return w;
        }
        let limbs = k.to_canonical();
        let canon = limbs[1..] == [0; 3] && limbs[0] < P;
        let w = self.push(Op::Const(k), bitlen(k), canon);
        self.consts.insert(limbs, w);
        self.values.insert(w, k);
        w
    }

    fn lane(&mut self, x: Fp) -> Wire {
        self.konst(fr(x.to_u64().into()))
    }

    /// A constant wire's `F_p` value.
    fn known(&self, w: Wire) -> Option<Fp> {
        self.values
            .get(&w)
            .map(|&k| Fp::from_u64(div_small(k, P).1))
    }

    /// A constant wire's `F_p` value, where it is canonical.
    fn fp(&self, w: Wire) -> Option<Fp> {
        let k = self.values.get(&w)?.to_canonical();
        (k[1..] == [0; 3] && k[0] < P).then(|| Fp::from_u64(k[0]))
    }

    /// `a` reduced, below `2^64`: `a = q·p + r`, `q` held below `a`'s bound
    /// over `p` and `r` below `2^64`. `a`'s bound is at most [`REDUCIBLE`]
    /// bits, so `q·p + r` stays below BN254's modulus: the checks hold
    /// `a = q·p + r` over the integers, and so `r ≡ a (mod p)`. They are the
    /// quotient's ([`Ops::check_for`]): an op that reads `r` or `q·p` reads
    /// `q`, and one that reads `q` needs `r`'s check, which holds `q`.
    fn red(&mut self, a: Wire) -> Wire {
        let n = self.bits(a);
        assert!(n <= REDUCIBLE, "a reduced wire is below 2^252");
        if n <= 64 {
            return a;
        }
        let p = self.konst(fr(P.into()));
        let q = self.push(Op::Div(a, p), n - 63, false);
        self.below_for(q, n - 63, Some(q));
        let qp = self.push(Op::Mul(q, p), n, false);
        let r = self.push(Op::Sub(a, qp), 64, false);
        self.below_for(r, 64, Some(q));
        self.reduced.insert(r, (a, q));
        r
    }

    /// `a` canonical: reduced, then held below `p` (`r + 59 < 2^64`).
    fn canonical(&mut self, a: Wire) -> Wire {
        if self.canon[a as usize] {
            return a;
        }
        let r = self.red(a);
        let k = self.konst(fr((1u128 << 64) - u128::from(P)));
        let s = self.push(Op::Add(r, k), 65, false);
        let own = self.reduced.get(&r).map(|&(_, q)| q);
        self.check_for(Op::Range(s, 64), own);
        self.canon[r as usize] = true;
        r
    }

    /// Holds `a ≡ 0 (mod p)`: `a = q·p`, `q` below `a`'s bound over `p`, the
    /// bound at most [`REDUCIBLE`] bits.
    fn hold_zero(&mut self, a: Wire) {
        if a == ZERO {
            return;
        }
        if self.canon[a as usize] {
            return self.check(Op::Equal(a, ZERO));
        }
        let n = self.bits(a);
        assert!(n <= REDUCIBLE, "a wire held to zero is below 2^252");
        let p = self.konst(fr(P.into()));
        let q = self.push(Op::Div(a, p), n.saturating_sub(63).max(1), false);
        self.below(q, n.saturating_sub(63).max(1));
        let qp = self.push(Op::Mul(q, p), n, false);
        self.check(Op::Equal(a, qp));
    }

    /// `a` and `b` made fit `fits`, the larger reduced first.
    fn fit(&mut self, mut a: Wire, mut b: Wire, fits: fn(u32, u32) -> bool) -> (Wire, Wire) {
        while !fits(self.bits(a), self.bits(b)) {
            match self.bits(a) >= self.bits(b) {
                true => a = self.red(a),
                false => b = self.red(b),
            }
        }
        (a, b)
    }

    fn add_w(&mut self, a: Wire, b: Wire) -> Wire {
        if let (Some(x), Some(y)) = (self.fp(a), self.fp(b)) {
            return self.lane(x + y);
        }
        match (a, b) {
            (ZERO, w) | (w, ZERO) => w,
            _ => {
                let (a, b) = self.fit(a, b, |x, y| x.max(y) < LIMIT);
                let bits = self.bits(a).max(self.bits(b)) + 1;
                self.push(Op::Add(a, b), bits, false)
            }
        }
    }

    /// `a − b`, as `a + p·2^s − b` with `p·2^s` above `b`'s bound, so the
    /// integer stays nonnegative: below `2^(1 + max(bits(a), bits(b) + 1,
    /// 64))`, `p·2^s`'s bound at least `p`'s.
    fn sub_w(&mut self, a: Wire, b: Wire) -> Wire {
        if let (Some(x), Some(y)) = (self.fp(a), self.fp(b)) {
            return self.lane(x - y);
        }
        if b == ZERO {
            return a;
        }
        let (a, b) = self.fit(a, b, |x, y| x.max(y) < LIMIT);
        let s = self.bits(b).saturating_sub(63);
        let k = self.konst(fr(P.into()) * pow2(s));
        let bits = self.bits(a).max(self.bits(b) + 1).max(64) + 1;
        let t = self.push(Op::Add(a, k), bits, false);
        self.push(Op::Sub(t, b), bits, false)
    }

    fn mul_w(&mut self, a: Wire, b: Wire) -> Wire {
        if let (Some(x), Some(y)) = (self.fp(a), self.fp(b)) {
            return self.lane(x * y);
        }
        let (x, k) = match (self.fp(a), self.fp(b)) {
            (Some(k), _) => (b, Some(k)),
            (_, Some(k)) => (a, Some(k)),
            _ => (a, None),
        };
        match k {
            Some(Fp::ZERO) => ZERO,
            Some(Fp::ONE) => x,
            // A product by a constant: free, its bound `x`'s and `⌈log2 k⌉`.
            Some(k) => {
                let log = 64 - (k.to_u64() - 1).leading_zeros();
                let x = match self.bits(x) + log > LIMIT {
                    true => self.red(x),
                    false => x,
                };
                let kw = self.lane(k);
                let bits = self.bits(x) + log;
                self.push(Op::Mul(x, kw), bits, false)
            }
            None if a == ZERO || b == ZERO => ZERO,
            None => {
                let (a, b) = self.fit(a, b, |x, y| x + y <= LIMIT);
                let bits = self.bits(a) + self.bits(b);
                self.push(Op::Mul(a, b), bits, false)
            }
        }
    }

    /// `x` below `2^w` cut at bit `s`: its low `s` bits and the rest, each
    /// held below its bound.
    fn cut(&mut self, x: Wire, s: u32, w: u32) -> (Wire, Wire) {
        let k = self.konst(pow2(s));
        let hi = self.push(Op::Div(x, k), w - s, true);
        self.below(hi, w - s);
        let t = self.push(Op::Mul(hi, k), w, false);
        let lo = self.push(Op::Sub(x, t), s, true);
        self.below(lo, s);
        (lo, hi)
    }

    /// A lane where it lies: the proof's data at `dp + c`, or the record's
    /// in W's windows; each read once, held canonical, a record's below
    /// `2^56`.
    fn at(&mut self, at: At) -> Wire {
        if let (At::Dp(c), Some(frame)) = (at, &self.frame) {
            assert_eq!(c % LANE_BYTES, 0, "a lane at dp + {c} is not a whole lane");
            return frame[(c / LANE_BYTES) as usize];
        }
        let key = match at {
            At::Dp(c) if c % LANE_BYTES == 0 => (false, c / LANE_BYTES),
            At::Abs(a) => (true, record_lane(a).expect("W's windows only")),
            At::Dp(c) => panic!("a lane at dp + {c} is not a whole lane"),
        };
        if let Some(&w) = self.lanes.get(&key) {
            return w;
        }
        let w = match key {
            (false, j) => {
                let w = self.push(Op::Input(j), u32::from(FR), false);
                self.below(w, 64);
                self.canonical(w)
            }
            (true, j) => {
                let w = self.push(Op::Record(j), u32::from(FR), false);
                self.below(w, 56);
                w
            }
        };
        self.lanes.insert(key, w);
        w
    }

    fn base_of(&mut self, v: X) -> Wire {
        self.hold_zero(v.0[1]);
        v.0[0]
    }

    fn absorb_lane(&mut self, sp: &mut Sponge, x: Wire) {
        let k = self.fp(x);
        sp.log = sp.log.take().zip(k).map(|(mut log, k)| {
            log.push(k);
            log
        });
        sp.held.push(x);
        if sp.held.len() == 3 {
            self.push_fr(sp);
        }
    }

    /// The held lanes as one `Fr`, `x₀ + 2^64·x₁ + 2^128·x₂`, the missing
    /// ones zero, absorbed into the duplex.
    fn push_fr(&mut self, sp: &mut Sponge) {
        let mut acc = ZERO;
        for (j, x) in std::mem::take(&mut sp.held).into_iter().enumerate() {
            let t = match j {
                0 => x,
                _ => {
                    let k = self.konst(pow2(64 * j as u32));
                    self.push(Op::Mul(x, k), u32::from(FR), false)
                }
            };
            acc = match acc {
                ZERO => t,
                _ => self.push(Op::Add(acc, t), u32::from(FR), false),
            };
        }
        if sp.absorbed == 2 {
            self.permute(sp);
            sp.absorbed = 0;
        }
        sp.state[sp.absorbed as usize] = acc;
        sp.absorbed += 1;
        sp.squeezed = 2;
    }

    fn permute(&mut self, sp: &mut Sponge) {
        let [a, b, c] = sp.state;
        let w = self.emit(Op::Perm(a, b, c), u32::from(FR), false);
        sp.state = [w[0], w[1], w[2]];
    }

    /// The next `Fr`'s halves, `c0` and `c1` of a challenge (each `mod p`
    /// once reduced).
    fn squeeze_pair(&mut self, sp: &mut Sponge) -> [Wire; 2] {
        if !sp.held.is_empty() {
            self.push_fr(sp);
        }
        if sp.squeezed == 2 {
            self.permute(sp);
            sp.squeezed = 0;
        }
        sp.absorbed = 0;
        sp.squeezed += 1;
        sp.log = None;
        let h = self.emit(Op::Halves(sp.state[sp.squeezed as usize - 1]), 127, false);
        [h[0], h[1]]
    }
}

/// The record lane at the absolute address `a`: lane `j` of W's record lies
/// in its input window from byte 8, past the length word and the zero word,
/// and from lane [`IN_LANES`] in its output window.
fn record_lane(a: u32) -> Option<u32> {
    let lane = |origin: u32, n: usize| {
        let off = a.checked_sub(origin + 8)?;
        (off % LANE_BYTES == 0 && off / LANE_BYTES < n as u32).then_some(off / LANE_BYTES)
    };
    lane(PUBLIC_INPUT_ORIGIN, IN_LANES)
        .or_else(|| lane(PUBLIC_OUTPUT_ORIGIN, OUT_LANES).map(|j| j + IN_LANES as u32))
}

/// Where record lane `j` lies ([`record_lane`]'s inverse).
pub fn record_at(j: usize) -> At {
    match j < IN_LANES {
        true => At::Abs(PUBLIC_INPUT_ORIGIN + 8 + LANE_BYTES * j as u32),
        false => At::Abs(PUBLIC_OUTPUT_ORIGIN + 8 + LANE_BYTES * (j - IN_LANES) as u32),
    }
}

impl Ops {
    /// Lays `lanes` at the next call's data pointer.
    pub fn frame(&mut self, lanes: Vec<Wire>) {
        self.frame = Some(lanes);
    }

    /// The data tape's next lane, `x`: a lane of the proof's data, held
    /// canonical.
    pub fn tape(&mut self, x: Fp) -> Wire {
        let w = self.push(Op::Input(self.data.len() as u32), u32::from(FR), false);
        self.data.push(x.to_u64());
        self.below(w, 64);
        self.canonical(w)
    }

    /// The data tape's next lane, `x`, a hint held below `2^bits` and by the
    /// checks after it.
    fn tape_small(&mut self, x: u64, bits: u32) -> Wire {
        let w = self.push(Op::Input(self.data.len() as u32), u32::from(FR), false);
        self.data.push(x);
        self.below(w, bits);
        w
    }

    /// `x` reduced, each coordinate below `2^64` ([`Ops::red`], each at most
    /// [`REDUCIBLE`] bits, as every `F_p` wire is): for a value many products
    /// take, reduced once where it is made rather than with each product
    /// again.
    pub(crate) fn reduce(&mut self, x: X) -> X {
        X(x.0.map(|c| self.red(c)))
    }

    /// `Σ k_j·x_j` of the constants `k`: a `LIN` a coordinate, each term held
    /// below [`LIMIT`] with the rest.
    pub(crate) fn dot(&mut self, k: &[Fp], xs: &[X]) -> X {
        let log = 64 - (k.len() as u64).leading_zeros();
        X([0, 1].map(|c| {
            let (mut terms, mut top) = (Vec::new(), 0);
            for (&k, x) in k.iter().zip(xs) {
                let (k, mut w) = (k.to_u64(), x.0[c]);
                if k == 0 || w == ZERO {
                    continue;
                }
                if self.bits(w) + 64 + log > LIMIT {
                    w = self.red(w);
                }
                top = top.max(self.bits(w) + 64 - k.leading_zeros());
                terms.push((w, k));
            }
            match terms.is_empty() {
                true => ZERO,
                false => self.push(Op::Lin(terms), top + log, false),
            }
        }))
    }

    /// `Σ k·a` in `Fr` over `terms`: a `LIN` a limb of their constants.
    fn fr_lin(&mut self, terms: &[(Wire, Fr)]) -> Wire {
        let mut acc = ZERO;
        for limb in 0..4 {
            let ts: Vec<(Wire, u64)> = (terms.iter())
                .map(|&(w, k)| (w, k.to_canonical()[limb]))
                .filter(|t| t.1 != 0 && t.0 != ZERO)
                .collect();
            if ts.is_empty() {
                continue;
            }
            let mut x = self.push(Op::Lin(ts), u32::from(FR), false);
            if limb > 0 {
                let k = self.konst(pow2(64 * limb as u32));
                x = self.push(Op::Mul(x, k), u32::from(FR), false);
            }
            acc = match acc {
                ZERO => x,
                _ => self.push(Op::Add(acc, x), u32::from(FR), false),
            };
        }
        acc
    }

    /// The data tape: the witness's lanes [`Ops::tape`] took, in order.
    pub fn data(&self) -> &[u64] {
        &self.data
    }

    /// Holds `record` as `R`, where the ledger would seal it.
    pub fn hold(&mut self, record: Vec<X>) {
        self.ledger = record;
    }

    /// `R`, as the list holds it.
    pub fn held(&self) -> &[X] {
        &self.ledger
    }

    /// The wires a sponge absorbs of `lanes`: a blob's lanes as a later call
    /// reads them.
    pub fn lanes_of(&mut self, lanes: &[Lane<X>]) -> Vec<Wire> {
        let mut out = Vec::new();
        for &lane in lanes {
            match lane {
                Lane::Const(x) => out.push(self.lane(x)),
                Lane::Base(v) => {
                    let c = self.base_of(v);
                    out.push(self.canonical(c));
                }
                Lane::Ext(v) => out.extend(v.0.map(|c| self.canonical(c))),
                Lane::Ram(_) => panic!("a blob's lanes are values"),
            }
        }
        out
    }

    /// W's input or output window past its length word, as
    /// `public_io_words` gives it: the zero word, then each of its record
    /// lanes' low and high 32 bits.
    pub fn window(&mut self, output: bool) -> Vec<Wire> {
        let (from, n) = if output {
            (IN_LANES, OUT_LANES)
        } else {
            (0, IN_LANES)
        };
        let mut words = vec![ZERO];
        for j in from..from + n {
            let x = self.at(record_at(j));
            let (lo, hi) = self.cut(x, 32, 56);
            words.extend([lo, hi]);
        }
        words
    }

    /// `x`'s four base-`p` digits, low first, each held canonical, with `x ≡
    /// Σ d_k·p^k (mod r)`: the hinted quotients make each digit, so the
    /// relation holds in `Fr` whatever they are.
    fn digits(&mut self, x: Wire) -> [Wire; 4] {
        let p = self.konst(fr(P.into()));
        let (mut out, mut q) = ([ZERO; 4], x);
        for d in out.iter_mut().take(3) {
            let next = self.push(Op::Div(q, p), u32::from(FR), false);
            let t = self.push(Op::Mul(next, p), u32::from(FR), false);
            let r = self.push(Op::Sub(q, t), 64, false);
            self.below(r, 64);
            *d = self.canonical(r);
            q = next;
        }
        self.below(q, 64);
        out[3] = self.canonical(q);
        out
    }
}

impl Builder for Ops {
    type V = X;
    type Sponge = Sponge;
    type Block = Vec<X>;
    type Powers = sample::Powers;

    fn constant(&mut self, x: Fp2) -> X {
        X([self.lane(x.c0), self.lane(x.c1)])
    }

    fn add(&mut self, a: X, b: X) -> X {
        X([self.add_w(a.0[0], b.0[0]), self.add_w(a.0[1], b.0[1])])
    }

    fn sub(&mut self, a: X, b: X) -> X {
        X([self.sub_w(a.0[0], b.0[0]), self.sub_w(a.0[1], b.0[1])])
    }

    /// `x^p = x₀ − x₁u`: the list reads a value's coordinates, so the
    /// Frobenius is one subtraction, where the default takes 122 products
    /// (63 squarings and 59 multiplications).
    fn conj(&mut self, x: X) -> X {
        X([x.0[0], self.sub_w(ZERO, x.0[1])])
    }

    /// `(a₀ + a₁u)(b₀ + b₁u) = a₀b₀ + 2a₁b₁ + (a₀b₁ + a₁b₀)u`.
    fn mul(&mut self, a: X, b: X) -> X {
        let ([a0, a1], [b0, b1]) = (a.0, b.0);
        let (p00, p11) = (self.mul_w(a0, b0), self.mul_w(a1, b1));
        let two = self.lane(Fp::from_u64(2));
        let p11 = self.mul_w(p11, two);
        let (p01, p10) = (self.mul_w(a0, b1), self.mul_w(a1, b0));
        X([self.add_w(p00, p11), self.add_w(p01, p10)])
    }

    fn muladd(&mut self, a: X, b: X, c: X) -> X {
        let ab = self.mul(a, b);
        self.add(ab, c)
    }

    /// `(a₀ − a₁u)/n`, `n = a₀² − 2a₁²` and its inverse a hint held by
    /// `n·n⁻¹ ≡ 1`, which also refuses `a = 0`.
    fn inv(&mut self, a: X, _: Class) -> X {
        let [a0, a1] = a.0;
        let n = match a1 {
            ZERO => a0,
            _ => {
                let (s, t) = (self.mul_w(a0, a0), self.mul_w(a1, a1));
                let two = self.lane(Fp::from_u64(2));
                let t = self.mul_w(t, two);
                self.sub_w(s, t)
            }
        };
        let m = self.push(Op::Inv(n), 64, false);
        self.below(m, 64);
        let one = self.lane(Fp::ONE);
        let nm = self.mul_w(n, m);
        let d = self.sub_w(nm, one);
        self.hold_zero(d);
        let c1 = match a1 {
            ZERO => ZERO,
            _ => {
                let t = self.mul_w(a1, m);
                self.sub_w(ZERO, t)
            }
        };
        X([self.mul_w(a0, m), c1])
    }

    /// Each coordinate's difference held to 0, but where one is the
    /// other's reduction, which its own checks hold to it (`a = q·p + r`).
    fn assert_eq(&mut self, a: X, b: X, _: Class) -> X {
        for (x, y) in a.0.into_iter().zip(b.0) {
            let reduction = |u, v| self.reduced.get(&u).is_some_and(|&(a, _)| a == v);
            if x != y && !reduction(x, y) && !reduction(y, x) {
                let d = self.sub_w(x, y);
                self.hold_zero(d);
            }
        }
        a
    }

    fn assert_zero(&mut self, a: X, _: Class) -> X {
        a.0.iter().for_each(|&w| self.hold_zero(w));
        a
    }

    fn range(&mut self, a: X, bits: u32, _: Class) -> X {
        let c = self.base_of(a);
        let c = self.canonical(c);
        if bits < 64 {
            self.below(c, bits);
        }
        X([c, ZERO])
    }

    /// The high part, held below `2^(64 − bits)` at once: what the RX back
    /// end leaves a later op owing, the op list holds here.
    fn split(&mut self, a: X, bits: u32, _: Class) -> X {
        let c = self.base_of(a);
        let c = self.canonical(c);
        X([self.cut(c, bits, 64).1, ZERO])
    }

    fn block(&mut self, xs: &[X]) -> Vec<X> {
        xs.to_vec()
    }

    /// A read at a constant index, as every read of W's check is.
    fn read(&mut self, block: &Vec<X>, idx: X, _: Class) -> X {
        let i = self.fp(idx.0[0]).filter(|_| idx.0[1] == ZERO);
        block[i.expect("W's reads index constants").to_u64() as usize]
    }

    fn load(&mut self, at: At, n: usize) -> Vec<X> {
        (0..n).map(|j| X([self.at(at.lane(j)), ZERO])).collect()
    }

    fn load_ext(&mut self, at: At, n: usize) -> Vec<X> {
        (0..n)
            .map(|j| X([self.at(at.lane(2 * j)), self.at(at.lane(2 * j + 1))]))
            .collect()
    }

    fn store(&mut self, _: u32, _: &[X]) {
        panic!("W's verification stores nothing")
    }

    fn fresh(&mut self) -> Sponge {
        let mut id = [0u8; 32];
        id[..P2BN254_PROTOCOL_ID.len()].copy_from_slice(P2BN254_PROTOCOL_ID);
        let capacity = self.konst(Fr::from_bytes(&id).expect("31 bytes are below r"));
        Sponge {
            state: [ZERO, ZERO, capacity],
            absorbed: 0,
            squeezed: 2,
            held: Vec::new(),
            log: Some(Vec::new()),
        }
    }

    fn absorb(&mut self, sp: &mut Sponge, lanes: &[Lane<X>]) {
        for &lane in lanes {
            match lane {
                Lane::Const(x) => {
                    let w = self.lane(x);
                    self.absorb_lane(sp, w);
                }
                Lane::Base(v) => {
                    let c = self.base_of(v);
                    let c = self.canonical(c);
                    self.absorb_lane(sp, c);
                }
                Lane::Ext(v) => {
                    for c in v.0 {
                        let c = self.canonical(c);
                        self.absorb_lane(sp, c);
                    }
                }
                Lane::Ram(at) => {
                    let w = self.at(at);
                    self.absorb_lane(sp, w);
                }
            }
        }
    }

    fn absorb_load(&mut self, sp: &mut Sponge, at: At, n: usize) -> Vec<X> {
        let xs = self.load(at, n);
        xs.iter().for_each(|x| self.absorb_lane(sp, x.0[0]));
        xs
    }

    fn absorb_load_ext(&mut self, sp: &mut Sponge, at: At, n: usize) -> Vec<X> {
        let xs = self.load_ext(at, n);
        xs.iter()
            .for_each(|x| x.0.iter().for_each(|&c| self.absorb_lane(sp, c)));
        xs
    }

    fn challenge(&mut self, sp: &mut Sponge, tag: Tag) -> X {
        let t = self.lane(Fp::from_u64(tag));
        self.absorb_lane(sp, t);
        X(self.squeeze_pair(sp))
    }

    fn digest(&mut self, mut sp: Sponge) -> [X; RATE] {
        let lanes: Vec<Wire> = (0..RATE / 2)
            .flat_map(|_| self.squeeze_pair(&mut sp))
            .collect();
        core::array::from_fn(|j| X([lanes[j], ZERO]))
    }

    /// transcript.md §6.2's 16 lanes: each `Fr`'s four base-`p` digits,
    /// the held lanes, zeros; at `3a + h`. Restoring the lanes restores
    /// `sp`.
    fn save(&mut self, sp: Sponge) -> Saved<X> {
        let mut lanes = [ZERO; WIDTH];
        for (i, &x) in sp.state.iter().enumerate() {
            lanes[4 * i..4 * i + 4].copy_from_slice(&self.digits(x));
        }
        lanes[12..12 + sp.held.len()].copy_from_slice(&sp.held);
        let between = sp.squeezed == 2 || !sp.held.is_empty();
        let saved = Saved {
            lanes: lanes.map(|w| X([w, ZERO])),
            absorbed: 3 * sp.absorbed + sp.held.len() as u8,
            squeezed: if between { RATE as u8 } else { sp.squeezed },
        };
        self.parked.insert(lanes.to_vec(), sp);
        saved
    }

    /// The sponge saved as `saved`'s lanes; lanes no save made, the data's,
    /// as transcript.md §6.2 reads them: `Σ d_k·p^k` each `Fr`, at `3a + h`.
    fn restore(&mut self, saved: &Saved<X>) -> Sponge {
        let lanes: Vec<Wire> = saved.lanes.iter().map(|&x| self.base_of(x)).collect();
        if let Some(sp) = self.parked.get(&lanes) {
            return sp.clone();
        }
        assert_eq!(
            saved.squeezed, RATE as u8,
            "a carried sponge is between absorbs"
        );
        let (a, h) = (saved.absorbed / 3, usize::from(saved.absorbed % 3));
        let p = fr(P.into());
        let state = core::array::from_fn(|i| {
            let (mut acc, mut k) = (lanes[4 * i], p);
            for &d in &lanes[4 * i + 1..4 * i + 4] {
                let kw = self.konst(k);
                let t = self.push(Op::Mul(d, kw), u32::from(FR), false);
                acc = self.push(Op::Add(acc, t), u32::from(FR), false);
                k = k * p;
            }
            acc
        });
        Sponge {
            state,
            absorbed: a,
            squeezed: 2,
            held: lanes[12..12 + h].to_vec(),
            log: None,
        }
    }

    fn restore_load(&mut self, at: At, absorbed: u8, squeezed: u8) -> (Sponge, Saved<X>) {
        let lanes = self.load(at, WIDTH);
        let saved = Saved {
            lanes: core::array::from_fn(|j| lanes[j]),
            absorbed,
            squeezed,
        };
        (self.restore(&saved), saved)
    }

    fn chal_powers(&mut self, family: Family, alpha: X) -> sample::Powers {
        self.powers(family, alpha)
    }

    /// `c(α)` of the member [`Ops::member`] holds to coordinate `i`'s index:
    /// one that refuses the nonce has none, and the list refuses.
    fn chal_eval(&mut self, root: X, nonce: X, i: u32, p: &sample::Powers, _: Class) -> X {
        let e = self.member(root, nonce, i, p.family);
        self.at_powers(&e, p)
    }

    fn chal_eval_at(&mut self, _: X, _: X, _: X, _: &sample::Powers, _: Class) -> X {
        unimplemented!("W's coordinates are constants of its list")
    }

    fn key_digest(&mut self, sp: Sponge) -> [X; RATE] {
        let mut d = crate::native::Duplex::fresh();
        for &x in sp
            .log
            .as_ref()
            .expect("a key's digest is of constant lanes")
        {
            d.absorb(x);
        }
        core::array::from_fn(|_| X([self.lane(d.squeeze()), ZERO]))
    }

    fn sealed(&mut self, kind: u64, lanes: &[Fp]) -> [X; RATE] {
        let xs: Vec<X> = lanes.iter().map(|&x| self.constant(x.into())).collect();
        self.seal(NODE_SEAL, kind, &xs)
    }

    /// No `Σ`: the list holds `R` itself ([`Ops::hold`]).
    fn ledger_load(&mut self, _: &Ledger) -> [X; RATE] {
        [X([ZERO, ZERO]); RATE]
    }

    /// `R` as held, the anchor 0.
    fn ledger_check_at(
        &mut self,
        _: &Ledger,
        _: &[X; RATE],
        _: At,
        n: usize,
        _: Class,
    ) -> (Vec<X>, X) {
        assert_eq!(n, self.ledger.len(), "R, as the list holds it");
        (self.ledger.clone(), X([ZERO, ZERO]))
    }

    fn ledger_store(&mut self, _: &Ledger, record: &[X], _: X) {
        self.ledger = record.to_vec();
    }
}

// -- W's record ---------------------------------------------------------------

/// W's record as the list holds it (`verifier_core::wrap::Record`): its
/// fixed fields' field lanes, each canonical, and its strings' byte lengths.
#[derive(Clone, Debug)]
pub struct RecordWires {
    pub fam: [Wire; RATE],
    pub identity: [Wire; RATE],
    pub rho: Vec<X>,
    pub s: X,
    pub n_in: Wire,
    pub n_out: Wire,
}

impl Ops {
    /// `Record::read`'s checks over W's record lanes: each below `2^56`; the
    /// 62 field lanes of `fam`, the identity, `ρ*` and `s*`, unpacked from
    /// the 72 fixed lanes, each below `p`; the input at most 308 bytes and
    /// the journal at most 16,380; every byte past each string zero.
    pub fn record(&mut self) -> RecordWires {
        let lanes: Vec<Wire> = (0..FIXED_LANES + INPUT_LANES + JOURNAL_LANES)
            .map(|j| self.at(record_at(j)))
            .collect();
        // The fixed lanes' bytes as 63 words of eight: lane j, at byte 7j,
        // is cut where word ⌈7j/8⌉ starts, j mod 8 bytes in, if inside it.
        let mut words = vec![ZERO; 63];
        for (j, &x) in lanes[..FIXED_LANES].iter().enumerate() {
            let pieces = match j % 8 {
                a @ 1..=6 => {
                    let (lo, hi) = self.cut(x, 8 * a as u32, 56);
                    vec![(7 * j, lo), (7 * j + a, hi)]
                }
                _ => vec![(7 * j, x)],
            };
            for (byte, v) in pieces {
                let k = self.konst(pow2(8 * (byte % 8) as u32));
                let t = self.mul_w(v, k);
                words[byte / 8] = self.add_w(words[byte / 8], t);
            }
        }
        // Words 0–61 below p; word 62 the lengths, each a u32.
        let k = self.konst(fr((1u128 << 64) - u128::from(P)));
        for &w in &words[..62] {
            let s = self.push(Op::Add(w, k), 67, false);
            self.check(Op::Range(s, 64));
            (self.bits[w as usize], self.canon[w as usize]) = (64, true);
        }
        let (n_in, n_out) = self.cut(words[62], 32, 64);
        self.at_most(n_in, 7 * INPUT_LANES as u64, 9);
        self.at_most(n_out, 16_380, 14);
        self.zero_past(&lanes[FIXED_LANES..FIXED_LANES + INPUT_LANES], n_in);
        self.zero_past(&lanes[FIXED_LANES + INPUT_LANES..], n_out);
        let x = |j: usize| X([words[j], words[j + 1]]);
        RecordWires {
            fam: core::array::from_fn(|j| words[j]),
            identity: core::array::from_fn(|j| words[8 + j]),
            rho: (0..pcs_verify::SETUP_VARS).map(|j| x(16 + 2 * j)).collect(),
            s: x(60),
            n_in,
            n_out,
        }
    }

    /// Holds `x ≤ max < 2^bits`: `x + 2^bits − 1 − max < 2^bits`.
    fn at_most(&mut self, x: Wire, max: u64, bits: u32) {
        let k = self.konst(fr((1u128 << bits) - 1 - u128::from(max)));
        let s = self.push(Op::Add(x, k), bits + 1, false);
        self.below(s, bits);
    }

    /// Holds every byte of the seven-byte `lanes` past the first `n` zero.
    /// `t = ⌈n/7⌉` lanes hold the string, the last `r` of its bytes, 1 to 7
    /// (`n = 7t − 7 + r`; `t = 0`, `r = 7` at `n = 0`): the bits `e_i = [i <
    /// t]`, hints held to a run of ones summing to `t`, zero every lane past
    /// it, and the last, `Σ (e_i − e_{i+1})·L_i`, times `2^(8(7 − r))` is
    /// below `2^56`.
    fn zero_past(&mut self, lanes: &[Wire], n: Wire) {
        let m = lanes.len() as u128;
        let konst = |o: &mut Ops, x: u128| o.konst(fr(x));
        let (six, seven) = (konst(self, 6), konst(self, 7));
        let n6 = self.push(Op::Add(n, six), 33, false);
        let t = self.push(Op::Div(n6, seven), 32, false);
        // r − 1 = n + 6 − 7t in [0, 8), and u = 7 − r in [0, 8) by its bits.
        let t7 = self.push(Op::Mul(t, seven), 35, false);
        let r1 = self.push(Op::Sub(n6, t7), 3, true);
        self.below(r1, 3);
        let u = self.push(Op::Sub(six, r1), 3, true);
        let two = konst(self, 2);
        let (b0, h) = self.cut_by(u, two);
        let (b1, b2) = self.cut_by(h, two);
        self.below(b2, 1);
        let scale = [(b0, 255u128), (b1, 65_535), (b2, (1 << 32) - 1)].map(|(b, k)| {
            let kw = konst(self, k);
            let one = konst(self, 1);
            let t = self.push(Op::Mul(b, kw), 32, false);
            self.push(Op::Add(t, one), 33, false)
        });
        let s01 = self.push(Op::Mul(scale[0], scale[1]), 25, false);
        let scale = self.push(Op::Mul(s01, scale[2]), 57, false);

        let mw = konst(self, m);
        let (mut sum, mut last, mut prev) = (ZERO, ZERO, None::<(Wire, Wire)>);
        for (i, &x) in lanes.iter().enumerate() {
            let c = konst(self, m - 1 - i as u128);
            let tc = self.push(Op::Add(t, c), 34, false);
            let e = self.push(Op::Div(tc, mw), 1, true);
            self.below(e, 1);
            let xe = self.push(Op::Mul(x, e), 56, true);
            self.check(Op::Equal(xe, x));
            // At most m ones: the sum stays below 2^13.
            sum = match sum {
                ZERO => e,
                _ => self.push(Op::Add(sum, e), 13, true),
            };
            if let Some((ep, xp)) = prev {
                last = self.step(last, ep, e, xp);
            }
            prev = Some((e, x));
        }
        if let Some((ep, xp)) = prev {
            last = self.step(last, ep, ZERO, xp);
        }
        self.check(Op::Equal(sum, t));
        let shifted = self.push(Op::Mul(last, scale), 113, false);
        self.below(shifted, 56);
    }

    /// `x`'s low bit, held a bit, and the rest: `x = b + 2h`.
    fn cut_by(&mut self, x: Wire, two: Wire) -> (Wire, Wire) {
        let h = self.push(Op::Div(x, two), 3, true);
        let t = self.push(Op::Mul(h, two), 4, false);
        let b = self.push(Op::Sub(x, t), 1, true);
        self.below(b, 1);
        (b, h)
    }

    /// `last + d·x`, `d = e − e_next` held a bit: the run's last lane, `x`
    /// where the run of ones ends.
    fn step(&mut self, last: Wire, e: Wire, e_next: Wire, x: Wire) -> Wire {
        let d = self.push(Op::Sub(e, e_next), 1, true);
        self.below(d, 1);
        let dx = self.push(Op::Mul(d, x), 56, true);
        // The d's sum to e₀, so at most one is 1: `last` is one lane or 0.
        match last {
            ZERO => dx,
            _ => self.push(Op::Add(last, dx), 56, true),
        }
    }
}

// -- the reference evaluation ---------------------------------------------------

/// The op a witness fails at: a check that does not hold, or a lane the
/// witness lacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused(pub usize);

/// `x`'s canonical value divided by `d`: the quotient's limbs and the
/// remainder.
fn div_small(x: Fr, d: u64) -> ([u64; 4], u64) {
    let mut q = [0u64; 4];
    let mut rem = 0u128;
    for (i, limb) in x.to_canonical().iter().enumerate().rev() {
        let n = rem << 64 | u128::from(*limb);
        q[i] = (n / u128::from(d)) as u64;
        rem = n % u128::from(d);
    }
    (q, rem as u64)
}

/// `ops` but what no check needs ([`Ops::whole`]), its wires numbered
/// anew: the constant 0, every lane of the data and the record, every check
/// `tags` does not name, and a check it names where a kept op reads its
/// reduction's quotient, each with every op it reads.
fn needed(ops: Vec<Op>, tags: &BTreeMap<[u32; 4], Wire>) -> Vec<Op> {
    let mut def = Vec::new();
    for (i, op) in ops.iter().enumerate() {
        def.extend(std::iter::repeat_n(i, op.outs() as usize));
    }
    let (mut todo, mut waiting) = (vec![0], BTreeMap::<Wire, Vec<usize>>::new());
    for (i, op) in ops.iter().enumerate() {
        match (op, tags.get(&op.key())) {
            (Op::Range(..) | Op::Equal(..), Some(&w)) => waiting.entry(w).or_default().push(i),
            (Op::Range(..) | Op::Equal(..) | Op::Input(_) | Op::Record(_), _) => todo.push(i),
            _ => {}
        }
    }
    let (mut kept, mut read) = (vec![false; ops.len()], vec![false; def.len()]);
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut kept[i], true) {
            continue;
        }
        for w in ops[i].operands() {
            if !std::mem::replace(&mut read[w as usize], true) {
                todo.push(def[w as usize]);
                todo.extend(waiting.remove(&w).unwrap_or_default());
            }
        }
    }
    let (mut to, mut out) = (vec![Wire::MAX; def.len()], Vec::new());
    let (mut old, mut new) = (0, 0);
    for (op, kept) in ops.into_iter().zip(kept) {
        let outs = op.outs();
        if kept {
            out.push(op.map(|w| {
                assert!(to[w as usize] != Wire::MAX, "a kept op reads a kept wire");
                to[w as usize]
            }));
            for k in 0..outs {
                to[(old + k) as usize] = new + k;
            }
            new += outs;
        }
        old += outs;
    }
    out
}

/// Every wire the list `ops` defines over the proof's data lanes `data` and
/// W's record lanes `record`, or the op that refuses them
/// (`docs/spec/recursion.md` §6.7): the reference the circuit's solver
/// computes and its constraints hold.
pub fn eval(ops: &[Op], data: &[u64], record: &[u64]) -> Result<Vec<Fr>, Refused> {
    eval_with(ops, data, record, None)
}

/// [`eval`] with op `nudge`'s first wire one more than it computes: a hint
/// perturbed, which a list that holds its hints refuses.
pub fn eval_with(
    ops: &[Op],
    data: &[u64],
    record: &[u64],
    nudge: Option<usize>,
) -> Result<Vec<Fr>, Refused> {
    let mut w: Vec<Fr> = Vec::new();
    for (i, op) in ops.iter().enumerate() {
        let lane = |xs: &[u64], j: u32| xs.get(j as usize).map(|&x| fr(x.into()));
        let mut out = match *op {
            Op::Input(j) => vec![lane(data, j).ok_or(Refused(i))?],
            Op::Record(j) => vec![lane(record, j).ok_or(Refused(i))?],
            _ => apply(op, |x| w[x as usize]).ok_or(Refused(i))?,
        };
        if nudge == Some(i) {
            out[0] = out[0] + fr(1);
        }
        w.extend(out);
    }
    Ok(w)
}

/// What `op` defines over its operands' values `v`, or `None` for a check
/// that fails. Not for data or record lanes.
fn apply(op: &Op, v: impl Fn(Wire) -> Fr) -> Option<Vec<Fr>> {
    Some(match *op {
        Op::Range(a, bits) => {
            let l = v(a).to_canonical();
            let holds = (0..4).all(|k| {
                let below = bits.saturating_sub(64 * k as u32);
                below >= 64 || l[k] >> below == 0
            });
            holds.then(Vec::new)?
        }
        Op::Equal(a, b) => (v(a) == v(b)).then(Vec::new)?,
        Op::Const(k) => vec![k],
        Op::Input(_) | Op::Record(_) => unreachable!("a lane is the witness's"),
        Op::Add(a, b) => vec![v(a) + v(b)],
        Op::Sub(a, b) => vec![v(a) - v(b)],
        Op::Mul(a, b) => vec![v(a) * v(b)],
        Op::Div(a, b) => {
            let d = v(b).to_canonical()[0];
            vec![Fr::from_canonical(div_small(v(a), d).0).expect("a quotient below r")]
        }
        Op::Inv(a) => {
            let x = Fp::from_u64(div_small(v(a), P).1);
            vec![fr(x.inverse().unwrap_or(Fp::ZERO).to_u64().into())]
        }
        Op::Perm(a, b, c) => {
            let mut s = [v(a), v(b), v(c)];
            poseidon2_bn254_permute(&mut s);
            s.to_vec()
        }
        Op::Lin(ref terms) => {
            vec![(terms.iter()).fold(Fr::ZERO, |acc, &(a, k)| acc + v(a) * fr(k.into()))]
        }
        Op::Halves(a) => {
            let l = v(a).to_canonical();
            let (lo, hi) = (
                u128::from(l[0]) | u128::from(l[1]) << 64,
                u128::from(l[2]) | u128::from(l[3]) << 64,
            );
            vec![fr(lo & (u128::MAX >> 1)), fr(hi << 1 | lo >> 127)]
        }
    })
}

/// The `F_p²` value of `x` among the wires `w`.
pub fn value(w: &[Fr], x: X) -> Fp2 {
    let c = |j: usize| Fp::from_u64(div_small(w[x.0[j] as usize], P).1);
    Fp2 { c0: c(0), c1: c(1) }
}
