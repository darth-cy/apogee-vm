//! The RX back end, `docs/spec/recursion.md` §6.3: a program recorded as
//! `.apogee.rx` records (`docs/spec/rx.md` §3.1).
//!
//! [`Emit`] implements the [`Builder`] by recording each op as RX runs it,
//! op `t` at stamp `K·t`:
//!
//! - a **value** is the `RX_ARITH` op that defines it, an operand the stamp
//!   distance back to it; a constant is defined once a program;
//! - **lanes** cross between the families through **ports** (rx.md §2.1): an
//!   `OUT` writes a lane slot an `RX_IO` op (`pin`) or a `TABLE` reads, and an
//!   `IN` reads a lane an `RX_IO` op loaded (`pout`) or squeezed (`sq`), or a
//!   `CHECK`'s value;
//! - a **sponge** is a chain of `RX_IO` ops, each reading the state the one
//!   before left (`rd`, `prev`), one op a **rate block** (rx.md §2.3): what
//!   it squeezes, the absorbs over that, RAM lanes absorbed where they lie,
//!   and the permutation. A block's op is recorded when the block ends: at
//!   the permutation; where a value it squeezed or loaded is first used,
//!   the op then keeping its state for the next; where a RAM lane lies off
//!   its op's base, kept likewise; or where the sponge ends;
//! - a **folding challenge** is `RX_CHAL`'s sequence (rx.md §2.4): a power
//!   block of `TABLE`s a base, a root block a fold, then the challenge's
//!   `PICK`s, all reading one power block, and its `CHECK`.
//!
//! [`Emit::finish`] closes what the program left open, each sponge's last
//! state read by an op that does nothing else, and refuses as a compiler
//! error ([`EmitError`]) a program [`check`] refuses: more ops than its
//! [`Limits`]; rx.md §3.3, by `program::rx_check`, a challenge's `PICK`s
//! reading two power blocks among it (rule 3); a RAM word touched twice;
//! and the ledger's rules L3–L5 (recursion.md §3.2) over the [`Stores`] its
//! [`Spec`] allows. The first store closes every sponge, so that nothing but
//! stores follows it (L4).

use std::collections::{HashMap, HashSet};
use std::fmt;

use constants::delegation::rx::chal::{COORDINATE, SLOTS};
use constants::delegation::rx::{binomial as bn, io::LANES, K, MAX_OPS};
use constants::{ecall, family};
use field::{Fp, Fp2};
use loader::{ProgramImage, RxRecord};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::sample::Family;
use program::rx::{ArithKind, ArithOp, ChalKind, ChalMask, ChalOp, IoLane, IoMask, IoOp, RxOp};
use program::ProgramError;
use transcript::{Tag, RATE, WIDTH};

use crate::builder::{reachable, At, Builder, Class, Lane, Saved, LANE_BYTES};

use ArithKind::{Add, AssertEq, AssertZero, Const, In1, In2, Inv, Mul, MulAdd, Out1, Out2};

/// Op `t`'s stamp is `K·t`; the slots below `K` above it are its ports.
const STAMP: u64 = K as u64;
/// Lane slot `j` of op `t` is the port `K·t + LANE + j`, its squeezed lane `j`
/// the port `K·t + SQUEEZE + j` (`docs/spec/rx.md` §4.2).
const LANE: u64 = 8;
const SQUEEZE: u64 = 272;

// ---------------------------------------------------------------------------
// What a program may do, and what it is
// ---------------------------------------------------------------------------

/// Where a program may store (`docs/spec/recursion.md` §3.2, L3): `lanes`
/// lanes from the absolute address `at`. Each lane stored there is computed
/// from op 0 (L5) unless `anchored` is false, as `START`'s frames are exempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub at: u32,
    pub lanes: u32,
    pub anchored: bool,
}

impl Target {
    /// An anchored target: `LEDGER_OUT`, `LEDGER_IN`, the journal's window.
    pub fn anchored(at: u32, lanes: u32) -> Target {
        Target {
            at,
            lanes,
            anchored: true,
        }
    }

    /// Whether the lane at `addr` is one of the target's.
    fn holds(&self, addr: u64) -> bool {
        let (at, lane) = (self.at as u64, LANE_BYTES as u64);
        let end = at + lane * self.lanes as u64;
        addr >= at && addr.saturating_add(lane) <= end && (addr - at).is_multiple_of(lane)
    }
}

/// The stores a program makes (`docs/spec/recursion.md` §3.2, L3–L5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stores {
    /// None: a program that only computes and asserts.
    None,
    /// A phase program's, or `FLIP`'s: one store op, its last, into the
    /// target (`LEDGER_OUT`, or `LEDGER_IN` for `FLIP`).
    Phase(Target),
    /// Any into the targets, after every other op: `START`'s frames and
    /// `Σ_0`, `FINISH`'s journal.
    Last(Vec<Target>),
}

/// The most ops a program may have: in all, below `2^20` for one call
/// (`docs/spec/rx.md` §2.5), and of each family, within the class's heights,
/// with the permutations (`RX_ROUNDS`'s sixteen rows each) among them
/// (`docs/spec/recursion.md` §5). Each is a maximum, inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub ops: u64,
    pub io: u64,
    pub arith: u64,
    pub chal: u64,
    pub perms: u64,
}

impl Limits {
    /// One call's: fewer than `2^20` ops, the families bounded by that alone.
    pub const CALL: Limits = Limits {
        ops: MAX_OPS as u64 - 1,
        io: u64::MAX,
        arith: u64::MAX,
        chal: u64::MAX,
        perms: u64::MAX,
    };

    fn hold(&self, ops: u64, counts: &Counts) -> Result<(), EmitError> {
        let checks = [
            ("ops", ops, self.ops),
            ("RX_IO ops", counts.io, self.io),
            ("RX_ARITH ops", counts.arith, self.arith),
            ("RX_CHAL ops", counts.chal, self.chal),
            ("permutations", counts.perms, self.perms),
        ];
        match checks.into_iter().find(|&(_, n, max)| n > max) {
            Some((what, ops, max)) => Err(EmitError::TooManyOps { what, ops, max }),
            None => Ok(()),
        }
    }
}

impl Default for Limits {
    fn default() -> Limits {
        Limits::CALL
    }
}

/// What a program may do: its stores, its limits, and what its op 0 loads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub stores: Stores,
    pub limits: Limits,
    /// L2 (`docs/spec/recursion.md` §3.2, §3.3 case 4): op 0 loads the eight
    /// lanes at this absolute address, and nothing else — `LEDGER_IN` for a
    /// phase program and `FINISH`, `LEDGER_OUT` for `FLIP`, the public input
    /// window for `START`. `None` checks nothing.
    pub op0: Option<u32>,
}

impl Spec {
    /// `stores` within one call's limits, op 0 unchecked.
    pub fn new(stores: Stores) -> Spec {
        Spec {
            stores,
            limits: Limits::CALL,
            op0: None,
        }
    }

    /// This spec, its op 0 the load of the eight lanes at `at` (L2).
    pub fn loading(self, at: u32) -> Spec {
        Spec {
            op0: Some(at),
            ..self
        }
    }
}

/// A program's ops by family, and its permutations: `RX_IO` ops under
/// `perm` and `CHECK`s, `RX_ROUNDS`' sixteen rows each.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub io: u64,
    pub arith: u64,
    pub chal: u64,
    pub perms: u64,
}

impl Counts {
    fn of(records: &[RxRecord]) -> Counts {
        let mut c = Counts::default();
        for r in records {
            match r[0] as u32 {
                family::RX_IO => {
                    c.io += 1;
                    let perm = IoMask::unpack(r[1], r[2]).is_some_and(|m| m.perm);
                    c.perms += u64::from(perm);
                }
                family::RX_ARITH => c.arith += 1,
                _ => {
                    c.chal += 1;
                    let kind = ChalMask::unpack(r[1]).and_then(|m| m.kind());
                    let check = matches!(kind, Some(ChalKind::Check128 | ChalKind::Check64));
                    c.perms += u64::from(check);
                }
            }
        }
        c
    }
}

/// A program as `.apogee.rx` holds it: its records, op `t` the `t`-th.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub name: String,
    pub records: Vec<RxRecord>,
    pub counts: Counts,
}

/// Why the compiler refuses a program (`docs/spec/recursion.md` §6.3). An
/// `op` is the op's index in the program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EmitError {
    /// More ops than its [`Limits`]: of `what`, `ops` above `max`.
    TooManyOps {
        what: &'static str,
        ops: u64,
        max: u64,
    },
    /// `docs/spec/rx.md` §3.3: `program::rx_check`'s refusal, its `rpc` the
    /// op's index; a `PICK` reading another power block than its
    /// challenge's first among them (rule 3, `RxRefusal::PickBlocks`).
    Rx(ProgramError),
    /// A RAM word touched twice: `offset` its address, less `dp` unless
    /// `abs` (rx.md §2.5). No call could run the program.
    TouchedTwice { op: usize, abs: bool, offset: u64 },
    /// L4: an op after the first store that is neither a store nor an
    /// `OUT` feeding one, or a store op doing more than storing.
    StoreNotLast { op: usize },
    /// L4: a phase program's stores are not one op, its last.
    NotOneStore { op: usize },
    /// L3: a store at a `dp`-relative address.
    StoreRelative { op: usize },
    /// L3: a lane stored outside the program's targets.
    StoreOutside { op: usize, addr: u64 },
    /// L5: lane slot `slot` of a store op holds a lane not computed from op
    /// 0.
    Unanchored { op: usize, slot: usize },
    /// L2: op 0 is not the load of the eight lanes at `at` alone.
    Op0 { at: u32 },
    /// A builder call no program makes, at the op the program had reached.
    Misuse { op: usize, what: &'static str },
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use EmitError::*;
        match self {
            TooManyOps { what, ops, max } => write!(f, "{ops} {what}, above {max}"),
            Rx(e) => write!(f, "rx.md 3.3: {e}"),
            TouchedTwice { op, abs, offset } => {
                let base = if *abs { "" } else { "dp + " };
                write!(f, "op {op} touches the word at {base}{offset:#x} again")
            }
            StoreNotLast { op } => write!(f, "op {op} follows the program's first store (L4)"),
            NotOneStore { op } => {
                write!(f, "op {op}: a phase program stores one op, its last (L4)")
            }
            StoreRelative { op } => write!(f, "op {op} stores at a dp-relative address (L3)"),
            StoreOutside { op, addr } => {
                write!(f, "op {op} stores at {addr:#x}, outside its targets (L3)")
            }
            Unanchored { op, slot } => {
                write!(
                    f,
                    "op {op} stores at slot {slot} a lane not computed from op 0 (L5)"
                )
            }
            Op0 { at } => write!(f, "op 0 does not load the eight lanes at {at:#x} (L2)"),
            Misuse { op, what } => write!(f, "at op {op}: {what}"),
        }
    }
}

impl std::error::Error for EmitError {}

/// `body`, a program over the [`Builder`], recorded and checked: its
/// records, or the compiler's refusal.
pub fn program(
    name: &str,
    spec: &Spec,
    body: impl FnOnce(&mut Emit),
) -> Result<Program, EmitError> {
    let mut emit = Emit::new();
    body(&mut emit);
    emit.finish(name, spec)
}

// ---------------------------------------------------------------------------
// The back end
// ---------------------------------------------------------------------------

/// A value: an index into the values the emitter has handed out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Value(u32);

/// A sponge: an index into the emitter's. Not `Clone`: a state is read
/// once.
#[derive(Debug, PartialEq, Eq)]
pub struct Sponge(u32);

/// `READ`'s block: `len` consecutive `RX_ARITH` ops from op `first`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    first: u32,
    len: u32,
}

/// A power block: a family's `dim` `TABLE` ops from op `first`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Powers {
    first: u32,
    fam64: bool,
}

/// How a value is defined.
#[derive(Clone, Copy, Debug)]
enum Def {
    /// By the `RX_ARITH` op at this index.
    Op(u32),
    /// By lanes `sponge`'s open block will write; `c0` the `IN1` of its
    /// first lane where an earlier block wrote that one.
    Wait { sponge: u32, c0: Option<u32> },
}

/// What a block's op absorbs at a lane slot.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Slot {
    /// A constant: the op's `ka` or `kb`, or a sent value past the first two.
    Const(Fp),
    /// A base value's lane, sent by an `OUT1`.
    Base(u32),
    /// A value's two lanes, here and at the next slot, sent by an `OUT2`.
    Ext(u32),
    /// The second lane of the [`Slot::Ext`] before it.
    High,
    /// A RAM lane loaded where it lies, sent to its port where `pout`.
    Ram { pout: bool },
}

/// A lane a block's op writes to a port and an `IN` reads: coordinate
/// `coord` of value `value`, of two lanes where `ext`.
#[derive(Clone, Copy, Debug)]
struct Out {
    value: u32,
    ext: bool,
    coord: u8,
    port: u64,
}

/// A sponge's open block: what its next `RX_IO` op will do.
#[derive(Clone, Debug, Default)]
struct Open {
    slots: [Option<Slot>; LANES],
    sq: [bool; LANES],
    /// Where its RAM lanes lie: `abs`, and lane slot 0's address, less `dp`
    /// unless `abs`.
    ram: Option<(bool, u64)>,
    outs: Vec<Out>,
}

impl Open {
    fn is_empty(&self) -> bool {
        self.slots.iter().all(Option::is_none) && !self.sq.contains(&true) && self.outs.is_empty()
    }
}

/// The state an open block's op reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Src {
    Fresh,
    /// The output state of the op at this index.
    Op(u32),
    /// Read already: the sponge is closed.
    Gone,
}

/// A sponge as the emitter tracks it: transcript.md §2's duplex positions
/// over its open block.
#[derive(Clone, Debug)]
struct State {
    src: Src,
    open: Open,
    absorbed: usize,
    squeezed: usize,
    /// Ended by `digest` or `save`: its open block is recorded at its
    /// values' first use or at the close, and nothing else.
    ended: bool,
}

/// How a block's op leaves its state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Perm,
    Keep,
    Drop,
}

/// `K·from − (K·to + slot)` in `Fp`: the field by which an op at `from`
/// names the timestamp `K·to + slot`, an earlier op's or a port
/// (`docs/spec/rx.md` §3.3).
fn back(from: u32, to: u32, slot: u64) -> u64 {
    (Fp::from_u64(STAMP * from as u64) - Fp::from_u64(STAMP * to as u64 + slot)).to_u64()
}

/// Lane slot 0's place for the lane at `at` in slot `j`: `abs`, and the
/// address less `dp` (`Fp`, so possibly below 0) or the address. `None`
/// for an absolute address below `8j`, which no op can reach in slot `j`.
fn ram_base(at: At, j: usize) -> Option<(bool, u64)> {
    let off = LANE_BYTES as u64 * j as u64;
    match at {
        At::Dp(c) => Some((false, (Fp::from_u64(c as u64) - Fp::from_u64(off)).to_u64())),
        At::Abs(a) => (a as u64).checked_sub(off).map(|b| (true, b)),
    }
}

/// A family's positions `s`: 41 for `FAMILY_64`, 31 for `FAMILY_128`.
fn positions(fam64: bool) -> usize {
    (if fam64 {
        bn::POSITIONS_64
    } else {
        bn::POSITIONS_128
    }) as usize
}

/// A family's powers, a `PICK`'s block: 64 or 128.
fn dim(fam64: bool) -> u64 {
    (if fam64 { bn::DIM_64 } else { bn::DIM_128 }) as u64
}

/// The RX back end: a program recorded as `.apogee.rx` records
/// (`docs/spec/recursion.md` §6.3).
#[derive(Debug, Default)]
pub struct Emit {
    ops: Vec<RxOp>,
    values: Vec<Def>,
    /// Each constant's `CONST` op.
    consts: HashMap<(u64, u64), u32>,
    sponges: Vec<State>,
    /// Each fold's root block: its `TABLE`s by the root's and the nonce's
    /// ops.
    roots: HashMap<(u32, u32), u32>,
    /// A store has been recorded, and every sponge closed.
    stored: bool,
    error: Option<EmitError>,
}

impl Emit {
    pub fn new() -> Emit {
        Emit::default()
    }

    /// The program recorded: every sponge closed, then [`check`]ed against
    /// `spec`.
    pub fn finish(mut self, name: &str, spec: &Spec) -> Result<Program, EmitError> {
        self.close_all();
        if let Some(e) = self.error {
            return Err(e);
        }
        let records: Vec<RxRecord> = self.ops.iter().map(RxOp::record).collect();
        let counts = check(&records, spec)?;
        Ok(Program {
            name: name.to_string(),
            records,
            counts,
        })
    }

    /// The ops recorded so far.
    pub fn ops(&self) -> &[RxOp] {
        &self.ops
    }

    // -- recording ----------------------------------------------------------

    /// The next op's index.
    fn at(&self) -> u32 {
        u32::try_from(self.ops.len()).expect("a program's ops are counted in a u32")
    }

    fn push(&mut self, op: RxOp) -> u32 {
        let t = self.at();
        self.ops.push(op);
        t
    }

    fn misuse(&mut self, what: &'static str) {
        if self.error.is_none() {
            self.error = Some(EmitError::Misuse {
                op: self.ops.len(),
                what,
            });
        }
    }

    fn def(&mut self, t: u32) -> Value {
        self.values.push(Def::Op(t));
        Value(self.values.len() as u32 - 1)
    }

    /// A value `sponge`'s open block will define.
    fn wait(&mut self, sponge: u32) -> Value {
        self.values.push(Def::Wait { sponge, c0: None });
        Value(self.values.len() as u32 - 1)
    }

    /// A value standing in where a misuse left none.
    fn dummy(&mut self) -> Value {
        let t = self.constant_op(Fp2::ZERO);
        self.def(t)
    }

    /// An `RX_ARITH` op of `kind` reading the ops `a`, `b` and `c` (an unused
    /// one at offset 0, its own value), with `k0` and `k1`.
    fn arith(&mut self, kind: ArithKind, operands: [Option<u32>; 3], k0: u64, k1: u64) -> u32 {
        let t = self.at();
        let [da, db, dc] = operands.map(|u| u.map_or(0, |u| back(t, u, 0)));
        self.push(RxOp::Arith(ArithOp {
            mask: kind.mask(),
            da,
            db,
            dc,
            k0,
            k1,
        }))
    }

    /// [`Emit::arith`] over values, defining a value.
    fn value(&mut self, kind: ArithKind, operands: [Option<Value>; 3], k0: u64, k1: u64) -> Value {
        let ops = operands.map(|v| v.map(|v| self.op_of(v)));
        let t = self.arith(kind, ops, k0, k1);
        self.def(t)
    }

    /// The `CONST` op of `x`, recorded at its first use.
    fn constant_op(&mut self, x: Fp2) -> u32 {
        let key = (x.c0.to_u64(), x.c1.to_u64());
        if let Some(&t) = self.consts.get(&key) {
            return t;
        }
        let t = self.arith(Const, [None; 3], key.0, key.1);
        self.consts.insert(key, t);
        t
    }

    /// The `RX_ARITH` op defining `v`, recording the block its lanes wait in
    /// first.
    fn op_of(&mut self, v: Value) -> u32 {
        if let Def::Wait { sponge, .. } = self.values[v.0 as usize] {
            let end = match self.sponges[sponge as usize].ended {
                true => End::Drop,
                false => End::Keep,
            };
            self.flush(sponge, end);
        }
        match self.values[v.0 as usize] {
            Def::Op(t) => t,
            Def::Wait { .. } => {
                self.misuse("a value used before all its lanes were absorbed");
                self.constant_op(Fp2::ZERO)
            }
        }
    }

    /// An `IN1` or `IN2` reading op `t`'s port `slot` (and the next).
    fn port_in(&mut self, kind: ArithKind, t: u32, slot: u64) -> u32 {
        let k0 = back(self.at(), t, slot);
        self.arith(kind, [None; 3], k0, 0)
    }

    /// `OUT1`s sending `ops`' lanes to op `to`'s lane slots from 0.
    fn sends(&mut self, ops: &[u32], to: u32) {
        for (j, &u) in ops.iter().enumerate() {
            let k0 = back(self.at(), to, LANE + j as u64);
            self.arith(Out1, [Some(u), None, None], k0, 0);
        }
    }

    fn io(&mut self, mask: IoMask, base: u64, prev: u64, ka: u64, kb: u64) -> u32 {
        let (mask_a, mask_b) = mask.pack();
        self.push(RxOp::Io(IoOp {
            mask_a,
            mask_b,
            base,
            prev,
            ka,
            kb,
        }))
    }

    fn table(&mut self) -> u32 {
        let mask = ChalMask {
            table: true,
            ..ChalMask::default()
        };
        self.push(RxOp::Chal(ChalOp {
            mask: mask.pack(),
            ..ChalOp::default()
        }))
    }

    /// `n` lanes from `at` on loaded by `RX_IO` ops of eight, each lane sent
    /// to its slot's port: the ops and ports, lane by lane.
    fn lanes(&mut self, at: At, n: usize) -> Vec<(u32, u64)> {
        let mut out = Vec::with_capacity(n);
        for first in (0..n).step_by(LANES) {
            let m = LANES.min(n - first);
            let (abs, base) = ram_base(at.lane(first), 0).expect("slot 0 is the lane's own");
            let mut mask = IoMask {
                abs,
                ..IoMask::default()
            };
            for lane in &mut mask.lanes[..m] {
                *lane = IoLane {
                    acc: true,
                    pout: true,
                    ..IoLane::NONE
                };
            }
            let t = self.io(mask, base, 0, 0, 0);
            out.extend((0..m).map(|j| (t, LANE + j as u64)));
        }
        out
    }

    /// `u`'s two lanes as base values: an `OUT2` into lanes 0 and 1 over a
    /// fresh state, kept, and an op squeezing them back. A value whose lanes
    /// are absorbed across a permutation needs them, an `OUT2` writing two
    /// slots of one op.
    fn halves(&mut self, u: u32) -> (u32, u32) {
        let m = self.at() + 1;
        let k0 = back(self.at(), m, LANE);
        self.arith(Out2, [Some(u), None, None], k0, 0);
        let mut mask = IoMask {
            fresh: true,
            keep: true,
            ..IoMask::default()
        };
        let pin = IoLane {
            pin: true,
            ar: true,
            ..IoLane::NONE
        };
        mask.lanes[..2].copy_from_slice(&[pin; 2]);
        self.io(mask, 0, 0, 0, 0);
        let mut mask = IoMask {
            rd: true,
            ..IoMask::default()
        };
        let sq = IoLane {
            sq: true,
            ..IoLane::NONE
        };
        mask.lanes[..2].copy_from_slice(&[sq; 2]);
        let n = self.at();
        self.io(mask, 0, back(n, m, 0), 0, 0);
        let c0 = self.port_in(In1, n, SQUEEZE);
        let c1 = self.port_in(In1, n, SQUEEZE + 1);
        (c0, c1)
    }

    // -- sponges ------------------------------------------------------------

    /// `sp`'s index, if it may still absorb or squeeze.
    fn live(&mut self, sp: &Sponge) -> Option<u32> {
        let s = &self.sponges[sp.0 as usize];
        if s.ended || s.src == Src::Gone {
            self.misuse(match self.stored {
                true => "a sponge used after the program's first store",
                false => "a sponge used after it ended",
            });
            return None;
        }
        Some(sp.0)
    }

    /// Records `sp`'s open block as one `RX_IO` op ending as `end`: the
    /// `OUT`s it reads first, then the op, then the `IN`s of the lanes it
    /// writes for values, which those values now are.
    fn flush(&mut self, sp: u32, end: End) {
        let state = &mut self.sponges[sp as usize];
        let src = state.src;
        let mut open = std::mem::take(&mut state.open);
        if src == Src::Gone {
            self.misuse("a sponge's state read twice");
            return;
        }
        // `ka` and `kb`: the block's first two constants; any other is sent.
        let (mut ka, mut kb) = (None, None);
        for slot in open.slots.iter_mut() {
            let Some(Slot::Const(x)) = *slot else {
                continue;
            };
            if ka.is_none() || ka == Some(x) {
                ka = Some(x);
            } else if kb.is_none() || kb == Some(x) {
                kb = Some(x);
            } else {
                *slot = Some(Slot::Base(self.constant_op(Fp2::from(x))));
            }
        }
        let sent = open
            .slots
            .iter()
            .filter(|s| matches!(s, Some(Slot::Base(_) | Slot::Ext(_))))
            .count() as u32;
        let t = self.at() + sent;
        for (j, slot) in open.slots.iter().enumerate() {
            let (kind, u) = match *slot {
                Some(Slot::Base(u)) => (Out1, u),
                Some(Slot::Ext(u)) => (Out2, u),
                _ => continue,
            };
            let k0 = back(self.at(), t, LANE + j as u64);
            self.arith(kind, [Some(u), None, None], k0, 0);
        }
        let mut mask = IoMask {
            perm: end == End::Perm,
            keep: end == End::Keep,
            ..IoMask::default()
        };
        let prev = match src {
            Src::Fresh => {
                mask.fresh = true;
                0
            }
            Src::Op(u) => {
                mask.rd = true;
                back(t, u, 0)
            }
            Src::Gone => unreachable!("refused above"),
        };
        for ((lane, slot), &sq) in mask.lanes.iter_mut().zip(&open.slots).zip(&open.sq) {
            match *slot {
                None => {}
                Some(Slot::Const(x)) => {
                    lane.ka = Some(x) == ka;
                    lane.kb = !lane.ka;
                    lane.ar = true;
                }
                Some(Slot::Base(_) | Slot::Ext(_) | Slot::High) => {
                    lane.pin = true;
                    lane.ar = true;
                }
                Some(Slot::Ram { pout }) => {
                    lane.acc = true;
                    lane.ar = true;
                    lane.pout = pout;
                }
            }
            lane.sq = sq;
        }
        let base = match open.ram {
            Some((abs, base)) => {
                mask.abs = abs;
                base
            }
            None => 0,
        };
        let field = |k: Option<Fp>| k.map_or(0, |k| k.to_u64());
        let op = self.io(mask, base, prev, field(ka), field(kb));
        debug_assert_eq!(op, t, "the OUTs counted are the OUTs sent");
        self.take(sp, t, &open.outs);
        self.sponges[sp as usize].src = match end {
            End::Drop => Src::Gone,
            End::Perm | End::Keep => Src::Op(t),
        };
    }

    /// The `IN`s of the lanes op `t` wrote for `outs`: a value of two lanes
    /// both here by one `IN2`; a lane alone by an `IN1`, a value's second
    /// lane joined to its first, `c0 + (0, 1)·c1`.
    fn take(&mut self, sp: u32, t: u32, outs: &[Out]) {
        let mut k = 0;
        while k < outs.len() {
            let o = outs[k];
            let v = o.value as usize;
            let pair = o.ext && o.coord == 0 && outs.get(k + 1).is_some_and(|n| n.value == o.value);
            if pair {
                let u = self.port_in(In2, t, o.port);
                self.values[v] = Def::Op(u);
                k += 2;
                continue;
            }
            let u = self.port_in(In1, t, o.port);
            self.values[v] = match (o.ext, o.coord, self.values[v]) {
                (false, _, _) => Def::Op(u),
                (true, 0, _) => Def::Wait {
                    sponge: sp,
                    c0: Some(u),
                },
                (true, _, Def::Wait { c0: Some(c0), .. }) => {
                    let x = self.constant_op(Fp2 {
                        c0: Fp::ZERO,
                        c1: Fp::ONE,
                    });
                    Def::Op(self.arith(MulAdd, [Some(u), Some(x), Some(c0)], 0, 0))
                }
                (true, _, def) => unreachable!("a value's second lane follows its first: {def:?}"),
            };
            k += 1;
        }
    }

    /// Absorbs `slot` at the next rate lane, permuting first where the rate
    /// is full, as transcript.md §2's `absorb`: its lane.
    fn absorb_slot(&mut self, sp: u32, slot: Slot) -> usize {
        if self.sponges[sp as usize].absorbed == RATE {
            self.flush(sp, End::Perm);
            self.sponges[sp as usize].absorbed = 0;
        }
        let s = &mut self.sponges[sp as usize];
        let j = s.absorbed;
        s.open.slots[j] = Some(slot);
        s.absorbed += 1;
        s.squeezed = RATE;
        j
    }

    /// Absorbs the RAM lane at `at` where it lies, written to its port where
    /// `pout`: its lane, or `None` where no op reaches it. An op's slot `j`
    /// lies at its base plus `8j`, so a lane off the open block's base ends
    /// the block's op, which keeps its state for the next.
    fn absorb_ram(&mut self, sp: u32, at: At, pout: bool) -> Option<usize> {
        if self.sponges[sp as usize].absorbed == RATE {
            self.flush(sp, End::Perm);
            self.sponges[sp as usize].absorbed = 0;
        }
        let j = self.sponges[sp as usize].absorbed;
        let Some(base) = ram_base(at, j) else {
            self.misuse(
                "a lane absorbed where it lies, at an absolute address below its slot's 8j",
            );
            return None;
        };
        if self.sponges[sp as usize]
            .open
            .ram
            .is_some_and(|b| b != base)
        {
            self.flush(sp, End::Keep);
        }
        self.sponges[sp as usize].open.ram = Some(base);
        Some(self.absorb_slot(sp, Slot::Ram { pout }))
    }

    /// Absorbs op `u`'s two lanes: by an `OUT2` within a block, or as two
    /// base values across a permutation.
    fn absorb_ext(&mut self, sp: u32, u: u32) {
        if self.sponges[sp as usize].absorbed == RATE {
            self.flush(sp, End::Perm);
            self.sponges[sp as usize].absorbed = 0;
        }
        if self.sponges[sp as usize].absorbed + 1 < RATE {
            self.absorb_slot(sp, Slot::Ext(u));
            self.absorb_slot(sp, Slot::High);
        } else {
            let (c0, c1) = self.halves(u);
            self.absorb_slot(sp, Slot::Base(c0));
            self.absorb_slot(sp, Slot::Base(c1));
        }
    }

    /// Squeezes the next rate lane, permuting first where none is left, as
    /// transcript.md §2's `squeeze`: coordinate `coord` of `value`.
    fn squeeze(&mut self, sp: u32, value: Value, ext: bool, coord: u8) {
        if self.sponges[sp as usize].squeezed == RATE {
            self.flush(sp, End::Perm);
            self.sponges[sp as usize].squeezed = 0;
        }
        let s = &mut self.sponges[sp as usize];
        let j = s.squeezed;
        s.open.sq[j] = true;
        s.open.outs.push(Out {
            value: value.0,
            ext,
            coord,
            port: SQUEEZE + j as u64,
        });
        s.squeezed += 1;
        s.absorbed = 0;
    }

    /// Closes `sp`: its open block recorded where it writes values, its
    /// absorbs dropped where nothing reads them, and its last state read by
    /// an op that does nothing else (rx.md §3.3 rule 2).
    fn close(&mut self, sp: u32) {
        let s = &mut self.sponges[sp as usize];
        s.ended = true;
        if s.src == Src::Gone {
            return;
        }
        if s.open.outs.is_empty() {
            s.open = Open::default();
            if s.src == Src::Fresh {
                s.src = Src::Gone;
                return;
            }
        }
        self.flush(sp, End::Drop);
    }

    fn close_all(&mut self) {
        for sp in 0..self.sponges.len() as u32 {
            self.close(sp);
        }
    }

    fn new_sponge(&mut self, src: Src, absorbed: usize, squeezed: usize) -> Sponge {
        self.sponges.push(State {
            src,
            open: Open::default(),
            absorbed,
            squeezed,
            ended: false,
        });
        Sponge(self.sponges.len() as u32 - 1)
    }
}

impl Builder for Emit {
    type V = Value;
    type Sponge = Sponge;
    type Block = Block;
    type Powers = Powers;

    fn constant(&mut self, x: Fp2) -> Value {
        let t = self.constant_op(x);
        self.def(t)
    }

    fn add(&mut self, a: Value, b: Value) -> Value {
        self.value(Add, [Some(a), Some(b), None], 0, 0)
    }

    fn sub(&mut self, a: Value, b: Value) -> Value {
        self.value(ArithKind::Sub, [Some(a), Some(b), None], 0, 0)
    }

    fn mul(&mut self, a: Value, b: Value) -> Value {
        self.value(Mul, [Some(a), Some(b), None], 0, 0)
    }

    fn muladd(&mut self, a: Value, b: Value, c: Value) -> Value {
        self.value(MulAdd, [Some(a), Some(b), Some(c)], 0, 0)
    }

    fn inv(&mut self, a: Value, _: Class) -> Value {
        self.value(Inv, [Some(a), None, None], 0, 0)
    }

    fn assert_eq(&mut self, a: Value, b: Value, _: Class) -> Value {
        self.value(AssertEq, [Some(a), Some(b), None], 0, 0)
    }

    fn assert_zero(&mut self, a: Value, _: Class) -> Value {
        self.value(AssertZero, [Some(a), None, None], 0, 0)
    }

    fn range(&mut self, a: Value, bits: u32, _: Class) -> Value {
        assert!((16..=32).contains(&bits), "RANGE bounds 16 to 32 bits");
        self.value(ArithKind::Range, [Some(a), None, None], 0, 1 << (32 - bits))
    }

    fn split(&mut self, a: Value, bits: u32, _: Class) -> Value {
        assert!((16..=32).contains(&bits), "SPLIT splits at 16 to 32 bits");
        let k = (1 << bits, 1 << (32 - bits));
        self.value(ArithKind::Split, [Some(a), None, None], k.0, k.1)
    }

    /// The values themselves where their ops are consecutive; otherwise a
    /// copy of each, `x + 0`, consecutive.
    fn block(&mut self, xs: &[Value]) -> Block {
        assert!(
            (1..=1 << 16).contains(&xs.len()),
            "a READ block holds 1 to 2^16 values"
        );
        let len = xs.len() as u32;
        let ops: Vec<u32> = xs.iter().map(|&x| self.op_of(x)).collect();
        if ops.windows(2).all(|w| w[1] == w[0] + 1) {
            return Block { first: ops[0], len };
        }
        let zero = self.constant_op(Fp2::ZERO);
        let first = self.at();
        for u in ops {
            self.arith(Add, [Some(u), Some(zero), None], 0, 0);
        }
        Block { first, len }
    }

    fn read(&mut self, block: &Block, idx: Value, _: Class) -> Value {
        let i = self.op_of(idx);
        let t = self.arith(
            ArithKind::Read,
            [Some(i), Some(block.first), None],
            block.len as u64,
            0,
        );
        self.def(t)
    }

    fn load(&mut self, at: At, n: usize) -> Vec<Value> {
        let lanes = self.lanes(at, n);
        lanes
            .into_iter()
            .map(|(t, port)| {
                let u = self.port_in(In1, t, port);
                self.def(u)
            })
            .collect()
    }

    fn load_ext(&mut self, at: At, n: usize) -> Vec<Value> {
        let lanes = self.lanes(at, 2 * n);
        lanes
            .chunks(2)
            .map(|pair| {
                let (t, port) = pair[0];
                let u = self.port_in(In2, t, port);
                self.def(u)
            })
            .collect()
    }

    /// `OUT1`s, then a store op of eight lanes, `acc`, `st` and `pin`, at the
    /// absolute address (L3). The first store closes every sponge: nothing
    /// but stores may follow it (L4).
    fn store(&mut self, at: u32, xs: &[Value]) {
        let ops: Vec<u32> = xs.iter().map(|&x| self.op_of(x)).collect();
        if !self.stored {
            self.close_all();
            self.stored = true;
        }
        for (k, chunk) in ops.chunks(LANES).enumerate() {
            let addr = at as u64 + (LANE_BYTES as usize * LANES * k) as u64;
            let t = self.at() + chunk.len() as u32;
            self.sends(chunk, t);
            let mut mask = IoMask {
                abs: true,
                ..IoMask::default()
            };
            for lane in &mut mask.lanes[..chunk.len()] {
                *lane = IoLane {
                    acc: true,
                    st: true,
                    pin: true,
                    ..IoLane::NONE
                };
            }
            self.io(mask, addr, 0, 0, 0);
        }
    }

    fn fresh(&mut self) -> Sponge {
        self.new_sponge(Src::Fresh, 0, RATE)
    }

    fn absorb(&mut self, sp: &mut Sponge, lanes: &[Lane<Value>]) {
        let Some(sp) = self.live(sp) else { return };
        for &lane in lanes {
            match lane {
                Lane::Const(x) => {
                    self.absorb_slot(sp, Slot::Const(x));
                }
                Lane::Base(v) => {
                    let u = self.op_of(v);
                    self.absorb_slot(sp, Slot::Base(u));
                }
                Lane::Ext(v) => {
                    let u = self.op_of(v);
                    self.absorb_ext(sp, u);
                }
                Lane::Ram(at) => {
                    self.absorb_ram(sp, at, false);
                }
            }
        }
    }

    fn absorb_load(&mut self, sp: &mut Sponge, at: At, n: usize) -> Vec<Value> {
        let Some(sp) = self.live(sp) else {
            return (0..n).map(|_| self.dummy()).collect();
        };
        (0..n)
            .map(|k| {
                let v = self.wait(sp);
                match self.absorb_ram(sp, at.lane(k), true) {
                    Some(j) => self.sponges[sp as usize].open.outs.push(Out {
                        value: v.0,
                        ext: false,
                        coord: 0,
                        port: LANE + j as u64,
                    }),
                    None => self.values[v.0 as usize] = Def::Op(self.constant_op(Fp2::ZERO)),
                }
                v
            })
            .collect()
    }

    fn absorb_load_ext(&mut self, sp: &mut Sponge, at: At, n: usize) -> Vec<Value> {
        let Some(sp) = self.live(sp) else {
            return (0..n).map(|_| self.dummy()).collect();
        };
        (0..n)
            .map(|k| {
                let v = self.wait(sp);
                for coord in 0..2u8 {
                    let lane = at.lane(2 * k + coord as usize);
                    if let Some(j) = self.absorb_ram(sp, lane, true) {
                        self.sponges[sp as usize].open.outs.push(Out {
                            value: v.0,
                            ext: true,
                            coord,
                            port: LANE + j as u64,
                        });
                    }
                }
                v
            })
            .collect()
    }

    fn challenge(&mut self, sp: &mut Sponge, tag: Tag) -> Value {
        let Some(sp) = self.live(sp) else {
            return self.dummy();
        };
        self.absorb_slot(sp, Slot::Const(Fp::from_u64(tag)));
        let v = self.wait(sp);
        self.squeeze(sp, v, true, 0);
        self.squeeze(sp, v, true, 1);
        v
    }

    fn digest(&mut self, sp: Sponge) -> [Value; RATE] {
        let Some(sp) = self.live(&sp) else {
            let v = self.dummy();
            return [v; RATE];
        };
        let out = core::array::from_fn(|_| {
            let v = self.wait(sp);
            self.squeeze(sp, v, false, 0);
            v
        });
        self.sponges[sp as usize].ended = true;
        out
    }

    /// The state's sixteen lanes from one op reading it: the rate lanes
    /// squeezed (`sq`), the capacity's sent from its slots (`xc`, `pout`).
    /// A block absorbing or squeezing is recorded first, keeping its state.
    fn save(&mut self, sp: Sponge) -> Saved<Value> {
        let Some(sp) = self.live(&sp) else {
            let v = self.dummy();
            return Saved {
                lanes: [v; WIDTH],
                absorbed: 0,
                squeezed: RATE as u8,
            };
        };
        if !self.sponges[sp as usize].open.is_empty() {
            self.flush(sp, End::Keep);
        }
        let s = &mut self.sponges[sp as usize];
        let (src, absorbed, squeezed) = (s.src, s.absorbed as u8, s.squeezed as u8);
        s.src = Src::Gone;
        s.ended = true;
        let t = self.at();
        let mut mask = IoMask::default();
        let prev = match src {
            Src::Fresh => {
                mask.fresh = true;
                0
            }
            Src::Op(u) => {
                mask.rd = true;
                back(t, u, 0)
            }
            Src::Gone => unreachable!("a live sponge's state is unread"),
        };
        mask.lanes = [IoLane {
            sq: true,
            xc: true,
            pout: true,
            ..IoLane::NONE
        }; LANES];
        self.io(mask, 0, prev, 0, 0);
        let lanes = core::array::from_fn(|k| {
            let slot = match k < RATE {
                true => SQUEEZE + k as u64,
                false => LANE + (k - RATE) as u64,
            };
            let u = self.port_in(In1, t, slot);
            self.def(u)
        });
        Saved {
            lanes,
            absorbed,
            squeezed,
        }
    }

    /// Two ops: the rate's lanes over a fresh state, kept, then the
    /// capacity's over that, kept (rx.md §2.3), each lane sent by an `OUT1`.
    fn restore(&mut self, saved: &Saved<Value>) -> Sponge {
        assert!(
            reachable(saved.absorbed, saved.squeezed),
            "a sponge is restored at positions the duplex reaches"
        );
        let ops: Vec<u32> = saved.lanes.iter().map(|&v| self.op_of(v)).collect();
        let t1 = self.at() + RATE as u32;
        self.sends(&ops[..RATE], t1);
        let mut mask = IoMask {
            fresh: true,
            keep: true,
            ..IoMask::default()
        };
        mask.lanes = [IoLane {
            pin: true,
            ar: true,
            ..IoLane::NONE
        }; LANES];
        self.io(mask, 0, 0, 0, 0);
        let t2 = self.at() + RATE as u32;
        self.sends(&ops[RATE..], t2);
        let mut mask = IoMask {
            rd: true,
            keep: true,
            ..IoMask::default()
        };
        mask.lanes = [IoLane {
            pin: true,
            ac: true,
            ..IoLane::NONE
        }; LANES];
        self.io(mask, 0, back(t2, t1, 0), 0, 0);
        let (a, s) = (saved.absorbed as usize, saved.squeezed as usize);
        self.new_sponge(Src::Op(t2), a, s)
    }

    /// As [`Builder::restore`], each lane loaded where it lies and sent to
    /// its port as well: one touch of each word.
    fn restore_load(&mut self, at: At, absorbed: u8, squeezed: u8) -> (Sponge, Saved<Value>) {
        assert!(
            reachable(absorbed, squeezed),
            "a sponge is restored at positions the duplex reaches"
        );
        let mut ops: Vec<u32> = Vec::with_capacity(2);
        for half in 0..2 {
            let (abs, base) = ram_base(at.lane(RATE * half), 0).expect("slot 0 is the lane's own");
            let mut mask = IoMask {
                fresh: half == 0,
                rd: half == 1,
                keep: true,
                abs,
                ..IoMask::default()
            };
            mask.lanes = [IoLane {
                acc: true,
                ar: half == 0,
                ac: half == 1,
                pout: true,
                ..IoLane::NONE
            }; LANES];
            let t = self.at();
            let prev = ops.first().map_or(0, |&first| back(t, first, 0));
            ops.push(self.io(mask, base, prev, 0, 0));
        }
        let lanes = core::array::from_fn(|k| {
            let u = self.port_in(In1, ops[k / RATE], LANE + (k % RATE) as u64);
            self.def(u)
        });
        let sp = self.new_sponge(Src::Op(ops[1]), absorbed as usize, squeezed as usize);
        let saved = Saved {
            lanes,
            absorbed,
            squeezed,
        };
        (sp, saved)
    }

    /// `α^0 = 1`, `α`, then each power a `MUL` of the one before, each sent
    /// by an `OUT2` to its `TABLE`; the `TABLE`s consecutive, the block every
    /// challenge at `α` reads.
    fn chal_powers(&mut self, family: Family, alpha: Value) -> Powers {
        let fam64 = match family {
            f if f == FAMILY_128 => false,
            f if f == FAMILY_64 => true,
            _ => panic!("RX_CHAL draws FAMILY_128 and FAMILY_64 only"),
        };
        let a = self.op_of(alpha);
        let mut pows = vec![self.constant_op(Fp2::ONE), a];
        while pows.len() < family.dim {
            let last = pows[pows.len() - 1];
            pows.push(self.arith(Mul, [Some(last), Some(a), None], 0, 0));
        }
        let first = self.at() + family.dim as u32;
        // Power `k`'s `OUT2` and `TABLE` are both `k` past their first, so
        // every `OUT2` names its `TABLE` by the same field.
        let k0 = back(self.at(), first, LANE);
        for u in pows {
            self.arith(Out2, [Some(u), None, None], k0, 0);
        }
        for _ in 0..family.dim {
            self.table();
        }
        Powers { first, fam64 }
    }

    /// The fold's root block, two `TABLE`s recorded at the fold's first
    /// challenge; then the challenge's `PICK`s, all reading `powers`, its
    /// `CHECK` reading the root block at coordinate `i`, and the `IN2` of its
    /// value.
    fn chal_eval(&mut self, root: Value, nonce: Value, i: u32, powers: &Powers, _: Class) -> Value {
        let block = self.root_block(root, nonce);
        self.picks(powers);
        self.chal_check(powers, block, i as u64, false)
    }

    /// [`Emit::chal_eval`] in the data mode: after the root block, an `OUT1`
    /// of the coordinate `i` to the `CHECK`'s lane slot 2, before the
    /// challenge's first `PICK`; the `CHECK` under `dyn`, its `i` 0.
    fn chal_eval_at(
        &mut self,
        root: Value,
        nonce: Value,
        i: Value,
        powers: &Powers,
        _: Class,
    ) -> Value {
        let block = self.root_block(root, nonce);
        let check = self.at() + 1 + positions(powers.fam64).div_ceil(SLOTS) as u32;
        let k0 = back(self.at(), check, LANE + COORDINATE);
        let coordinate = self.op_of(i);
        self.arith(Out1, [Some(coordinate), None, None], k0, 0);
        self.picks(powers);
        debug_assert_eq!(self.at(), check, "the CHECK follows the PICKs");
        self.chal_check(powers, block, 0, true)
    }
}

impl Emit {
    /// The first `TABLE` of the block holding the fold's `root` and `nonce`:
    /// recorded at the fold's first challenge, an `OUT2` each to two
    /// `TABLE`s, and shared by every later one.
    fn root_block(&mut self, root: Value, nonce: Value) -> u32 {
        let key = (self.op_of(root), self.op_of(nonce));
        if let Some(&b) = self.roots.get(&key) {
            return b;
        }
        let b = self.at() + 2;
        let k0 = back(self.at(), b, LANE);
        self.arith(Out2, [Some(key.0), None, None], k0, 0);
        self.arith(Out2, [Some(key.1), None, None], k0, 0);
        self.table();
        self.table();
        self.roots.insert(key, b);
        b
    }

    /// A challenge's `PICK`s over `powers`: the `r`-th at `kb = 7r`, `w =
    /// 2^kb`, `min(7, P − kb)` slots, the first marked `first`.
    fn picks(&mut self, powers: &Powers) {
        let s = positions(powers.fam64);
        for r in 0..s.div_ceil(SLOTS) {
            let kb = SLOTS * r;
            let mut mask = ChalMask {
                pick: true,
                first: r == 0,
                fam64: powers.fam64,
                ..ChalMask::default()
            };
            mask.bin[..SLOTS.min(s - kb)].fill(true);
            let t = self.at();
            self.push(RxOp::Chal(ChalOp {
                mask: mask.pack(),
                d: back(t, powers.first, 0),
                kb: kb as u64,
                w: 1 << kb,
                i: 0,
            }));
        }
    }

    /// A challenge's `CHECK` over the root block from op `block`, at the
    /// constant coordinate `i` or, under `data`, at its port's; then the
    /// `IN2` of its value, `c(α)`.
    fn chal_check(&mut self, powers: &Powers, block: u32, i: u64, data: bool) -> Value {
        let mask = ChalMask {
            k128: !powers.fam64,
            k64: powers.fam64,
            data,
            ..ChalMask::default()
        };
        let t = self.at();
        self.push(RxOp::Chal(ChalOp {
            mask: mask.pack(),
            d: back(t, block, 0),
            kb: 0,
            w: 0,
            i,
        }));
        let u = self.port_in(In2, t, LANE);
        self.def(u)
    }
}

// ---------------------------------------------------------------------------
// The static checks
// ---------------------------------------------------------------------------

/// Holds one program's records to what the compiler refuses
/// (`docs/spec/recursion.md` §6.3): its [`Limits`]; `docs/spec/rx.md` §3.3
/// (`program::rx_check`), each challenge's `PICK`s over one power block
/// among it; no RAM word touched twice; L3–L5 over `spec`'s [`Stores`]; and
/// L2, op 0 the load `spec.op0` names. Its counts, or the first refusal in
/// that order.
///
/// The records must be ones `loader::is_rx_record` admits.
pub fn check(records: &[RxRecord], spec: &Spec) -> Result<Counts, EmitError> {
    let counts = Counts::of(records);
    spec.limits.hold(records.len() as u64, &counts)?;
    program::rx_check(&image(records)).map_err(EmitError::Rx)?;
    let ops: Vec<RxOp> = records.iter().map(RxOp::decode).collect();
    touches(&ops)?;
    stores(&ops, &spec.stores)?;
    op0(&ops, spec.op0)?;
    Ok(counts)
}

/// L2: op 0, where the spec names an address, is an absolute `RX_IO` op whose
/// eight lane slots each load the lane at `at + 8j` and store nothing: the
/// one load every later stored lane reaches (L5), so that a call starting
/// past it stores nothing (`docs/spec/recursion.md` §3.3).
fn op0(ops: &[RxOp], at: Option<u32>) -> Result<(), EmitError> {
    let Some(at) = at else {
        return Ok(());
    };
    let loads = match ops.first() {
        Some(RxOp::Io(io)) => {
            let mask = io_mask(io);
            let load = |l: &IoLane| l.acc && !l.st && !l.pin && !l.xr && !l.xc && !l.ka && !l.kb;
            mask.abs && io.base == u64::from(at) && mask.lanes.iter().all(load)
        }
        _ => false,
    };
    match loads {
        true => Ok(()),
        false => Err(EmitError::Op0 { at }),
    }
}

/// An image declaring `RX_RUN` that holds `records` as its one program, as
/// `rx_check` reads it.
fn image(records: &[RxRecord]) -> ProgramImage {
    ProgramImage {
        entry: 0,
        segments: Vec::new(),
        slot_base: 0,
        slots: Vec::new(),
        delegations: vec![ecall::RX_RUN],
        rx: vec![records.to_vec()],
    }
}

/// `K·t − d + plus` in `Fp`: the timestamp a field of op `t` names.
fn reach(t: usize, d: u64, plus: u64) -> u64 {
    (Fp::from_u64(STAMP * t as u64) - Fp::from_u64(d) + Fp::from_u64(plus)).to_u64()
}

fn io_mask(io: &IoOp) -> IoMask {
    IoMask::unpack(io.mask_a, io.mask_b).expect("rx_check holds an RX_IO op's packing")
}

/// No word accessed twice (`docs/spec/rx.md` §2.5): a call running the
/// program would have no witness.
fn touches(ops: &[RxOp]) -> Result<(), EmitError> {
    let mut words = HashSet::new();
    for (t, op) in ops.iter().enumerate() {
        let RxOp::Io(io) = op else { continue };
        let mask = io_mask(io);
        for (j, lane) in mask.lanes.iter().enumerate() {
            if !lane.acc {
                continue;
            }
            let at = Fp::from_u64(io.base) + Fp::from_u64(LANE_BYTES as u64 * j as u64);
            for word in [at, at + Fp::from_u64(4)] {
                if !words.insert((mask.abs, word.to_u64())) {
                    let (abs, offset) = (mask.abs, word.to_u64());
                    return Err(EmitError::TouchedTwice { op: t, abs, offset });
                }
            }
        }
    }
    Ok(())
}

/// Whether `op` is an `OUT1` or `OUT2`.
fn is_out(op: &RxOp) -> bool {
    matches!(op, RxOp::Arith(a) if matches!(ArithKind::from_mask(a.mask), Some(Out1 | Out2)))
}

/// L3–L5 over the program's stores (`docs/spec/recursion.md` §3.2).
fn stores(ops: &[RxOp], stores: &Stores) -> Result<(), EmitError> {
    let (targets, one): (&[Target], bool) = match stores {
        Stores::None => (&[], false),
        Stores::Phase(target) => (std::slice::from_ref(target), true),
        Stores::Last(targets) => (&targets[..], false),
    };
    let anchors = Anchors::of(ops);
    let (mut first, mut count) = (None, 0);
    for (t, op) in ops.iter().enumerate() {
        let store = match op {
            RxOp::Io(io) => Some((io, io_mask(io))).filter(|(_, m)| m.lanes.iter().any(|l| l.st)),
            _ => None,
        };
        let Some((io, mask)) = store else {
            if first.is_some() && !is_out(op) {
                return Err(EmitError::StoreNotLast { op: t });
            }
            continue;
        };
        // A store op stores and does nothing else.
        let stateless = !(mask.rd || mask.fresh || mask.perm || mask.keep);
        let only = |l: &IoLane| *l == IoLane::NONE || (l.st && !l.pout && !l.sq);
        if !stateless || !mask.lanes.iter().all(only) {
            return Err(EmitError::StoreNotLast { op: t });
        }
        if !mask.abs {
            return Err(EmitError::StoreRelative { op: t });
        }
        first.get_or_insert(t);
        count += 1;
        if one && count > 1 {
            return Err(EmitError::NotOneStore { op: t });
        }
        for (j, lane) in mask.lanes.iter().enumerate().filter(|(_, l)| l.st) {
            let addr = io.base + LANE_BYTES as u64 * j as u64;
            let Some(target) = targets.iter().find(|g| g.holds(addr)) else {
                return Err(EmitError::StoreOutside { op: t, addr });
            };
            if target.anchored && !anchors.lane(t, io, lane, j) {
                return Err(EmitError::Unanchored { op: t, slot: j });
            }
        }
    }
    if one && (count != 1 || first != Some(ops.len() - 1)) {
        let op = first.unwrap_or(ops.len());
        return Err(EmitError::NotOneStore { op });
    }
    Ok(())
}

/// Which ops read op 0 through a chain of reads (L5): a value through its
/// operands, a port through its writer, a state through the op that left
/// it, a store entry through its `TABLE`, a challenge's sums through the
/// `PICK` before. A call starting past op 0 runs none of them
/// (`docs/spec/recursion.md` §3.3). A `READ` or a `PICK` reads at an index
/// the data chooses, so its block counts only where every entry does.
struct Anchors {
    anchored: Vec<bool>,
    /// Each port an `OUT` writes, by its timestamp.
    writers: HashMap<u64, usize>,
}

impl Anchors {
    fn of(ops: &[RxOp]) -> Anchors {
        let mut a = Anchors {
            anchored: vec![false; ops.len()],
            writers: HashMap::new(),
        };
        for (t, op) in ops.iter().enumerate() {
            a.anchored[t] = t == 0 || a.reads(t, op);
        }
        a
    }

    /// The op owning timestamp `at`.
    fn op(&self, at: u64) -> bool {
        let t = usize::try_from(at / STAMP).unwrap_or(usize::MAX);
        self.anchored.get(t).copied().unwrap_or(false)
    }

    /// The `OUT` writing the port at `at`.
    fn port(&self, at: u64) -> bool {
        self.writers.get(&at).is_some_and(|&u| self.anchored[u])
    }

    /// Every one of the `len` ops from timestamp `at` on.
    fn all(&self, at: u64, len: u64) -> bool {
        (0..len).all(|k| self.op(at + STAMP * k))
    }

    /// An operand of op `t` at distance `d`: an earlier op's, or its own.
    fn operand(&self, t: usize, d: u64) -> bool {
        let at = reach(t, d, 0);
        at < STAMP * t as u64 && self.op(at)
    }

    /// Whether op `t` reads an anchored op, recording the ports it writes.
    fn reads(&mut self, t: usize, op: &RxOp) -> bool {
        let s = STAMP * t as u64;
        match *op {
            RxOp::Arith(o) => {
                let kind = ArithKind::from_mask(o.mask).expect("rx_check holds one kind");
                match kind {
                    In1 | In2 => {
                        let lanes = if kind == In1 { 1 } else { 2 };
                        (0..lanes).any(|x| self.op(reach(t, o.k0, x)))
                    }
                    Out1 | Out2 => {
                        let lanes = if kind == Out1 { 1 } else { 2 };
                        for x in 0..lanes {
                            self.writers.insert(reach(t, o.k0, x), t);
                        }
                        self.operand(t, o.da)
                    }
                    ArithKind::Read => self.operand(t, o.da) || self.all(reach(t, o.db, 0), o.k0),
                    _ => [o.da, o.db, o.dc].into_iter().any(|d| self.operand(t, d)),
                }
            }
            RxOp::Io(io) => {
                let mask = io_mask(&io);
                let pins = mask.lanes.iter().enumerate();
                (mask.rd && self.op(reach(t, io.prev, 0)))
                    || pins
                        .into_iter()
                        .any(|(j, l)| l.pin && self.port(s + LANE + j as u64))
            }
            RxOp::Chal(c) => {
                let mask = ChalMask::unpack(c.mask).expect("rx_check holds the packing");
                let sums = t > 0 && self.anchored[t - 1];
                match mask.kind() {
                    Some(ChalKind::Table) => (0..2).any(|j| self.port(s + LANE + j)),
                    Some(ChalKind::Pick) => {
                        self.all(reach(t, c.d, 0), dim(mask.fam64)) || (!mask.first && sums)
                    }
                    _ => self.all(reach(t, c.d, 0), 1) || self.all(reach(t, c.d, STAMP), 1) || sums,
                }
            }
        }
    }

    /// Whether lane slot `j` of the store op `t` stores a lane computed from
    /// op 0: by its source, a port's `OUT`, the state it reads, or a
    /// constant, which is not.
    fn lane(&self, t: usize, io: &IoOp, lane: &IoLane, j: usize) -> bool {
        let state = || io_mask(io).rd && self.op(reach(t, io.prev, 0));
        t == 0
            || (lane.pin && self.port(STAMP * t as u64 + LANE + j as u64))
            || ((lane.xr || lane.xc) && state())
    }
}
