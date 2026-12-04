//! [`rx_check`]: the programs derivation refuses (`docs/spec/rx.md` §3.3),
//! each rule read within a program's own records.
//!
//! # The rules, in one paragraph
//!
//! Op `t` of a program is at stamp `K·t`, and a distance `d` from it names
//! the op at `K·t − d` in `Fp` where that is an earlier op's stamp, and none
//! elsewhere. **Rule 1**, the forms of §5.2–§5.4, reads each op alone: its
//! mask its family's packing and one kind, its fields what its kind allows.
//! **Rule 2** pairs each read with the earlier write it reads: a used
//! `RX_ARITH` operand with an earlier `RX_ARITH` op, a port with its one
//! writer and its one reader, an `rd` with the `RX_IO` op whose output state
//! it reads and that state with its one reader, a `PICK`'s or `CHECK`'s
//! block with earlier `TABLE` ops. **Rule 3** walks the challenges: a first
//! `PICK`, its family's later `PICK`s at their offsets over the power block
//! the first reads, then its `CHECK`. A program is refused with the lowest
//! rule it breaks, at the lowest rpc breaking it, the image's programs read
//! in section order.
//!
//! The executor refuses a mask it cannot read, and a call that reads what it
//! did not write or leaves a write unread (§4.1). Every such refusal a
//! program's masks and distances decide alone is made here first, so a call
//! running a whole program meets only those its frame and its data decide.

use std::collections::HashMap;
use std::fmt;

use constants::delegation::rx::{binomial as bn, chal as ck, io as iok, LANE, SQUEEZE};
use field::Fp;
use loader::{ProgramImage, RxRecord};

use super::{programs, ArithKind, ArithOp, ChalKind, ChalMask, ChalOp, IoLane, IoMask, IoOp, RxOp};
use crate::ProgramError;

/// Op `t`'s stamp is `K·t`, its slots below `K` above it.
const K: u64 = constants::delegation::rx::K as u64;
/// An `RX_IO` op's lane slots, and its squeezed lanes.
const IO_PORTS: u64 = iok::LANES as u64;
/// A `TABLE`'s or `CHECK`'s lane slots, the two lanes of its value.
const CHAL_PORTS: u64 = 2;
/// A data `CHECK`'s lane slots: its value's two, then its coordinate's.
const DATA_PORTS: u64 = ck::COORDINATE + 1;
/// A `CHECK`'s block: its root and its nonce.
const ROOT_BLOCK: u64 = 2;
/// The longest block a `READ` indexes, `len ≤ 2^16`.
const READ_MAX: u64 = 1 << 16;
/// A `PICK`'s slots: the `r`-th covers positions `7r + 1 … 7r + 7`.
const PICK_SLOTS: u64 = ck::SLOTS as u64;

/// A clause of `docs/spec/rx.md` §3.3 that a program breaks, in the rule
/// [`RxRefusal::rule`] gives: `ProgramError::RxProgram`'s `refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RxRefusal {
    // Rule 1, an `RX_IO` op's forms (§5.2).
    /// A mask with a bit past [`IoMask`]'s packing.
    IoPacking,
    /// `fresh` and `rd`: two states.
    TwoStates,
    /// `perm` and `keep`: two outputs.
    TwoOutputs,
    /// `perm` or `keep` without `fresh` or `rd`.
    OutputWithoutState,
    /// `prev` not 0 without `rd`.
    PrevWithoutRd,
    /// A lane slot's `sq` without `fresh` or `rd`.
    SqueezeWithoutState,
    /// A lane slot with more than one source of a load (`acc` without `st`),
    /// `pin`, `xr`, `xc`, `ka_j` and `kb_j`.
    TwoSources,
    /// A lane slot's `xr` or `xc` without `fresh` or `rd`.
    StateLaneWithoutState,
    /// A lane slot's `st` without `acc` and a source other than a load.
    StoreWithoutSource,
    /// A lane slot's `ar`, `ac` or `pout` without a source.
    UseWithoutSource,
    /// A lane slot's `pout` with its `pin`.
    PoutWithPin,

    // Rule 1, an `RX_ARITH` op's forms (§5.3).
    /// A mask that is not one kind's bit.
    ArithOneKind,
    /// `k0` and `k1` that are not the kind's: `RANGE`'s `0` and `2^(32−s)`,
    /// `SPLIT`'s `2^s` and `2^(32−s)`, `16 ≤ s ≤ 32`; `READ`'s `len`,
    /// `1 ≤ len ≤ 2^16`, and 0; a port op's offset and 0; 0 and 0 but for
    /// `CONST`, whose are any.
    ArithConstants(ArithKind),

    // Rule 1, an `RX_CHAL` op's forms (§5.4).
    /// A mask with a bit past [`ChalMask`]'s packing.
    ChalPacking,
    /// A mask that is not exactly one of `table`, `pick`, `k128` and `k64`.
    ChalOneKind,
    /// `first`, `fam64` or a `bin_q` on an op that is not a `PICK`.
    PickBits,
    /// A `PICK`'s used slots not `0 … u − 1`.
    SlotsGap,
    /// A `TABLE`'s `d`, `kb`, `w` or `i` not 0.
    TableFields,
    /// A `PICK`'s `i` not 0.
    PickCoordinate,
    /// A `CHECK`'s `kb` or `w` not 0.
    CheckFields,
    /// `dyn` on an op that is not a `CHECK`.
    DynBits,
    /// A data `CHECK`'s `i` not 0: its coordinate is its port's lane.
    DataCoordinate,

    // Rule 2, a read of something an earlier op of the program wrote.
    /// An `RX_ARITH` operand the op uses at an offset naming no earlier
    /// `RX_ARITH` op.
    Operand,
    /// An `RX_ARITH` operand the op does not use at an offset other than 0.
    UnusedOperand,
    /// `INV`'s `b` at an offset other than 0: it is the op's own value.
    InverseOperand,
    /// A `READ` block that is not `len` earlier `RX_ARITH` ops.
    ReadBlock,
    /// A port read that exactly one earlier op does not write, a field
    /// reaching no port included.
    PortRead,
    /// A port written that exactly one later op does not read, a field
    /// reaching no port included.
    PortWritten,
    /// An `rd` naming no earlier `RX_IO` op under `perm` or `keep`.
    StateRead,
    /// An `RX_IO` op's output state that exactly one later op does not read.
    StateWritten,
    /// A `PICK`'s or `CHECK`'s store read naming no earlier `TABLE` block of
    /// its length: its family's powers, or a root and a nonce.
    StoreBlock,

    // Rule 3, a challenge as §2.4 lays it out.
    /// A challenge's first `PICK` not marked `first`, or a later one marked.
    FirstMark,
    /// A challenge's `r`-th `PICK` with `kb` other than `7r`.
    PickOffset,
    /// A `PICK`'s `w` other than `2^kb`.
    PickWeight,
    /// A `PICK` using other than `min(7, P − kb)` slots.
    SlotsUsed,
    /// A `PICK` of the other family than its challenge's first.
    MixedFamily,
    /// A `PICK` reading another power block than its challenge's first: a
    /// block starting at another stamp. Its sums would mix the powers of
    /// two bases, which no row sees.
    PickBlocks,
    /// A challenge's `PICK`s ending short of its `P` positions.
    Unfinished,
    /// No `CHECK` of the challenge's family right after its last `PICK`.
    NoCheck,
    /// A `CHECK` after no challenge's `PICK`s.
    LoneCheck,
}

impl RxRefusal {
    /// The rule of `docs/spec/rx.md` §3.3 the clause is in: 1, 2 or 3.
    pub fn rule(self) -> u8 {
        use RxRefusal::*;
        match self {
            IoPacking
            | TwoStates
            | TwoOutputs
            | OutputWithoutState
            | PrevWithoutRd
            | SqueezeWithoutState
            | TwoSources
            | StateLaneWithoutState
            | StoreWithoutSource
            | UseWithoutSource
            | PoutWithPin
            | ArithOneKind
            | ArithConstants(_)
            | ChalPacking
            | ChalOneKind
            | PickBits
            | SlotsGap
            | TableFields
            | PickCoordinate
            | CheckFields
            | DynBits
            | DataCoordinate => 1,
            Operand | UnusedOperand | InverseOperand | ReadBlock | PortRead | PortWritten
            | StateRead | StateWritten | StoreBlock => 2,
            FirstMark | PickOffset | PickWeight | SlotsUsed | MixedFamily | PickBlocks
            | Unfinished | NoCheck | LoneCheck => 3,
        }
    }

    /// Derivation's refusal of the op at `rpc` for this clause.
    pub fn at(self, rpc: u64) -> ProgramError {
        ProgramError::RxProgram {
            rpc,
            rule: self.rule(),
            refusal: self,
        }
    }
}

impl fmt::Display for RxRefusal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use RxRefusal::*;
        let what = match *self {
            IoPacking => "an RX_IO op's masks have a bit past their packing",
            TwoStates => "an RX_IO op reads two states, fresh and rd",
            TwoOutputs => "an RX_IO op has two outputs, perm and keep",
            OutputWithoutState => "an RX_IO op outputs a state (perm or keep) without fresh or rd",
            PrevWithoutRd => "an RX_IO op's prev is not 0 without rd",
            SqueezeWithoutState => "an RX_IO op squeezes (sq) without fresh or rd",
            TwoSources => "an RX_IO lane slot has two sources",
            StateLaneWithoutState => "an RX_IO lane slot takes xr or xc without fresh or rd",
            StoreWithoutSource => {
                "an RX_IO lane slot stores (st) without acc and a source other than a load"
            }
            UseWithoutSource => "an RX_IO lane slot's ar, ac or pout has no source",
            PoutWithPin => "an RX_IO lane slot has both pout and pin",
            ArithOneKind => "an RX_ARITH mask is not one kind's bit",
            ArithConstants(kind) => {
                return write!(f, "an RX_ARITH {kind:?} op's k0 and k1 are not its form's")
            }
            ChalPacking => "an RX_CHAL mask has a bit past its packing",
            ChalOneKind => "an RX_CHAL mask is not exactly one of table, pick, k128 and k64",
            PickBits => "an RX_CHAL op that is not a PICK has first, fam64 or a slot",
            SlotsGap => "a PICK's used slots are not slots 0 to u - 1",
            TableFields => "a TABLE's d, kb, w or i is not 0",
            PickCoordinate => "a PICK's i is not 0",
            CheckFields => "a CHECK's kb or w is not 0",
            DynBits => "an RX_CHAL op that is not a CHECK has dyn",
            DataCoordinate => "a data CHECK's i is not 0",
            Operand => "an RX_ARITH operand its op uses names no earlier RX_ARITH op",
            UnusedOperand => "an RX_ARITH operand its op does not use is at an offset other than 0",
            InverseOperand => "INV's b is at an offset other than 0",
            ReadBlock => "a READ block is not len earlier RX_ARITH ops",
            PortRead => "a port read that exactly one earlier op does not write",
            PortWritten => "a port written that exactly one later op does not read",
            StateRead => "an rd names no earlier RX_IO op with an output state",
            StateWritten => "an output state that exactly one later op does not read",
            StoreBlock => "a store read names no earlier TABLE block of its length",
            FirstMark => "a challenge's first PICK is not marked first, or a later one is",
            PickOffset => "a challenge's r-th PICK has kb other than 7r",
            PickWeight => "a PICK's w is not 2^kb",
            SlotsUsed => "a PICK uses other than min(7, P - kb) slots",
            MixedFamily => "a challenge's PICKs are of two families",
            PickBlocks => "a challenge's PICKs read two power blocks",
            Unfinished => "a challenge's PICKs end short of its positions",
            NoCheck => "a challenge has no CHECK of its family after its last PICK",
            LoneCheck => "a CHECK follows no challenge's PICKs",
        };
        f.write_str(what)
    }
}

/// Refuses an image's `.apogee.rx` where a program breaks
/// `docs/spec/rx.md` §3.3: `ProgramError::RxProgram`, naming the op's rpc,
/// the rule and the clause, for the first program in section order that
/// breaks one, the lowest rule it breaks and the lowest rpc breaking that.
/// Derivation runs it on an image declaring `RX_RUN`, before the program
/// tables.
///
/// The image's records must be ones `loader::is_rx_record` admits, as the
/// loader and the wire form's reader establish: [`RxOp::decode`] panics on
/// any other.
pub fn rx_check(image: &ProgramImage) -> Result<(), ProgramError> {
    programs(image).try_for_each(|(first, records)| {
        check(records).map_err(|(t, refusal)| refusal.at(first + t as u64))
    })
}

/// One program's first refusal, `(op, clause)`: rule 1 at every op, then
/// rule 2, then rule 3, each from op 0.
fn check(records: &[RxRecord]) -> Result<(), (usize, RxRefusal)> {
    let ops = records
        .iter()
        .enumerate()
        .map(|(t, record)| form(record).map_err(|refusal| (t, refusal)))
        .collect::<Result<Vec<Op>, _>>()?;
    reads(&ops)?;
    challenges(&ops)
}

// ---------------------------------------------------------------------------
// Rule 1: the forms
// ---------------------------------------------------------------------------

/// An op whose forms hold, as rules 2 and 3 read it.
#[derive(Clone, Copy, Debug)]
enum Op {
    Io(IoOp, IoMask),
    Arith(ArithOp, ArithKind),
    Table,
    Pick(ChalOp, ChalMask),
    /// A `CHECK`: its root's distance, its family, `FAMILY_64`'s where
    /// `fam64`, and whether it is in the data mode, reading its coordinate
    /// at its lane slot 2.
    Check {
        d: u64,
        fam64: bool,
        data: bool,
    },
}

/// `record`'s op, or the form it breaks (§5.2–§5.4).
fn form(record: &RxRecord) -> Result<Op, RxRefusal> {
    match RxOp::decode(record) {
        RxOp::Io(op) => io_form(op),
        RxOp::Arith(op) => arith_form(op),
        RxOp::Chal(op) => chal_form(op),
    }
}

/// A lane slot's sources: a load (`acc` without `st`), `pin`, `xr`, `xc`,
/// `ka_j` and `kb_j`.
fn sources(lane: &IoLane) -> usize {
    [
        lane.acc && !lane.st,
        lane.pin,
        lane.xr,
        lane.xc,
        lane.ka,
        lane.kb,
    ]
    .into_iter()
    .filter(|&on| on)
    .count()
}

/// An `RX_IO` op's forms (`docs/spec/rx.md` §5.2), in the page's order.
fn io_form(op: IoOp) -> Result<Op, RxRefusal> {
    use RxRefusal::*;
    let mask = IoMask::unpack(op.mask_a, op.mask_b).ok_or(IoPacking)?;
    let state = mask.fresh || mask.rd;
    if mask.fresh && mask.rd {
        return Err(TwoStates);
    }
    if mask.perm && mask.keep {
        return Err(TwoOutputs);
    }
    if (mask.perm || mask.keep) && !state {
        return Err(OutputWithoutState);
    }
    if op.prev != 0 && !mask.rd {
        return Err(PrevWithoutRd);
    }
    for lane in &mask.lanes {
        let sources = sources(lane);
        if lane.sq && !state {
            return Err(SqueezeWithoutState);
        }
        if sources > 1 {
            return Err(TwoSources);
        }
        if (lane.xr || lane.xc) && !state {
            return Err(StateLaneWithoutState);
        }
        // Under `st` a slot is no load, so its one source is another.
        if lane.st && !(lane.acc && sources == 1) {
            return Err(StoreWithoutSource);
        }
        if (lane.ar || lane.ac || lane.pout) && sources == 0 {
            return Err(UseWithoutSource);
        }
        if lane.pout && lane.pin {
            return Err(PoutWithPin);
        }
    }
    Ok(Op::Io(op, mask))
}

/// The `s` of a `k1 = 2^(32−s)` with `16 ≤ s ≤ 32`, `RANGE`'s and
/// `SPLIT`'s, or `None` for a `k1` no such `s` gives.
fn bound(k1: u64) -> Option<u32> {
    (k1.is_power_of_two() && k1 <= 1 << 16).then(|| 32 - k1.trailing_zeros())
}

/// An `RX_ARITH` op's forms (`docs/spec/rx.md` §5.3): one kind, and its
/// constants.
fn arith_form(op: ArithOp) -> Result<Op, RxRefusal> {
    use ArithKind::*;
    let kind = ArithKind::from_mask(op.mask).ok_or(RxRefusal::ArithOneKind)?;
    let (k0, k1) = (op.k0, op.k1);
    let holds = match kind {
        Const => true,
        Range => k0 == 0 && bound(k1).is_some(),
        Split => bound(k1).is_some_and(|s| k0 == 1 << s),
        Read => (1..=READ_MAX).contains(&k0) && k1 == 0,
        // `k0` is the port's offset, which rule 2 pairs.
        In1 | In2 | Out1 | Out2 => k1 == 0,
        Add | Sub | Mul | MulAdd | Inv | AssertEq | AssertZero => k0 == 0 && k1 == 0,
    };
    match holds {
        true => Ok(Op::Arith(op, kind)),
        false => Err(RxRefusal::ArithConstants(kind)),
    }
}

/// An `RX_CHAL` op's forms (`docs/spec/rx.md` §5.4); a `PICK`'s `kb` and
/// `w` are rule 3's, its `d` and a `CHECK`'s rule 2's.
fn chal_form(op: ChalOp) -> Result<Op, RxRefusal> {
    use RxRefusal::*;
    let mask = ChalMask::unpack(op.mask).ok_or(ChalPacking)?;
    let kind = mask.kind().ok_or(ChalOneKind)?;
    let slots = mask.bin.iter().filter(|&&on| on).count();
    if kind != ChalKind::Pick && (mask.first || mask.fam64 || slots != 0) {
        return Err(PickBits);
    }
    if mask.data && !matches!(kind, ChalKind::Check128 | ChalKind::Check64) {
        return Err(DynBits);
    }
    if mask.used() != slots {
        return Err(SlotsGap);
    }
    match kind {
        ChalKind::Table if (op.d, op.kb, op.w, op.i) != (0, 0, 0, 0) => Err(TableFields),
        ChalKind::Table => Ok(Op::Table),
        ChalKind::Pick if op.i != 0 => Err(PickCoordinate),
        ChalKind::Pick => Ok(Op::Pick(op, mask)),
        ChalKind::Check128 | ChalKind::Check64 if op.kb != 0 || op.w != 0 => Err(CheckFields),
        ChalKind::Check128 | ChalKind::Check64 if mask.data && op.i != 0 => Err(DataCoordinate),
        ChalKind::Check128 | ChalKind::Check64 => Ok(Op::Check {
            d: op.d,
            fam64: kind == ChalKind::Check64,
            data: mask.data,
        }),
    }
}

// ---------------------------------------------------------------------------
// Rule 2: every read of an earlier write
// ---------------------------------------------------------------------------

/// Op `t`'s stamp.
fn stamp(t: usize) -> u64 {
    K * t as u64
}

/// `K·t − d + plus` in `Fp`: the timestamp a field of op `t` names, as its
/// row computes it.
fn reach(t: usize, d: u64, plus: u64) -> u64 {
    (Fp::from_u64(stamp(t)) - Fp::from_u64(d) + Fp::from_u64(plus)).to_u64()
}

/// The op distance `d` before op `t` names: one whose stamp is `K·t − d`,
/// below op `t`'s.
fn earlier(t: usize, d: u64) -> Option<usize> {
    let at = reach(t, d, 0);
    (at < stamp(t) && at.is_multiple_of(K)).then_some((at / K) as usize)
}

/// Whether the `len` ops from distance `d` before op `t` on are all earlier
/// than it and each `is`'s.
fn block(ops: &[Op], t: usize, d: u64, len: u64, is: fn(&Op) -> bool) -> bool {
    let at = reach(t, d, 0);
    let first = at / K;
    at.is_multiple_of(K)
        && first + len <= t as u64
        && (first..first + len).all(|u| is(&ops[u as usize]))
}

fn is_value(op: &Op) -> bool {
    matches!(op, Op::Arith(..))
}

fn is_table(op: &Op) -> bool {
    matches!(op, Op::Table)
}

/// An `RX_IO` op with an output state an `rd` can read.
fn outputs(op: &Op) -> bool {
    matches!(op, Op::Io(_, mask) if mask.perm || mask.keep)
}

/// What a timestamp is among the program's ports (`docs/spec/rx.md` §2.1,
/// §4.2).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Port {
    /// A lane slot: one of an `RX_IO` op's eight, of a `TABLE`'s or
    /// `CHECK`'s two, or a data `CHECK`'s three.
    Lane,
    /// One of an `RX_IO` op's squeezed lanes.
    Squeeze,
}

/// The port at timestamp `at`, if it is one.
fn port(ops: &[Op], at: u64) -> Option<Port> {
    let op = ops.get(usize::try_from(at / K).ok()?)?;
    let slot = at % K;
    let lanes = match op {
        Op::Io(..) => IO_PORTS,
        Op::Check { data: true, .. } => DATA_PORTS,
        Op::Table | Op::Check { .. } => CHAL_PORTS,
        Op::Arith(..) | Op::Pick(..) => return None,
    };
    if (LANE..LANE + lanes).contains(&slot) {
        Some(Port::Lane)
    } else if matches!(op, Op::Io(..)) && (SQUEEZE..SQUEEZE + IO_PORTS).contains(&slot) {
        Some(Port::Squeeze)
    } else {
        None
    }
}

/// A port an op writes or reads, at its timestamp: `None` where an `IN`'s
/// or `OUT`'s field reaches no port it may address, an `OUT` a lane slot
/// and an `IN` a lane slot or a squeezed lane.
#[derive(Clone, Copy)]
struct Access {
    at: Option<u64>,
    write: bool,
}

/// Op `t`'s accesses of ports, its reads first.
fn accesses(ops: &[Op], t: usize) -> Vec<Access> {
    let s = stamp(t);
    let own = |at: u64, write: bool| Access {
        at: Some(at),
        write,
    };
    let mut out = Vec::new();
    match ops[t] {
        Op::Io(_, mask) => {
            for (j, lane) in (0..).zip(&mask.lanes) {
                if lane.pin {
                    out.push(own(s + LANE + j, false));
                }
                if lane.pout {
                    out.push(own(s + LANE + j, true));
                }
                if lane.sq {
                    out.push(own(s + SQUEEZE + j, true));
                }
            }
        }
        Op::Table => out.extend((0..CHAL_PORTS).map(|j| own(s + LANE + j, false))),
        Op::Check { data, .. } => {
            if data {
                out.push(own(s + LANE + ck::COORDINATE, false));
            }
            out.extend((0..CHAL_PORTS).map(|j| own(s + LANE + j, true)));
        }
        Op::Arith(op, kind) => {
            let (lanes, write) = match kind {
                ArithKind::In1 => (1, false),
                ArithKind::In2 => (2, false),
                ArithKind::Out1 => (1, true),
                ArithKind::Out2 => (2, true),
                _ => (0, false),
            };
            for x in 0..lanes {
                let at = reach(t, op.k0, x);
                let addressed = match port(ops, at) {
                    Some(Port::Lane) => true,
                    Some(Port::Squeeze) => !write,
                    None => false,
                };
                out.push(Access {
                    at: addressed.then_some(at),
                    write,
                });
            }
        }
        Op::Pick(..) => {}
    }
    out.sort_by_key(|access| access.write);
    out
}

/// A port's writers and readers: how many, and the last of each.
#[derive(Clone, Copy, Default)]
struct Ends {
    writers: u32,
    writer: usize,
    readers: u32,
    reader: usize,
}

/// How an `RX_ARITH` kind reads one of its operands (`docs/spec/rx.md`
/// §2.2).
#[derive(Clone, Copy)]
enum Use {
    /// Its rule names it: an earlier `RX_ARITH` op's value.
    Used,
    /// Its rule does not: read at offset 0, the op's own value.
    Unused,
    /// `INV`'s `b`, which is its value `o`: at offset 0.
    Inverse,
    /// `READ`'s `b`: value `idx` of the `len` from its offset.
    Block,
}

/// How `kind` reads `a`, `b` and `c`.
fn uses(kind: ArithKind) -> [Use; 3] {
    use ArithKind::*;
    use Use::{Block, Inverse, Unused, Used};
    match kind {
        Const | In1 | In2 => [Unused; 3],
        Add | Sub | Mul | AssertEq => [Used, Used, Unused],
        MulAdd => [Used; 3],
        Inv => [Used, Inverse, Unused],
        AssertZero | Range | Split | Out1 | Out2 => [Used, Unused, Unused],
        Read => [Used, Block, Unused],
    }
}

/// Op `t`'s operands, each at the offset its kind reads it at.
fn operands(ops: &[Op], t: usize, op: &ArithOp, kind: ArithKind) -> Result<(), RxRefusal> {
    for (how, d) in uses(kind).into_iter().zip([op.da, op.db, op.dc]) {
        let (holds, refusal) = match how {
            Use::Used => (
                earlier(t, d).is_some_and(|u| is_value(&ops[u])),
                RxRefusal::Operand,
            ),
            Use::Unused => (d == 0, RxRefusal::UnusedOperand),
            Use::Inverse => (d == 0, RxRefusal::InverseOperand),
            // `len` is `k0`, between 1 and `2^16` by its form.
            Use::Block => (block(ops, t, d, op.k0, is_value), RxRefusal::ReadBlock),
        };
        if !holds {
            return Err(refusal);
        }
    }
    Ok(())
}

/// Rule 2 over a program whose forms hold, op by op: its operands, its
/// ports, its states, its blocks.
fn reads(ops: &[Op]) -> Result<(), (usize, RxRefusal)> {
    use RxRefusal::*;
    let mut ports: HashMap<u64, Ends> = HashMap::new();
    // How many `rd`s name each op.
    let mut states: HashMap<usize, u32> = HashMap::new();
    for (t, op) in ops.iter().enumerate() {
        for access in accesses(ops, t) {
            let Some(at) = access.at else { continue };
            let ends = ports.entry(at).or_default();
            if access.write {
                ends.writers += 1;
                ends.writer = t;
            } else {
                ends.readers += 1;
                ends.reader = t;
            }
        }
        if let Op::Io(io, mask) = *op {
            if let Some(w) = earlier(t, io.prev).filter(|_| mask.rd) {
                *states.entry(w).or_default() += 1;
            }
        }
    }
    for (t, op) in ops.iter().enumerate() {
        let at = |refusal| (t, refusal);
        if let Op::Arith(arith, kind) = *op {
            operands(ops, t, &arith, kind).map_err(at)?;
        }
        for access in accesses(ops, t) {
            let ends = access.at.and_then(|p| ports.get(&p));
            let (paired, refusal) = match access.write {
                false => (
                    ends.is_some_and(|e| e.writers == 1 && e.writer < t),
                    PortRead,
                ),
                true => (
                    ends.is_some_and(|e| e.readers == 1 && e.reader > t),
                    PortWritten,
                ),
            };
            if !paired {
                return Err(at(refusal));
            }
        }
        match *op {
            Op::Io(io, mask) => {
                if mask.rd && !earlier(t, io.prev).is_some_and(|w| outputs(&ops[w])) {
                    return Err(at(StateRead));
                }
                if outputs(op) && states.get(&t) != Some(&1) {
                    return Err(at(StateWritten));
                }
            }
            Op::Pick(pick, mask) => {
                if !block(ops, t, pick.d, dim(mask.fam64), is_table) {
                    return Err(at(StoreBlock));
                }
            }
            Op::Check { d, .. } => {
                if !block(ops, t, d, ROOT_BLOCK, is_table) {
                    return Err(at(StoreBlock));
                }
            }
            Op::Arith(..) | Op::Table => {}
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Rule 3: the challenges
// ---------------------------------------------------------------------------

/// A family's positions `P`: 41 for `FAMILY_64`, 31 for `FAMILY_128`.
fn positions(fam64: bool) -> u64 {
    u64::from(match fam64 {
        true => bn::POSITIONS_64,
        false => bn::POSITIONS_128,
    })
}

/// A family's powers, the block a `PICK` reads: 64 or 128.
fn dim(fam64: bool) -> u64 {
    u64::from(match fam64 {
        true => bn::DIM_64,
        false => bn::DIM_128,
    })
}

/// A challenge in progress: its family, how many `PICK`s it has had, and
/// its power block, the stamp its first `PICK`'s block starts at.
#[derive(Clone, Copy)]
struct Open {
    fam64: bool,
    picks: u64,
    block: u64,
}

impl Open {
    /// Whether it owes a `PICK`: its `PICK`s so far cover `7·picks` of its
    /// `P` positions, fewer than all.
    fn owes_pick(self) -> bool {
        PICK_SLOTS * self.picks < positions(self.fam64)
    }

    /// Whether it takes `pick`, whose block starts at stamp `block`, as the
    /// `PICK` it owes, its `r`-th, `r = picks`: marked `first` exactly as the
    /// first, of its family and over its power block, at `kb = 7r` and `w =
    /// 2^kb`, using `min(7, P − kb)` slots.
    fn takes(self, block: u64, pick: &ChalOp, mask: &ChalMask) -> Result<(), RxRefusal> {
        use RxRefusal::*;
        let kb = PICK_SLOTS * self.picks;
        if mask.first != (self.picks == 0) {
            return Err(FirstMark);
        }
        if mask.fam64 != self.fam64 {
            return Err(MixedFamily);
        }
        if block != self.block {
            return Err(PickBlocks);
        }
        if pick.kb != kb {
            return Err(PickOffset);
        }
        if pick.w != 1 << kb {
            return Err(PickWeight);
        }
        if mask.used() as u64 != PICK_SLOTS.min(positions(self.fam64) - kb) {
            return Err(SlotsUsed);
        }
        Ok(())
    }
}

/// Rule 3 over a program whose forms and reads hold: each challenge its
/// `PICK`s, over one power block, then its `CHECK`, consecutive, as its
/// sums ask (§4.2). A `PICK`'s block starts at the stamp `K·t − d`, which
/// rule 2 has held to an earlier `TABLE`'s.
fn challenges(ops: &[Op]) -> Result<(), (usize, RxRefusal)> {
    use RxRefusal::*;
    let mut open: Option<Open> = None;
    for (t, op) in ops.iter().enumerate() {
        let at = |refusal| (t, refusal);
        match *op {
            Op::Pick(pick, mask) => {
                let block = reach(t, pick.d, 0);
                let challenge = match open {
                    None => Open {
                        fam64: mask.fam64,
                        picks: 0,
                        block,
                    },
                    Some(c) if c.owes_pick() => c,
                    Some(_) => return Err(at(NoCheck)),
                };
                challenge.takes(block, &pick, &mask).map_err(at)?;
                open = Some(Open {
                    picks: challenge.picks + 1,
                    ..challenge
                });
            }
            Op::Check { fam64, .. } => match open {
                None => return Err(at(LoneCheck)),
                Some(c) if c.owes_pick() => return Err(at(Unfinished)),
                Some(c) if c.fam64 != fam64 => return Err(at(NoCheck)),
                Some(_) => open = None,
            },
            Op::Io(..) | Op::Arith(..) | Op::Table => match open {
                None => {}
                Some(c) if c.owes_pick() => return Err(at(Unfinished)),
                Some(_) => return Err(at(NoCheck)),
            },
        }
    }
    match open {
        None => Ok(()),
        Some(c) => Err((
            ops.len() - 1,
            if c.owes_pick() { Unfinished } else { NoCheck },
        )),
    }
}
