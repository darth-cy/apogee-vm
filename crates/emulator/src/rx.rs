//! `RX_RUN`, the recursion coprocessor's call (`docs/spec/rx.md` §2, §4,
//! §7): [`Machine::rx_run`] runs the ops a frame names and returns their
//! entries, and the recorder pushes them family by family.
//!
//! # A call, in one paragraph
//!
//! Op `i` is rpc `rpc_0 + i` of the image's programs concatenated, at stamp
//! `K·i`. An `RX_ARITH` op defines a value of `Fp2` in the call's value store
//! and a `TABLE` op an entry in its challenge store, each keyed by its op; a
//! store read names a stamp by a distance, an earlier op's, or the op's own
//! where an operand is unused. Every other tuple an op writes into `RX` — a
//! port's lane, a challenge's sums, an output state's pair — is pending until
//! the one op that reads it takes it, and a call ends with none pending: so a
//! call this runs is one whose `RX` space balances, as a witness's must
//! (§6.2, §6.3). `RX_CONTROL` and the permutations' inner boundaries balance
//! by construction and are not kept. RAM is accessed at the call's one
//! timestamp, each word once, the frame's included, so a load reads a word as
//! the call found it, and what an op stores is written when the call
//! returns.
//!
//! An op's mask is read only as far as running it needs (§4.1): derivation
//! holds every op to its forms (§3.3), and where a form would leave a value
//! free, this runs the op with that value 0, as a fill would.
//!
//! `PICK` and `CHECK` are [`chal`]'s, which draws a challenge's member with
//! the native verifier's sampler (§2.4).

mod chal;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};

use constants::delegation::rx::{
    chal::SLOTS, io::LANES, COUNT, DATA, FRAME, IO_WORDS, K, LANE, MAX_OPS, OUTPUT, PROG, SQUEEZE,
    ZERO,
};
use constants::family;
use field::{Fp, Fp2};
use loader::RxRecord;
use program::rx::{
    ArithCarry, ArithKind, ArithOp, ChalCarry, ChalKind, ChalMask, ChalOp, ChalSlot, ChalSums,
    IoCarry, IoMask, IoOp, RoundsCarry, RxOp,
};
use program::FamilyId;
use trace::Query;
use transcript::WIDTH;

use super::{EmuError, Flush, Invocation, Machine, Recorder};

/// A state's pairs, two lanes each.
const PAIRS: usize = WIDTH / 2;

/// What an `RX_RUN` call's entries carry beside its frame's, family by
/// family, in the order the recorder pushes them (`docs/spec/rx.md` §7). The
/// frame's `RX_IO` entry is the invocation's frame words and carries
/// [`IoCarry::FRAME`], so it is not here.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct RxEntries {
    /// Each `RX_IO` op's entry, in op order.
    pub(crate) io: Vec<IoEntry>,
    /// Each `RX_ARITH` op's carry.
    pub(crate) arith: Vec<ArithCarry>,
    /// Each `RX_CHAL` op's carry.
    pub(crate) chal: Vec<ChalCarry>,
    /// Each permutation's carry, in its op's order: an `RX_IO` op's under
    /// `perm`, or a `CHECK`'s.
    pub(crate) rounds: Vec<RoundsCarry>,
}

/// An `RX_IO` op's entry (`delegation::Per::RxIo`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IoEntry {
    /// The op's `addr`, `base + dp`, or `base` under `abs`, computed in `Fp`:
    /// word `w` is at `addr + 4w`. An op accessing any word has an address
    /// here; one accessing none may name a value at or above `2^32`, which is
    /// recorded as 0. A fill computes the row's `addr` from the op's fields
    /// and `dp`, never from this.
    pub(crate) base: u32,
    /// Word `w`, lane `⌊w/2⌋`'s low or high word: `(address, old, new)`, its
    /// value before the call and after, the same for a load; `None` where
    /// the op does not access it.
    pub(crate) words: [Option<(u32, u32, u32)>; IO_WORDS],
    pub(crate) carry: IoCarry,
}

/// What an op defined, by op.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stored {
    /// Nothing a store read may find: an `RX_IO` op, a `PICK`, a `CHECK`, or
    /// an op not yet run.
    Nothing,
    /// An `RX_ARITH` op's value, in the value store.
    Value(Fp2),
    /// A `TABLE` op's entry, in the challenge store.
    Entry(Fp2),
}

/// Where a store read lands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Key {
    /// On the reading op's own key: an unused operand's, or a `TABLE`'s.
    Own,
    /// On an earlier op's.
    Earlier(usize),
}

/// An `RX_ARITH` operand as read: the op's own value, defined by the op
/// itself, or an earlier op's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operand {
    Own,
    Value(Fp2),
}

/// Op `i`'s stamp, `K·i`.
fn stamp(i: u32) -> u64 {
    K as u64 * i as u64
}

/// `at − d + plus` in `Fp`: a timestamp a field names, as a row computes it.
fn shifted(at: u64, d: u64, plus: u64) -> u64 {
    (Fp::from_u64(at) - Fp::from_u64(d) + Fp::from_u64(plus)).to_u64()
}

/// Where op `i`'s store read at `K·i − d + K·x` lands, or `None` where no
/// op of the call is keyed: past the call's start, at a later op, or between
/// stamps.
fn key(i: u32, d: u64, x: u64) -> Option<Key> {
    let s = stamp(i);
    let at = shifted(s, d, 0);
    let at = (Fp::from_u64(at) + Fp::from_u64(K as u64) * Fp::from_u64(x)).to_u64();
    if at == s {
        Some(Key::Own)
    } else if at < s && at.is_multiple_of(K as u64) {
        Some(Key::Earlier((at / K as u64) as usize))
    } else {
        None
    }
}

/// Whether `v` is a halfword, a `RANGE16` lookup's.
fn half(v: Fp) -> bool {
    v.to_u64() < 1 << 16
}

/// `RX_ARITH`'s bound gadget over `x = rl + 2^16·rh`: `rl` and `rh`
/// halfwords, so `x` below `2^32`, and `rt = k1·rh` a third
/// (`docs/spec/rx.md` §5.3).
fn bounded(x: Fp, k1: Fp) -> bool {
    let x = x.to_u64();
    x < 1 << 32 && half(k1 * Fp::from_u64(x >> 16))
}

/// A lane's two words, low first.
fn lane_words(lane: Fp) -> (u32, u32) {
    let v = lane.to_u64();
    (v as u32, (v >> 32) as u32)
}

/// `v` as its carry's two values, `c0` then `c1`.
fn pair(v: Fp2) -> [u64; 2] {
    [v.c0.to_u64(), v.c1.to_u64()]
}

impl Machine<'_> {
    /// The `RX_RUN` call over the frame at `base`, whose words are `frame`
    /// (`constants::delegation::rx`): the entries of the ops `rpc_0 … rpc_0 +
    /// n − 1` it runs (`docs/spec/rx.md` §2, §7). It writes nothing into its
    /// frame; what its ops store is in their entries' words, which the
    /// caller writes.
    ///
    /// The caller owes what `docs/spec/rx.md` §4.1 lists. Any other call is
    /// refused as `EmuError::DelegationFrame`, a lane no load could read as
    /// `OutOfBounds`, each before RAM changes. Under a tracer, a call whose
    /// `RX_ARITH` or `RX_CHAL` entries no shard holds is refused too, as
    /// `EmuError::DelegationCallTooLong` ([`Recorder::rx_whole`], §7).
    pub(crate) fn rx_run(&self, pc: u32, base: u32, frame: &[u32]) -> Result<RxEntries, EmuError> {
        let refuse = |detail| EmuError::DelegationFrame { pc, detail };
        let (rpc_0, n, dp) = (frame[PROG], frame[COUNT], frame[DATA]);
        if n >= MAX_OPS {
            return Err(refuse("rx_run's count is not below 2^20"));
        }
        if frame[ZERO] != 0 {
            return Err(refuse("rx_run's ZERO word is not 0"));
        }
        // `n = 0` names no op, so any `rpc_0` will do.
        let first = rpc_0 as usize;
        let ops = match n {
            0 => &[][..],
            _ => self
                .rx
                .get(first..first + n as usize)
                .ok_or(refuse("rx_run runs an op past the image's programs"))?,
        };
        let mut call = Call {
            machine: self,
            pc,
            rpc_0: rpc_0 as u64,
            dp,
            ops,
            stored: vec![Stored::Nothing; n as usize],
            pending: HashMap::new(),
            touched: (0..FRAME as u32).map(|w| base + 4 * w).collect(),
            current: None,
            entries: RxEntries::default(),
        };
        for i in 0..n {
            call.op(i)?;
        }
        if !call.pending.is_empty() {
            return Err(refuse("rx_run writes a tuple no op of the call reads"));
        }
        // A tracer holds a call's entries of `RX_ARITH` and `RX_CHAL` in one
        // shard of each, so it refuses a call above a height here, before
        // the call's cycle is recorded (§7).
        if let Some(recorder) = &self.recorder {
            recorder.rx_whole(pc, &call.entries)?;
        }
        Ok(call.entries)
    }
}

/// One call in progress: its ops, what they have defined and written, and
/// their entries so far.
struct Call<'m, 'a> {
    machine: &'m Machine<'a>,
    pc: u32,
    /// The rpc of op 0, the frame's `PROG`.
    rpc_0: u64,
    /// `dp`, the frame's `DATA`.
    dp: u32,
    /// Op `i`'s record.
    ops: &'m [RxRecord],
    /// What op `i` defined in a store.
    stored: Vec<Stored>,
    /// Each `RX` tuple written and not yet read, `(x, y)` by timestamp.
    pending: HashMap<u64, [Fp; 2]>,
    /// Every RAM word the call has accessed, its frame's first.
    touched: HashSet<u32>,
    /// The challenge whose `PICK`s are running: drawn at its first `PICK`,
    /// dropped at its `CHECK` ([`chal`]).
    current: Option<chal::Challenge>,
    entries: RxEntries,
}

impl Call<'_, '_> {
    fn refuse(&self, detail: &'static str) -> EmuError {
        EmuError::DelegationFrame {
            pc: self.pc,
            detail,
        }
    }

    /// Run op `i`.
    fn op(&mut self, i: u32) -> Result<(), EmuError> {
        let record = self.ops[i as usize];
        if !loader::is_rx_record(&record) {
            return Err(self.refuse("rx_run runs a record the loader refuses"));
        }
        let rpc = self.rpc_0 + i as u64;
        match RxOp::decode(&record) {
            RxOp::Io(op) => self.io(i, rpc, &op),
            RxOp::Arith(op) => self.arith(i, rpc, &op),
            RxOp::Chal(op) => {
                let mask = ChalMask::unpack(op.mask).ok_or_else(|| {
                    self.refuse("rx_run's RX_CHAL mask has a bit past its packing")
                })?;
                match mask.kind() {
                    Some(ChalKind::Table) => self.table(i, rpc, &op),
                    Some(kind) => self.challenge(i, rpc, &op, &mask, kind),
                    None => Err(self.refuse("rx_run's RX_CHAL op is not one kind")),
                }
            }
        }
    }

    // -- the tuples of `RX` -----------------------------------------------

    /// Write `(x, y)` at timestamp `at` of `RX`, for the one later row that
    /// reads it.
    fn write(&mut self, at: u64, x: Fp, y: Fp) -> Result<(), EmuError> {
        match self.pending.insert(at, [x, y]) {
            None => Ok(()),
            Some(_) => Err(self.refuse("rx_run writes a tuple twice")),
        }
    }

    /// Read and take the tuple at timestamp `at` of `RX`, which an earlier
    /// row wrote and none has read.
    fn read(&mut self, at: u64) -> Result<[Fp; 2], EmuError> {
        match self.pending.remove(&at) {
            Some(tuple) => Ok(tuple),
            None => Err(self.refuse("rx_run reads a tuple no earlier op of the call wrote")),
        }
    }

    /// Read the port at `at`: a lane, `(lane, 0)`.
    fn port(&mut self, at: u64) -> Result<Fp, EmuError> {
        match self.read(at)? {
            [lane, y] if y == Fp::ZERO => Ok(lane),
            _ => Err(self.refuse("rx_run reads a port whose tuple is not a lane")),
        }
    }

    /// Write `state`'s first `pairs` pairs as op `i`'s output state.
    fn output(&mut self, i: u32, state: &[Fp; WIDTH], pairs: usize) -> Result<(), EmuError> {
        for m in 0..pairs {
            let at = stamp(i) + OUTPUT + m as u64;
            self.write(at, state[2 * m], state[2 * m + 1])?;
        }
        Ok(())
    }

    /// Op `i`'s permutation of `y`: its `RX_ROUNDS` entry, which carries
    /// `u = M_E·y`, and `P(y)`, whose pairs row 14 writes as op `i`'s output
    /// state, all eight or under `narrow` pairs 0 and 1 (`docs/spec/rx.md`
    /// §5.5). Returns `P(y)`.
    fn permute(&mut self, i: u32, narrow: bool, y: [Fp; WIDTH]) -> Result<[Fp; WIDTH], EmuError> {
        let (mut u, mut out) = (y, y);
        transcript::external(&mut u);
        transcript::poseidon2_permute(&mut out);
        self.entries.rounds.push(RoundsCarry {
            i: i as u64,
            narrow,
            u: u.map(Fp::to_u64),
        });
        self.output(i, &out, if narrow { 2 } else { PAIRS })?;
        Ok(out)
    }

    // -- the stores --------------------------------------------------------

    /// Op `i`'s `RX_ARITH` operand at `K·i − d + K·x`.
    fn operand(&self, i: u32, d: u64, x: u64) -> Result<Operand, EmuError> {
        match key(i, d, x) {
            Some(Key::Own) => Ok(Operand::Own),
            Some(Key::Earlier(j)) => match self.stored[j] {
                Stored::Value(v) => Ok(Operand::Value(v)),
                _ => Err(self.refuse("rx_run reads a value no earlier op of the call defined")),
            },
            None => Err(self.refuse("rx_run reads a value no earlier op of the call defined")),
        }
    }

    /// Op `i`'s challenge store read at `K·i − d + K·x`: a `TABLE` op's
    /// entry, the op's own where it is one.
    fn entry(&self, i: u32, d: u64, x: u64) -> Result<Fp2, EmuError> {
        let j = match key(i, d, x) {
            Some(Key::Own) => i as usize,
            Some(Key::Earlier(j)) => j,
            None => {
                return Err(self.refuse("rx_run reads an entry no TABLE op of the call defined"))
            }
        };
        match self.stored[j] {
            Stored::Entry(v) => Ok(v),
            _ => Err(self.refuse("rx_run reads an entry no TABLE op of the call defined")),
        }
    }

    // -- RAM ---------------------------------------------------------------

    /// The word at `addr`, which the call accesses here for its only time,
    /// checked as a load's: `(word, value)`.
    fn access(&mut self, addr: u64) -> Result<(u32, u32), EmuError> {
        let word = self.machine.data_word(self.pc, addr, 4)?;
        if !self.touched.insert(word) {
            return Err(self.refuse("rx_run accesses a word twice"));
        }
        Ok((word, self.machine.word(word)))
    }

    // -- the ops -----------------------------------------------------------

    /// An `RX_IO` op (`docs/spec/rx.md` §2.3, §5.2): it reads a state `X`,
    /// squeezes from it, fills its lane slots, overwrites `X` into `Y`,
    /// stores and sends lanes, and outputs `P(Y)` or `Y`.
    fn io(&mut self, i: u32, rpc: u64, op: &IoOp) -> Result<(), EmuError> {
        let mask = IoMask::unpack(op.mask_a, op.mask_b)
            .ok_or_else(|| self.refuse("rx_run's RX_IO mask has a bit past its packing"))?;
        if mask.fresh && mask.rd {
            return Err(self.refuse("rx_run's RX_IO op reads two states"));
        }
        if mask.perm && mask.keep {
            return Err(self.refuse("rx_run's RX_IO op has two outputs"));
        }
        let s = stamp(i);
        // `X`: the transcript's initial state, the output state of the op
        // `prev` before, or none, zeros.
        let mut x = [Fp::ZERO; WIDTH];
        if mask.fresh {
            x = transcript::initial_state();
        } else if mask.rd {
            for m in 0..PAIRS {
                [x[2 * m], x[2 * m + 1]] = self.read(shifted(s, op.prev, OUTPUT + m as u64))?;
            }
        }
        for (j, lane) in mask.lanes.iter().enumerate() {
            if lane.sq {
                self.write(s + SQUEEZE + j as u64, x[j], Fp::ZERO)?;
            }
        }
        let dp = if mask.abs { 0 } else { self.dp as u64 };
        let addr = (Fp::from_u64(op.base) + Fp::from_u64(dp)).to_u64();
        if mask.lanes.iter().any(|lane| lane.acc) && !addr.is_multiple_of(4) {
            return Err(self.refuse("rx_run's RX_IO lanes are not word-aligned"));
        }
        let (mut v, mut ports) = ([Fp::ZERO; LANES], [0u64; LANES]);
        let mut words = [None; IO_WORDS];
        for (j, lane) in mask.lanes.iter().enumerate() {
            let load = lane.acc && !lane.st;
            let sources = [load, lane.pin, lane.xr, lane.xc, lane.ka, lane.kb];
            if sources.iter().filter(|&&on| on).count() > 1 {
                return Err(self.refuse("rx_run's RX_IO op names two sources for one lane"));
            }
            let ram = match lane.acc {
                true => {
                    let at = addr + 8 * j as u64;
                    Some((self.access(at)?, self.access(at + 4)?))
                }
                false => None,
            };
            v[j] = match ram {
                Some(((_, lo), (_, hi))) if load => {
                    Fp::from_canonical(lo as u64 | (hi as u64) << 32)
                        .ok_or_else(|| self.refuse("rx_run loads a lane at or above p"))?
                }
                _ if lane.pin => {
                    let q = self.port(s + LANE + j as u64)?;
                    ports[j] = q.to_u64();
                    q
                }
                _ if lane.xr => x[j],
                _ if lane.xc => x[LANES + j],
                _ if lane.ka => Fp::from_u64(op.ka),
                _ if lane.kb => Fp::from_u64(op.kb),
                _ => Fp::ZERO,
            };
            if let Some(((a0, w0), (a1, w1))) = ram {
                let (n0, n1) = if lane.st { lane_words(v[j]) } else { (w0, w1) };
                words[2 * j] = Some((a0, w0, n0));
                words[2 * j + 1] = Some((a1, w1, n1));
            }
        }
        let mut y = x;
        for (j, lane) in mask.lanes.iter().enumerate() {
            if lane.ar {
                y[j] = v[j];
            }
            if lane.ac {
                y[LANES + j] = v[j];
            }
            if lane.pout {
                self.write(s + LANE + j as u64, v[j], Fp::ZERO)?;
            }
        }
        if mask.perm {
            self.permute(i, false, y)?;
        }
        if mask.keep {
            self.output(i, &y, PAIRS)?;
        }
        self.entries.io.push(IoEntry {
            base: u32::try_from(addr).unwrap_or(0),
            words,
            carry: IoCarry {
                i: i as u64,
                rpc,
                dp: self.dp as u64,
                op: true,
                x: x.map(Fp::to_u64),
                ports,
            },
        });
        Ok(())
    }

    /// An `RX_ARITH` op (`docs/spec/rx.md` §2.2, §5.3): it reads its three
    /// operands, defines its value and holds its rule.
    fn arith(&mut self, i: u32, rpc: u64, op: &ArithOp) -> Result<(), EmuError> {
        use ArithKind::*;
        let pc = self.pc;
        let refuse = move |detail| EmuError::DelegationFrame { pc, detail };
        let kind = ArithKind::from_mask(op.mask)
            .ok_or_else(|| refuse("rx_run's RX_ARITH op is not one kind"))?;
        // An operand the kind's rule names is an earlier op's value.
        let used = move |r: Operand| match r {
            Operand::Value(v) => Ok(v),
            Operand::Own => Err(refuse(
                "rx_run's RX_ARITH op uses its own value as an operand",
            )),
        };
        let base = move |v: Fp2, detail| match v.c1 == Fp::ZERO {
            true => Ok(v.c0),
            false => Err(refuse(detail)),
        };
        let s = stamp(i);
        let (k0, k1) = (Fp::from_u64(op.k0), Fp::from_u64(op.k1));
        let a = self.operand(i, op.da, 0)?;
        let c = self.operand(i, op.dc, 0)?;
        // `READ`'s `b` is value `idx = a` of the block at `s − db`, `len − 1
        // − idx` and `idx` the bound's halfwords and `k1·idx` its third.
        let b = match kind {
            Read => {
                let idx = base(used(a)?, "rx_run's READ index is not a base value")?;
                if !(half(k0 - Fp::ONE - idx) && half(idx) && half(k1 * idx)) {
                    return Err(refuse("rx_run's READ index is outside its block"));
                }
                self.operand(i, op.db, idx.to_u64())?
            }
            _ => self.operand(i, op.db, 0)?,
        };
        let o = match kind {
            Const => Fp2 { c0: k0, c1: k1 },
            Add => used(a)? + used(b)?,
            Sub => used(a)? - used(b)?,
            Mul => used(a)? * used(b)?,
            MulAdd => used(a)? * used(b)? + used(c)?,
            // `b` is read at offset 0, so it is `o`: `a·o = 1`.
            Inv => {
                if b != Operand::Own {
                    return Err(refuse("rx_run's INV reads b at an offset other than 0"));
                }
                used(a)?.inverse().ok_or(refuse("rx_run inverts 0"))?
            }
            AssertEq => {
                let (a, b) = (used(a)?, used(b)?);
                if a != b {
                    return Err(refuse("rx_run's ASSERT_EQ fails"));
                }
                a
            }
            AssertZero => {
                let a = used(a)?;
                if a != Fp2::ZERO {
                    return Err(refuse("rx_run's ASSERT_ZERO fails"));
                }
                a
            }
            // `ko = k0·o0` with `o = a`: `a0 − k0·a0`, `a0` under the form's
            // `k0 = 0`, below `2^s` by `k1 = 2^(32−s)`.
            Range => {
                let a0 = base(used(a)?, "rx_run's RANGE value is not a base value")?;
                if !bounded(a0 - k0 * a0, k1) {
                    return Err(refuse("rx_run's RANGE value is outside its bound"));
                }
                Fp2::from(a0)
            }
            // The high part `⌊a0/k0⌋`, `⌊a0/2^s⌋` under the form, advised,
            // and the low part `a0 − k0·o0` bounded as `RANGE`'s value is.
            Split => {
                let a0 = base(used(a)?, "rx_run's SPLIT value is not a base value")?;
                let high = Fp::from_u64(a0.to_u64().checked_div(op.k0).unwrap_or(0));
                if !bounded(a0 - k0 * high, k1) {
                    return Err(refuse("rx_run's SPLIT value is outside its bound"));
                }
                Fp2::from(high)
            }
            Read => used(b)?,
            In1 => Fp2::from(self.port(shifted(s, op.k0, 0))?),
            In2 => Fp2 {
                c0: self.port(shifted(s, op.k0, 0))?,
                c1: self.port(shifted(s, op.k0, 1))?,
            },
            Out1 => {
                let a = used(a)?;
                let a0 = base(a, "rx_run's OUT1 value is not a base value")?;
                self.write(shifted(s, op.k0, 0), a0, Fp::ZERO)?;
                a
            }
            Out2 => {
                let a = used(a)?;
                self.write(shifted(s, op.k0, 0), a.c0, Fp::ZERO)?;
                self.write(shifted(s, op.k0, 1), a.c1, Fp::ZERO)?;
                a
            }
        };
        self.stored[i as usize] = Stored::Value(o);
        // An unused operand, read at offset 0, is the op's own value.
        let read = |r: Operand| match r {
            Operand::Own => pair(o),
            Operand::Value(v) => pair(v),
        };
        self.entries.arith.push(ArithCarry {
            i: i as u64,
            rpc,
            dp: self.dp as u64,
            a: read(a),
            b: read(b),
            c: read(c),
            o: pair(o),
        });
        Ok(())
    }

    /// A `TABLE` op (`docs/spec/rx.md` §2.4, §5.4): the entry `v` at its own
    /// key, from the lanes at its ports `s + 8` and `s + 9`, an `OUT2`'s.
    /// Its row reads the store at every slot, at `c_q = 0`: its own entry
    /// under the form's `d = 0`.
    fn table(&mut self, i: u32, rpc: u64, op: &ChalOp) -> Result<(), EmuError> {
        let s = stamp(i);
        let v = Fp2 {
            c0: self.port(s + LANE)?,
            c1: self.port(s + LANE + 1)?,
        };
        self.stored[i as usize] = Stored::Entry(v);
        let read = self.entry(i, op.d, 0)?;
        self.entries.chal.push(ChalCarry {
            i: i as u64,
            rpc,
            dp: self.dp as u64,
            sums: ChalSums::default(),
            reads: [pair(read); SLOTS],
            slots: [ChalSlot::default(); SLOTS],
            lanes: [0; 4],
            k: 0,
            ic: 0,
        });
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// The recorder's arm
// ---------------------------------------------------------------------------

impl Recorder<'_> {
    /// Refuse a call whose entries of `RX_ARITH` or `RX_CHAL` a shard of the
    /// family cannot hold, its rows above the family's height
    /// (`docs/spec/rx.md` §7): [`Recorder::push_rx`] pushes a call's entries
    /// of either whole, so no trace holds this one.
    /// `EmuError::DelegationCallTooLong` names the family, the rows and the
    /// height; [`Machine::rx_run`] asks before the call's cycle is recorded.
    pub(crate) fn rx_whole(&self, pc: u32, entries: &RxEntries) -> Result<(), EmuError> {
        let counts = [
            (family::RX_ARITH, entries.arith.len()),
            (family::RX_CHAL, entries.chal.len()),
        ];
        for (family, n) in counts {
            let height = self
                .traces
                .delegation(family)
                .expect("a declared number declares all its families")
                .height;
            let rows = n as u64 * program::delegation_rows(family) as u64;
            if rows > height as u64 {
                return Err(EmuError::DelegationCallTooLong {
                    pc,
                    family,
                    rows,
                    height,
                });
            }
        }
        Ok(())
    }

    /// How many units `call` pushes onto `family`'s buffer, one of
    /// `RX_RUN`'s four (`docs/spec/rx.md` §7): `RX_IO`'s frame entry and an
    /// entry an IO op; `RX_ROUNDS`' an entry a permutation; and for
    /// `RX_ARITH` or `RX_CHAL`, whose entries go in whole, two — the short
    /// hand-over where they would not fit, then the entries — or none for a
    /// call with no entries of the family.
    pub(crate) fn rx_units(&self, family: FamilyId, call: &Invocation) -> usize {
        let rx = &call.rx;
        match family {
            family::RX_IO => 1 + rx.io.len(),
            family::RX_ARITH => 2 * usize::from(!rx.arith.is_empty()),
            family::RX_CHAL => 2 * usize::from(!rx.chal.is_empty()),
            family::RX_ROUNDS => rx.rounds.len(),
            other => unreachable!("family {other} records no RX_RUN entry"),
        }
    }

    /// Push unit `unit` of `call`'s entries of delegation buffer `at`'s
    /// family, one of `RX_RUN`'s four, at `cycle` (`docs/spec/rx.md` §7): for
    /// `RX_IO` the frame's, its words `frame` and the rest absent, then each
    /// IO op's, its words `io`; for the others their carries alone, base 0.
    /// Returns the flush it leaves suspended, if any
    /// (`docs/spec/streaming.md` §4).
    ///
    /// An `RX_IO` or `RX_ROUNDS` entry is pushed as any delegation's, so a
    /// streaming run may cut a shard of either inside a call. A call's
    /// `RX_ARITH` or `RX_CHAL` entries go in whole ([`Recorder::push_call`]).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_rx_unit(
        &mut self,
        at: usize,
        family: FamilyId,
        cycle: u64,
        call: &Invocation,
        frame: &[Query],
        io: &[Vec<Query>],
        unit: usize,
    ) -> Option<Flush> {
        let rx = &call.rx;
        match family {
            family::RX_IO => match unit {
                0 => {
                    let mut words = frame.to_vec();
                    words.resize(IO_WORDS, Query::ABSENT);
                    self.push_entry(at, cycle, call.base, &words, &IoCarry::FRAME.to_carry())
                }
                i => {
                    let op = &rx.io[i - 1];
                    self.push_entry(at, cycle, op.base, &io[i - 1], &op.carry.to_carry())
                }
            },
            family::RX_ARITH => {
                let carries: Vec<[u64; ArithCarry::LEN]> =
                    rx.arith.iter().map(ArithCarry::to_carry).collect();
                self.push_call(at, cycle, &carries, unit)
            }
            family::RX_CHAL => {
                let carries: Vec<[u64; ChalCarry::LEN]> =
                    rx.chal.iter().map(ChalCarry::to_carry).collect();
                self.push_call(at, cycle, &carries, unit)
            }
            family::RX_ROUNDS => self.push_entry(at, cycle, 0, &[], &rx.rounds[unit].to_carry()),
            other => unreachable!("family {other} records no RX_RUN entry"),
        }
    }

    /// Unit `unit` of one call's entries onto whole-call buffer `at`,
    /// `RX_ARITH`'s or `RX_CHAL`'s, each its carry alone, base 0
    /// (`docs/spec/rx.md` §7): unit 0 hands the buffer over short where they
    /// would not fit in what is left of its shard, unit 1 puts them in
    /// together, so no shard cuts the call, and hands a full buffer over
    /// after. The call is kept for the profile, whose plan replays these
    /// flushes. Either flush, onto a family with a shard waiting, is the one
    /// it leaves suspended (`docs/spec/streaming.md` §4).
    ///
    /// [`Recorder::rx_whole`] refused a call above a shard before its cycle.
    fn push_call<const N: usize>(
        &mut self,
        at: usize,
        cycle: u64,
        carries: &[[u64; N]],
        unit: usize,
    ) -> Option<Flush> {
        let buffer = &self.traces.delegations[at];
        let per = (buffer.height / program::delegation_rows(buffer.family)) as usize;
        assert!(
            carries.len() <= per,
            "push_rx: a call of {} entries, above the {per} a shard holds, which rx_run refuses",
            carries.len()
        );
        if unit == 0 {
            if self.streaming() && buffer.len() + carries.len() > per {
                if self.waits(buffer.family) {
                    return Some(Flush::Short(at));
                }
                self.hand_over(at);
            }
            return None;
        }
        for carry in carries {
            self.traces.delegations[at].push(cycle, 0, &[], carry);
        }
        self.calls[at] += carries.len() as u64;
        self.whole[at].push(carries.len() as u64);
        self.flush_calls(at)
    }
}
