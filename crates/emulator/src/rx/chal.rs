//! A challenge's ops, `PICK` and `CHECK` (`docs/spec/rx.md` §2.4, §4.1,
//! §5.4, §6.5): a folding challenge's positions, signs and twos, the member
//! `pcs_verify::sample::Shell` draws from its coordinate's stream, and `c(α)`
//! summed over them.
//!
//! # A challenge, in one paragraph
//!
//! A challenge is consecutive ops, its `PICK`s and then its `CHECK`. The
//! `CHECK` reads its fold's root and nonce, two `TABLE` entries, and permutes
//! `[root.c0, root.c1, nonce, i, 0, 2, 0, …]`, the state block 0 of
//! coordinate `i`'s stream permutes (`docs/spec/pcs.md` §2), whose output's
//! lanes 0–2 are the index the member is unranked from. Its coordinate is
//! `i + ic`: its `i` in the constant mode, and in the data mode (`dyn`, its
//! `i` 0) the lane `ic` at its lane slot 2, which an `OUT1` wrote before the
//! challenge's first `PICK`. The `PICK`s run
//! first, so the first one finds the `CHECK` ending its challenge among the
//! call's ops, reads that `CHECK`'s root and nonce, which earlier `TABLE` ops
//! defined, and its coordinate, a data `CHECK`'s lane still pending at its
//! port, and draws the member, refusing the call where the coordinate
//! refuses its nonce, as a native verifier refuses the nonce. Each `PICK`
//! takes its used slots' positions from the member, slot `q` position
//! `kb + q + 1`, reads `α^c` for every slot from its power block, and passes
//! its sums to the next op at `K·(i + 1) + 1 … 4`. The `CHECK` permutes for
//! itself, through `RX_ROUNDS`, reads lanes 0–3 back, draws the member again
//! from them, holds the sums it reads to that member's, and sends `c(α)`, its
//! `acc`, to its ports.
//!
//! What a challenge's rows hold is checked here, the rest of its form (§3.3,
//! rule 3) being derivation's: a `PICK`'s positions the member's and
//! increasing, its family the challenge's, its keys the binomial table's,
//! and a `CHECK`'s sums its member's.

use std::sync::OnceLock;

use constants::delegation::rx::chal::{COORDINATE, SLOTS};
use constants::delegation::rx::{binomial as bn, K, LANE, OUTPUT, SUMS};
use field::{Fp, Fp2};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::sample::{Member, Shell, CHALLENGE_DOMAIN, U192};
use program::rx::{
    binomial_entry, binomial_pieces, ChalCarry, ChalKind, ChalMask, ChalOp, ChalSlot, ChalSums,
    RxOp,
};
use transcript::WIDTH;

use super::{half, pair, stamp, Call};
use crate::EmuError;

/// Why a call is refused whose challenge's coordinate refuses its nonce
/// (`docs/spec/rx.md` §2.4, §4.1).
pub(super) const NONCE: &str = "rx_run's challenge coordinate refuses its nonce";

/// Why a call is refused whose data `CHECK`'s port holds no lane when its
/// challenge's first `PICK` draws: no earlier op wrote it.
pub(super) const UNWRITTEN: &str =
    "rx_run's data CHECK's coordinate is not written before its challenge's first PICK";

/// The coordinate a `CHECK` draws at: `i + ic` in `Fp`, its `i` in the
/// constant mode, `ic` 0, and in the data mode its port's lane `ic`, its `i`
/// 0 by its form (`docs/spec/rx.md` §5.4).
fn coordinate(op: &ChalOp, ic: Fp) -> u64 {
    (Fp::from_u64(op.i) + ic).to_u64()
}

/// A challenge in progress: drawn at its first `PICK`, dropped at its
/// `CHECK`.
#[derive(Clone, Debug)]
pub(super) struct Challenge {
    /// The `CHECK`'s op.
    check: u32,
    /// `FAMILY_64`'s, or `FAMILY_128`'s.
    fam64: bool,
    member: Member,
}

/// `FAMILY_64`'s shell, or `FAMILY_128`'s, built once.
pub(super) fn shell(fam64: bool) -> &'static Shell {
    static SHELLS: [OnceLock<Shell>; 2] = [OnceLock::new(), OnceLock::new()];
    let family = if fam64 { FAMILY_64 } else { FAMILY_128 };
    SHELLS[usize::from(fam64)].get_or_init(|| Shell::new(family))
}

/// A challenge's running sums as its rows hold them (`docs/spec/rx.md`
/// §5.4), `ai` into a `PICK` or a `CHECK` and `ao` out of a `PICK`: `acc` the
/// sum `Σ ±m_k·α^{c_k}` so far, `s` the binomial pieces' sums, `sb` the signs
/// at their weights, `last` the last position, `j` the twos.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Sums {
    pub(super) acc: Fp2,
    pub(super) s: [Fp; 3],
    pub(super) sb: Fp,
    pub(super) last: Fp,
    pub(super) j: Fp,
}

impl Sums {
    /// A first `PICK`'s sums in, as its `first` gates hold them: zero, but
    /// `last`, −1, the position before position 0.
    pub(super) const START: Sums = Sums {
        acc: Fp2::ZERO,
        s: [Fp::ZERO; 3],
        sb: Fp::ZERO,
        last: Fp::MINUS_ONE,
        j: Fp::ZERO,
    };

    /// The tuples at `+1 … +4`: `(acc0, acc1)`, `(s0, s1)`, `(s2, sb)` and
    /// `(last, j)`.
    fn tuples(&self) -> [[Fp; 2]; 4] {
        [
            [self.acc.c0, self.acc.c1],
            [self.s[0], self.s[1]],
            [self.s[2], self.sb],
            [self.last, self.j],
        ]
    }

    fn from_tuples([a, s, t, l]: [[Fp; 2]; 4]) -> Sums {
        Sums {
            acc: Fp2 { c0: a[0], c1: a[1] },
            s: [s[0], s[1], t[0]],
            sb: t[1],
            last: l[0],
            j: l[1],
        }
    }

    /// The sums as an entry carries them.
    pub(super) fn carry(&self) -> ChalSums {
        ChalSums {
            acc: pair(self.acc),
            s: self.s.map(Fp::to_u64),
            sb: self.sb.to_u64(),
            last: self.last.to_u64(),
            j: self.j.to_u64(),
        }
    }
}

/// A `CHECK`'s permutation input, `[root.c0, root.c1, nonce.c0, i, 0, 2, 0,
/// …]`: the state block 0 of coordinate `i`'s challenge stream permutes,
/// keyed by its fold's root and nonce (`docs/spec/pcs.md` §2,
/// `pcs_verify::sample::Stream::block`), to which its seed gates hold `u`.
pub(super) fn seed(root: Fp2, nonce: Fp2, coordinate: u64) -> [Fp; WIDTH] {
    let mut y = [Fp::ZERO; WIDTH];
    [y[0], y[1], y[2], y[3]] = [root.c0, root.c1, nonce.c0, Fp::from_u64(coordinate)];
    y[5] = Fp::from_u64(CHALLENGE_DOMAIN);
    y
}

/// What lanes 0–2 of a coordinate's stream draw from `fam64`'s shell
/// (`docs/spec/rx.md` §2.4): the quotient `k = ⌊N/|C_0|⌋` a `CHECK` holds and
/// the member `N mod |C_0|` names; `None` where `N ≥ K·|C_0|`, the coordinate
/// refusing its nonce.
pub(super) fn draw(fam64: bool, lanes: [Fp; 3]) -> Option<(u64, Member)> {
    let shell = shell(fam64);
    let (k, index) = shell.split(U192::from_lanes(lanes))?;
    let k = k.to_u64().expect("k is below K, below 2^64");
    Some((k, shell.unrank(index)))
}

/// Position `k`, from 1, of `member`: its `c_k`, its sign and whether it is a
/// two.
fn position(member: &Member, k: usize) -> ChalSlot {
    let at = k - 1;
    ChalSlot {
        c: member.support[at] as u64,
        sg: (member.signs >> at) & 1 == 1,
        t: member.twos.binary_search(&(at as u32)).is_ok(),
    }
}

/// The pieces `b0 b1 b2` of the binomial table's entry for `slot` at position
/// `k`, from 1, `j` the twos through it where it is one (`docs/spec/rx.md`
/// §4.3).
fn pieces(fam64: bool, k: u64, slot: &ChalSlot, j: u64) -> [u64; 3] {
    binomial_pieces(binomial_entry(fam64, k as u32, slot.c as u32, j as u32))
}

/// What a `PICK` takes from its challenge's `member`, its store reads aside
/// (`docs/spec/rx.md` §5.4): each used slot `q`'s position `kb + q + 1`, its
/// sign and its two, and from its sums in `ai` its sums out but `acc`, which
/// its reads add to. An unused slot holds position 0 and no sign or two, and
/// `ao.last` is slot 6's position. Refuses, naming it, what no row of the op
/// could hold: a position past the member's, positions not increasing, a two
/// the binomial table has no entry for.
pub(super) fn take(
    member: &Member,
    fam64: bool,
    op: &ChalOp,
    mask: &ChalMask,
    ai: &Sums,
) -> Result<([ChalSlot; SLOTS], Sums), &'static str> {
    let positions = member.support.len() as u64;
    let mut slots = [ChalSlot::default(); SLOTS];
    let mut ao = *ai;
    // `c_{q−1}`, the order gate's, `ai.last` before slot 0.
    let mut before = ai.last;
    for (q, slot) in slots.iter_mut().enumerate() {
        if mask.bin[q] {
            let k = op
                .kb
                .checked_add(q as u64 + 1)
                .filter(|&k| k <= positions)
                .ok_or("rx_run's PICK names a position past its challenge's")?;
            *slot = position(member, k as usize);
            // `x_q = c_q − c_{q−1} − 1`, a halfword.
            if !half(Fp::from_u64(slot.c) - before - Fp::ONE) {
                return Err("rx_run's PICK's positions do not increase");
            }
            // `tj_q = t_q·(ai.j + Σ_{r≤q} t_r)`: the twos through position `k`
            // where it is one, so its key's `j`.
            ao.j += Fp::from_u64(u64::from(slot.t));
            let tj = if slot.t { ao.j.to_u64() } else { 0 };
            if tj > u64::from(bn::TWOS_64) {
                return Err("rx_run's PICK counts a two the binomial table has no entry for");
            }
            for (s, b) in ao.s.iter_mut().zip(pieces(fam64, k, slot, tj)) {
                *s += Fp::from_u64(b);
            }
            if slot.sg {
                ao.sb += Fp::from_u64(op.w) * Fp::from_u64(1 << q);
            }
        }
        before = Fp::from_u64(slot.c);
    }
    ao.last = Fp::from_u64(slots[SLOTS - 1].c);
    Ok((slots, ao))
}

/// The sums a challenge's `PICK`s leave its `CHECK` for `member`: the
/// binomial pieces' sums over its positions, its signs at their weights and
/// its twos (`docs/spec/rx.md` §5.4, §6.5).
fn member_sums(member: &Member, fam64: bool) -> ([u64; 3], u64, u64) {
    let (mut s, mut j) = ([0u64; 3], 0u64);
    for k in 1..=member.support.len() {
        let slot = position(member, k);
        j += u64::from(slot.t);
        let b = pieces(fam64, k as u64, &slot, if slot.t { j } else { 0 });
        for (s, b) in s.iter_mut().zip(b) {
            *s += b;
        }
    }
    (s, member.signs, j)
}

/// Whether `ai`, a `CHECK`'s sums in, are those `member`'s `PICK`s leave,
/// which hold its identity `N = k·|C_0| + 2^s·rank + sb` and its twos; `acc`
/// and `last` its rows do not hold.
pub(super) fn holds(member: &Member, fam64: bool, ai: &Sums) -> bool {
    let (s, sb, j) = member_sums(member, fam64);
    ai.s == s.map(Fp::from_u64) && ai.sb == Fp::from_u64(sb) && ai.j == Fp::from_u64(j)
}

impl Call<'_, '_> {
    /// Op `i`, rpc `rpc`, an `RX_CHAL` op of `kind`, its mask's bits `mask`:
    /// a `PICK` or a `CHECK` of either family, run here, or a `TABLE`,
    /// `Call::table`'s.
    pub(super) fn challenge(
        &mut self,
        i: u32,
        rpc: u64,
        op: &ChalOp,
        mask: &ChalMask,
        kind: ChalKind,
    ) -> Result<(), EmuError> {
        match kind {
            ChalKind::Table => self.table(i, rpc, op),
            ChalKind::Pick => self.pick(i, rpc, op, mask),
            ChalKind::Check128 => self.check(i, rpc, op, false, mask.data),
            ChalKind::Check64 => self.check(i, rpc, op, true, mask.data),
        }
    }

    /// A `PICK` (`docs/spec/rx.md` §2.4, §5.4): a first one draws its
    /// challenge; each takes its used slots' positions from the member, reads
    /// the store at every slot's, and passes its sums to op `i + 1`.
    fn pick(&mut self, i: u32, rpc: u64, op: &ChalOp, mask: &ChalMask) -> Result<(), EmuError> {
        if mask.first {
            self.start(i)?;
        }
        let fam64 = match &self.current {
            Some(c) if i < c.check => c.fam64,
            _ => return Err(self.refuse("rx_run's PICK continues no challenge")),
        };
        if mask.fam64 != fam64 {
            return Err(self.refuse("rx_run's PICK is not of its challenge's family"));
        }
        let ai = match mask.first {
            true => Sums::START,
            false => self.sums_in(i)?,
        };
        let member = &self.current.as_ref().expect("a challenge, as above").member;
        let (slots, mut ao) =
            take(member, fam64, op, mask, &ai).map_err(|detail| self.refuse(detail))?;
        // Every slot reads `α^{c_q}`, an unused one `α^0`; a used one adds
        // `m_q·α^{c_q}`, `m_q = (1 − 2·sg_q)(1 + t_q)`.
        let mut reads = [[0; 2]; SLOTS];
        for (q, slot) in slots.iter().enumerate() {
            let p = self.entry(i, op.d, slot.c)?;
            reads[q] = pair(p);
            if mask.bin[q] {
                let m = Fp::from_u64(1 + u64::from(slot.t));
                ao.acc += p * if slot.sg { -m } else { m };
            }
        }
        for (r, [x, y]) in (0..).zip(ao.tuples()) {
            self.write(stamp(i) + K as u64 + SUMS + r, x, y)?;
        }
        self.entries.chal.push(ChalCarry {
            i: i as u64,
            rpc,
            dp: self.dp as u64,
            sums: ai.carry(),
            reads,
            slots,
            lanes: [0; 4],
            k: 0,
            ic: 0,
        });
        Ok(())
    }

    /// Draw the challenge whose first `PICK` is op `i`, from the root, nonce
    /// and coordinate of the `CHECK` ending it: a data `CHECK`'s the lane its
    /// port holds, pending until the `CHECK` takes it.
    fn start(&mut self, i: u32) -> Result<(), EmuError> {
        let (check, op, fam64) = self.ending(i)?;
        let (root, nonce) = self.fold(check, &op)?;
        let ic = match ChalMask::unpack(op.mask).is_some_and(|m| m.data) {
            true => match self.pending.get(&(stamp(check) + LANE + COORDINATE)) {
                Some(&[lane, y]) if y == Fp::ZERO => lane,
                _ => return Err(self.refuse(UNWRITTEN)),
            },
            false => Fp::ZERO,
        };
        let mut out = seed(root, nonce, coordinate(&op, ic));
        transcript::poseidon2_permute(&mut out);
        let (_, member) = self.drawn(fam64, [out[0], out[1], out[2]])?;
        self.current = Some(Challenge {
            check,
            fam64,
            member,
        });
        Ok(())
    }

    /// The `CHECK` ending the challenge whose first `PICK` is op `i`, the
    /// first op after it that is not one of the challenge's later `PICK`s:
    /// its index, its fields and whether it is `FAMILY_64`'s.
    fn ending(&self, i: u32) -> Result<(u32, ChalOp, bool), EmuError> {
        for (at, record) in (0u32..).zip(self.ops).skip(i as usize + 1) {
            if !loader::is_rx_record(record) {
                break;
            }
            let RxOp::Chal(op) = RxOp::decode(record) else {
                break;
            };
            match ChalMask::unpack(op.mask).map(|m| (m.kind(), m.first)) {
                Some((Some(ChalKind::Pick), false)) => {}
                Some((Some(ChalKind::Check128), _)) => return Ok((at, op, false)),
                Some((Some(ChalKind::Check64), _)) => return Ok((at, op, true)),
                _ => break,
            }
        }
        Err(self.refuse("rx_run's challenge ends in no CHECK"))
    }

    /// The root and nonce the `CHECK` `op`, op `at`, reads: entries 0 and 1
    /// of the block its `d` names.
    fn fold(&self, at: u32, op: &ChalOp) -> Result<(Fp2, Fp2), EmuError> {
        Ok((self.entry(at, op.d, 0)?, self.entry(at, op.d, 1)?))
    }

    /// [`draw`]'s quotient and member, or the call refused where the
    /// coordinate refuses its nonce.
    pub(super) fn drawn(&self, fam64: bool, lanes: [Fp; 3]) -> Result<(u64, Member), EmuError> {
        draw(fam64, lanes).ok_or_else(|| self.refuse(NONCE))
    }

    /// A `CHECK` (`docs/spec/rx.md` §2.4, §5.4): in the data mode, `data`,
    /// it takes its coordinate's lane `ic` from its port `s + 10`; it permutes
    /// its stream's input at coordinate `i + ic` through `RX_ROUNDS` under
    /// `narrow`, reads lanes 0–3 of the output back, draws its member from
    /// lanes 0–2, holds its sums in to that member's, and sends `c(α)`, its
    /// `acc`, to its ports `s + 8` and `s + 9`.
    fn check(
        &mut self,
        i: u32,
        rpc: u64,
        op: &ChalOp,
        fam64: bool,
        data: bool,
    ) -> Result<(), EmuError> {
        let s = stamp(i);
        self.current = None;
        let ai = self.sums_in(i)?;
        let ic = match data {
            true => self.port(s + LANE + COORDINATE)?,
            false => Fp::ZERO,
        };
        let (root, nonce) = self.fold(i, op)?;
        self.permute(i, true, seed(root, nonce, coordinate(op, ic)))?;
        let [l0, l1] = self.read(s + OUTPUT)?;
        let [l2, l3] = self.read(s + OUTPUT + 1)?;
        let (k, member) = self.drawn(fam64, [l0, l1, l2])?;
        if !holds(&member, fam64, &ai) {
            return Err(self.refuse("rx_run's CHECK's sums are not its member's"));
        }
        self.write(s + LANE, ai.acc.c0, Fp::ZERO)?;
        self.write(s + LANE + 1, ai.acc.c1, Fp::ZERO)?;
        // Slot 0 reads the root at position 0, slot 1 the nonce at 1, and the
        // rest the root again.
        let mut reads = [pair(root); SLOTS];
        reads[1] = pair(nonce);
        let mut slots = [ChalSlot::default(); SLOTS];
        slots[1].c = 1;
        self.entries.chal.push(ChalCarry {
            i: i as u64,
            rpc,
            dp: self.dp as u64,
            sums: ai.carry(),
            reads,
            slots,
            lanes: [l0, l1, l2, l3].map(Fp::to_u64),
            k,
            ic: ic.to_u64(),
        });
        Ok(())
    }

    /// Op `i`'s sums in, `ai`: the four tuples at `K·i + 1 … 4` the op before
    /// it wrote.
    fn sums_in(&mut self, i: u32) -> Result<Sums, EmuError> {
        let mut tuples = [[Fp::ZERO; 2]; 4];
        for (r, tuple) in (0..).zip(tuples.iter_mut()) {
            *tuple = self.read(stamp(i) + SUMS + r)?;
        }
        Ok(Sums::from_tuples(tuples))
    }
}
