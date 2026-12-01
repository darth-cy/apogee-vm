//! RX's fills (`docs/spec/rx.md` §5.3, §5.5, §7): `RX_ARITH`'s op rows and
//! `RX_ROUNDS`' permutations, each from its entries' carries in
//! `program::rx`'s layouts, [`ArithCarry`] and [`RoundsCarry`]; `RX_IO`'s
//! in `io`, `RX_CHAL`'s in `chal`.
//!
//! **The seam.** A fill reads its shard's entries through [`RxEntries`]
//! alone, each entry's requesting cycle and carried values, and takes them
//! from its source in [`entries`] alone. `RX_RUN`'s buffer is
//! `trace::DelegationTrace`, cut to a shard as a [`FrameSlice`]; a buffer of
//! another shape plugs in by implementing the trait and changing that one
//! function.
//!
//! A fill checks each op's rule over its carried values before it writes the
//! row, so an entry the executor got wrong is refused here, naming its cycle
//! and op, rather than as a proof that does not verify.

use constants::delegation::rx::MAX_OPS;
use constants::family;
use constraints::rx::{K, STRIDE};
use constraints::PolyAddress;
use field::{Fp, Fp2};
use poly::MultilinearPoly;
use program::rx::{ArithCarry, ArithKind, ArithOp, RoundsCarry, RxOp};
use program::FamilyId;
use trace::FrameSlice;

use super::{ShardSource, Witness};
use crate::Program;

mod chal;
mod io;

pub(super) use chal::chal;
pub(super) use io::io;

/// One shard's entries of one RX family, as a fill reads them: each entry's
/// requesting cycle, the call's, and its carried values in its family's
/// layout (`program::rx::carry_len`).
pub(crate) trait RxEntries {
    /// How many entries the shard holds.
    fn len(&self) -> usize;
    /// Entry `e`'s requesting cycle.
    fn cycle(&self, e: usize) -> u64;
    /// Entry `e`'s carried value `k`.
    fn carried(&self, e: usize, k: usize) -> u64;
}

impl RxEntries for FrameSlice<'_> {
    fn len(&self) -> usize {
        FrameSlice::len(self)
    }
    fn cycle(&self, e: usize) -> u64 {
        self.cycles()[e]
    }
    fn carried(&self, e: usize, k: usize) -> u64 {
        self.carry(k)[e]
    }
}

/// The shard's entries of `family`: where the seam takes them from its
/// source.
fn entries<'a>(src: &ShardSource<'a>, family: FamilyId) -> Result<FrameSlice<'a>, String> {
    src.invocations(family).copied()
}

/// Entry `e`'s carry, its first `len` values.
fn carry(entries: &impl RxEntries, e: usize, len: usize) -> Vec<u64> {
    (0..len).map(|k| entries.carried(e, k)).collect()
}

/// Op `i`'s stamp `K·i`, refusing an index no call reaches.
fn stamp(i: u64) -> Result<u64, String> {
    match i < MAX_OPS as u64 {
        true => Ok(K * i),
        false => Err(format!("op {i} is past a call's {MAX_OPS} ops")),
    }
}

fn fp2(v: [u64; 2]) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(v[0]),
        c1: Fp::from_u64(v[1]),
    }
}

// ---------------------------------------------------------------------------
// RX_ARITH
// ---------------------------------------------------------------------------

/// What an `RX_ARITH` row computes beside its carry and its table row
/// (`constraints::rx_arith`): `p = a·b`, the port's timestamp, `ko = k0·o0`,
/// the bound's halfwords `rl`, `rh` and `rt = k1·rh`, and `idx`.
struct Derived {
    p: Fp2,
    port_at: Fp,
    ko: Fp,
    rl: u64,
    rh: u64,
    rt: Fp,
    idx: u64,
}

/// The row of an op of `kind` over its carry `x` and its fields `op`, or the
/// rule its values break (`docs/spec/rx.md` §2.2, §5.3): what the executor
/// owes, so that every gate and bound of the row holds.
fn derive(x: &ArithCarry, op: &ArithOp, kind: ArithKind, at: u64) -> Result<Derived, String> {
    use ArithKind::*;
    let (a, b, c, o) = (fp2(x.a), fp2(x.b), fp2(x.c), fp2(x.o));
    let p = a * b;
    let (k0, k1) = (op.k0, op.k1);
    let base = |v: Fp2, what: &str| match v.c1 == Fp::ZERO {
        true => Ok(v.c0.to_u64()),
        false => Err(format!("its {what} is not a base value")),
    };
    let rule = |holds: bool, what: &str| match holds {
        true => Ok(()),
        false => Err(format!("its value breaks {what}")),
    };
    // The bound's halfwords: `rl + 2^16·rh` below `2^32`, and `rt = k1·rh`
    // below `2^16`, which is `RANGE`'s and `SPLIT`'s `2^s`.
    let halves = |low: u64| -> Result<(u64, u64), String> {
        let (rl, rh) = (low & 0xffff, low >> 16);
        match low >> 32 == 0 && (rh as u128) * (k1 as u128) < 1 << 16 {
            true => Ok((rl, rh)),
            false => Err(format!("{low:#x} is not below its bound, k1 = {k1:#x}")),
        }
    };
    let (mut rl, mut rh, mut idx) = (0, 0, 0);
    match kind {
        Const => rule(o == fp2([k0, k1]), "CONST")?,
        Add => rule(o == a + b, "ADD")?,
        Sub => rule(o == a - b, "SUB")?,
        Mul => rule(o == p, "MUL")?,
        MulAdd => rule(o == p + c, "MULADD")?,
        Inv => rule(p == Fp2::ONE && b == o, "INV: a·o = 1 with b read as o")?,
        AssertEq => rule(a == b && o == a, "ASSERT_EQ")?,
        AssertZero => rule(a == Fp2::ZERO && o == a, "ASSERT_ZERO")?,
        Range => {
            rule(o == a, "RANGE")?;
            (rl, rh) = halves(base(a, "operand")?)?;
        }
        Split => {
            let (a0, o0) = (base(a, "operand")?, base(o, "value")?);
            let high = (k0 as u128) * (o0 as u128);
            let low = (a0 as u128)
                .checked_sub(high)
                .ok_or("its high part is too large")?;
            (rl, rh) = halves(u64::try_from(low).map_err(|_| "its low part is too large")?)?;
        }
        Read => {
            rule(o == b, "READ")?;
            let i = base(a, "index")?;
            if !(i < k0 && k0 <= 1 << 16 && k1 == 0) {
                return Err(format!("its index {i} is not below its length {k0}"));
            }
            (rl, rh, idx) = (k0 - 1 - i, i, i);
        }
        In1 => rule(o.c1 == Fp::ZERO, "IN1: a lane is a base value")?,
        In2 => {}
        Out1 => rule(o == a && a.c1 == Fp::ZERO, "OUT1")?,
        Out2 => rule(o == a, "OUT2")?,
    }
    Ok(Derived {
        p,
        port_at: Fp::from_u64(at) - Fp::from_u64(k0),
        ko: Fp::from_u64(k0) * o.c0,
        rl,
        rh,
        rt: Fp::from_u64(k1) * Fp::from_u64(rh),
        idx,
    })
}

/// `RX_ARITH`, `constraints::rx_arith`: one row an op, from its entry's
/// carry (its control, operands and value) and its program table's row, by
/// its rpc; and the program table, the family's setup columns
/// (`program::rx::program_table`). Refuses an rpc that is not an `RX_ARITH`
/// op's and a value its op's rule does not give.
pub(super) fn arith(src: &ShardSource) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    arith_columns(src.program, &entries(src, family::RX_ARITH)?, src.height)
}

fn arith_columns(
    program: &Program,
    entries: &impl RxEntries,
    height: usize,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    let fam = family::RX_ARITH;
    let ops = program::rx::ops(&program.image);
    let mut w = Witness::new(fam, entries.len());
    let [live, call, stamp_col, rpc, dp] = ["live", "call", "stamp", "rpc", "dp"].map(|c| w.col(c));
    let [o0, o1, a0, a1] = ["o0", "o1", "a0", "a1"].map(|c| w.col(c));
    let [pin, pout, in2, out2] = ["pin", "pout", "in2", "out2"].map(|c| w.col(c));
    let fields = ["mask", "da", "db", "dc", "k0", "k1"].map(|c| w.col(c));
    // The kind bits that are `W` columns: every kind's but `IN2`'s and
    // `OUT2`'s, the leaf masks above.
    let kinds: Vec<(ArithKind, usize)> = ArithKind::ALL
        .into_iter()
        .filter(|k| !matches!(k, ArithKind::In2 | ArithKind::Out2))
        .map(|k| (k, w.col(k.name())))
        .collect();
    let [b0, b1, c0, c1, rl, rh, idx] =
        ["b0", "b1", "c0", "c1", "rl", "rh", "idx"].map(|c| w.col(c));
    let [port_at, p0, p1, ko, rt] = ["port_at", "p0", "p1", "ko", "rt"].map(|c| w.fcol(c));
    for e in 0..entries.len() {
        let cycle = entries.cycle(e);
        let x = ArithCarry::from_carry(&carry(entries, e, ArithCarry::LEN));
        let at =
            |why: String| format!("cycle {cycle}: RX_ARITH op {} at rpc {}: {why}", x.i, x.rpc);
        let op = match ops.get(x.rpc as usize) {
            Some(RxOp::Arith(op)) => *op,
            _ => return Err(at("no RX_ARITH op has the rpc".into())),
        };
        let kind = ArithKind::from_mask(op.mask)
            .ok_or_else(|| at(format!("its mask {:#x} is no kind's", op.mask)))?;
        let s = stamp(x.i).map_err(at)?;
        let d = derive(&x, &op, kind, s).map_err(at)?;
        let (pins, pouts) = (
            matches!(kind, ArithKind::In1 | ArithKind::In2),
            matches!(kind, ArithKind::Out1 | ArithKind::Out2),
        );
        w.row(
            e,
            &[
                (live, 1),
                (call, cycle),
                (stamp_col, s),
                (rpc, x.rpc),
                (dp, x.dp),
                (o0, x.o[0]),
                (o1, x.o[1]),
                (a0, x.a[0]),
                (a1, x.a[1]),
                (pin, pins as u64),
                (pout, pouts as u64),
                (b0, x.b[0]),
                (b1, x.b[1]),
                (c0, x.c[0]),
                (c1, x.c[1]),
                (rl, d.rl),
                (rh, d.rh),
                (idx, d.idx),
            ],
        );
        let values = [op.mask, op.da, op.db, op.dc, op.k0, op.k1];
        for (c, v) in fields.iter().zip(values) {
            w.put(*c, e, v);
        }
        for (k, c) in &kinds {
            w.put(*c, e, (*k == kind) as u64);
        }
        w.put(in2, e, (kind == ArithKind::In2) as u64);
        w.put(out2, e, (kind == ArithKind::Out2) as u64);
        for (c, v) in [
            (port_at, d.port_at),
            (p0, d.p.c0),
            (p1, d.p.c1),
            (ko, d.ko),
            (rt, d.rt),
        ] {
            w.put_fp(c, e, v);
        }
    }
    let mut columns = w.finish(height);
    let table = program::rx::program_table(&program.image, fam, height as u32);
    for (j, column) in table.into_iter().enumerate() {
        columns.push((PolyAddress::Setup(j as u32), column));
    }
    Ok(columns)
}

// ---------------------------------------------------------------------------
// RX_ROUNDS
// ---------------------------------------------------------------------------

/// `RX_ROUNDS`, `constraints::rx`: a permutation an entry, sixteen rows from
/// its carried input `u = M_E·Y`, boundary 1 of its op `i`, row `k` at `K·i +
/// 16(k + 1)` taking boundary `k + 1` to `k + 2`, row 15 idle. A `CHECK`'s
/// permutation (`narrow`) leaves `keep` 0 on row 14, whose pairs 2–7 no one
/// reads. The rows are `fill::rounds`' over the state after `M_E`.
pub(super) fn rounds(src: &ShardSource) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    rounds_columns(&entries(src, family::RX_ROUNDS)?, src.height)
}

fn rounds_columns(
    entries: &impl RxEntries,
    height: usize,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    use constraints::poseidon2::{internal, round_constant, PARTIAL, ROWS};
    use transcript::WIDTH;
    let fam = family::RX_ROUNDS;
    let mut w = Witness::new(fam, ROWS * entries.len());
    let [live, cycle, stamp_col, ext, int, keep, narrow, op_c0] = [
        "live", "cycle", "stamp", "ext", "int", "keep", "narrow", "op_c0",
    ]
    .map(|c| w.col(c));
    let kinds: Vec<usize> = (0..ROWS - 1).map(|k| w.col(&format!("row{k}"))).collect();
    let lanes = |prefix: &str, w: &mut Witness| -> Vec<usize> {
        (0..WIDTH)
            .map(|i| w.fcol(&format!("{prefix}{i}")))
            .collect()
    };
    let (s, o) = (lanes("s", &mut w), lanes("o", &mut w));
    let y: Vec<[usize; 3]> = (0..WIDTH)
        .map(|j| ["", "_sq", "_cube"].map(|t| w.fcol(&format!("y{j}{t}"))))
        .collect();
    for e in 0..entries.len() {
        let call = entries.cycle(e);
        let x = RoundsCarry::from_carry(&carry(entries, e, RoundsCarry::LEN));
        let first = stamp(x.i).map_err(|why| format!("cycle {call}: RX_ROUNDS: {why}"))?;
        let mut state: [Fp; WIDTH] = x.u.map(Fp::from_u64);
        for (k, kind_col) in kinds.iter().enumerate() {
            let r = ROWS * e + k;
            let kind = internal(k) as u64;
            let narrows = (x.narrow && k == ROWS - 2) as u64;
            w.row(
                r,
                &[
                    (live, 1),
                    (cycle, call),
                    (stamp_col, first + STRIDE * (k as u64 + 1)),
                    (*kind_col, 1),
                    (ext, 1 - kind),
                    (int, kind),
                    (keep, 1 - narrows),
                    (narrow, narrows),
                    (op_c0, x.i >> 16),
                ],
            );
            for (i, col) in s.iter().enumerate() {
                w.put_fp(*col, r, state[i]);
            }
            let sbox = |j: usize, v: Fp, w: &mut Witness| {
                let [a, b, z] = y[j];
                w.put_fp(a, r, v);
                w.put_fp(b, r, v * v);
                w.put_fp(z, r, v * v * v);
                v * v * v
            };
            if internal(k) {
                for m in 0..PARTIAL {
                    state[0] = sbox(m, state[0] + round_constant(k, m), &mut w);
                    transcript::internal(&mut state);
                }
            } else {
                for (j, v) in state.iter_mut().enumerate() {
                    *v = sbox(j, *v + round_constant(k, j), &mut w);
                }
                transcript::external(&mut state);
            }
            for (i, col) in o.iter().enumerate() {
                w.put_fp(*col, r, state[i]);
            }
        }
    }
    Ok(w.finish(height))
}
