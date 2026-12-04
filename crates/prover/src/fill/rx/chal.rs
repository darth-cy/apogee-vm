//! `RX_CHAL`'s fill (`docs/spec/rx.md` §5.4, §7): one row an op, `TABLE`,
//! `PICK` or `CHECK`, from its entry's carry, `ChalCarry`, and its op's
//! fields, in the columns `constraints::rx_chal` names; and the program
//! table and the binomial table, the family's setup columns
//! (`program::rx::setup_columns`).
//!
//! **The seam.** The fill reads its shard's entries through [`RxEntries`]
//! alone and takes them from its source in `super::entries` alone, as
//! `RX_ARITH`'s does.
//!
//! A row computes what its carry does not hold: each slot's weight and twos'
//! count, a used slot's gap and binomial pieces, the sums out, and a
//! `CHECK`'s permutation input `u`, its lanes' halfwords and canonical tests,
//! its quotient's halfwords, the five carries of its identity and the
//! quotient's inverse below `K`. The fill checks what the circuit holds
//! before it writes a row — a `TABLE` reading its own value, a first `PICK`
//! starting from nothing, each used slot's position after the last and a
//! binomial entry, an unused slot without a sign or a two, a `CHECK` seeded
//! from its root and nonce with canonical lanes, its family's twos and a
//! quotient below `K` whose identity holds — and refuses an entry that breaks
//! one, naming its cycle and op, rather than leaving a proof that does not
//! verify. Like the circuit's rows, it sees one op at a time: whether a
//! `CHECK`'s lanes are its stream's permutation and its sums the `PICK`s'
//! is `RX_ROUNDS`' and the space `RX`'s to hold.

use constants::delegation::rx::{binomial as bn, chal as ck};
use constants::family;
use constraints::rx_chal::{
    BOUND, CARRIES, CARRY, CHUNKS, DIGITS, DOMAIN, G128, G64, K128, K64, LANES, QUOTIENT, SUM_NAMES,
};
use constraints::PolyAddress;
use field::{Fp, Fp2};
use poly::MultilinearPoly;
use program::rx::{
    binomial_entry, binomial_pieces, ChalCarry, ChalKind, ChalMask, ChalOp, ChalSums, RxOp,
};
use transcript::WIDTH;

use super::{carry, entries, fp2, stamp, RxEntries};
use crate::fill::{ShardSource, Witness};
use crate::Program;

const SLOTS: usize = ck::SLOTS;
/// A sum's index in `SUM_NAMES`, `program::rx::ChalSums`' order.
const S: usize = 2;
const SB: usize = 5;
const LAST: usize = 6;
const J: usize = 7;
/// `0xFFFF`, a halfword's top.
const HALF: u64 = 0xffff;
/// `2^64 − p`.
const WRAP: u64 = 59;

/// One slot of a row: its carry's position, sign, two and read, and what the
/// row computes from them.
#[derive(Clone, Copy)]
struct Slot {
    c: u64,
    sg: bool,
    t: bool,
    tj: Fp,
    p: Fp2,
    m: Fp,
    b: [u64; 3],
}

/// What one `RX_CHAL` row is beside its call (`constraints::rx_chal`).
struct Row {
    stamp: u64,
    rpc: u64,
    dp: u64,
    op: ChalOp,
    mask: ChalMask,
    v: Fp2,
    ai: [Fp; 8],
    ao: [Fp; 8],
    slots: [Slot; SLOTS],
    u: [Fp; WIDTH],
    lanes: [u64; 4],
    /// A data `CHECK`'s coordinate, the lane at its port; 0 elsewhere.
    ic: Fp,
    x: [u64; CHUNKS],
    inv: [Fp; LANES],
    top: [bool; LANES],
    inv_k: Fp,
}

/// `RX_CHAL`, `constraints::rx_chal`: one row an entry, its op's fields by
/// its rpc; and the program table and the binomial table, the family's setup
/// columns.
pub(in crate::fill) fn chal(
    src: &ShardSource,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    chal_columns(src.program, &entries(src, family::RX_CHAL)?, src.height)
}

fn chal_columns(
    program: &Program,
    entries: &impl RxEntries,
    height: usize,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    let fam = family::RX_CHAL;
    let ops = program::rx::ops(&program.image);
    let mut w = Witness::new(fam, entries.len());
    let cols = Columns::new(&mut w);
    for e in 0..entries.len() {
        let call = entries.cycle(e);
        let row = chal_row(&ops, &carry(entries, e, ChalCarry::LEN), call)?;
        cols.put(&mut w, e, call, &row);
    }
    let mut columns = w.finish(height);
    let setup = program::rx::setup_columns(&program.image, fam, height as u32);
    for (j, column) in setup.into_iter().enumerate() {
        columns.push((PolyAddress::Setup(j as u32), column));
    }
    Ok(columns)
}

/// The row of the entry carrying `values` (`docs/spec/rx.md` §5.4), or what
/// it breaks.
fn chal_row(ops: &[RxOp], values: &[u64], call: u64) -> Result<Row, String> {
    // A sign or a two that is not a bit is refused before `from_carry` would
    // panic on it.
    for q in 0..SLOTS {
        let flags = &values[ChalCarry::SLOTS + 3 * q + 1..][..2];
        if flags.iter().any(|f| *f > 1) {
            return Err(format!(
                "cycle {call}: an RX_CHAL entry whose slot {q} carries the sign and two {flags:?}"
            ));
        }
    }
    let x = ChalCarry::from_carry(values);
    let at = |why: String| format!("cycle {call}: RX_CHAL op {} at rpc {}: {why}", x.i, x.rpc);
    let op = match ops.get(x.rpc as usize) {
        Some(RxOp::Chal(op)) => *op,
        _ => return Err(at("no RX_CHAL op has the rpc".into())),
    };
    let mask = ChalMask::unpack(op.mask).ok_or_else(|| {
        at(format!(
            "its mask {:#x} has a bit past its packing",
            op.mask
        ))
    })?;
    let kind = mask
        .kind()
        .ok_or_else(|| at(format!("its mask {:#x} is not one kind", op.mask)))?;
    if kind != ChalKind::Pick && (mask.first || mask.fam64 || mask.bin.contains(&true)) {
        return Err(at(format!("its mask {:#x} sets a PICK's bits", op.mask)));
    }
    if mask.data && !matches!(kind, ChalKind::Check128 | ChalKind::Check64) {
        return Err(at(format!("its mask {:#x} sets dyn off a CHECK", op.mask)));
    }
    // `ic` is a data `CHECK`'s port's lane, canonical as every lane is, and 0
    // on every other row, as `coordinate` holds it.
    let ic = match Fp::from_canonical(x.ic) {
        Some(ic) if mask.data || ic == Fp::ZERO => ic,
        _ => return Err(at(format!("it carries the coordinate lane {:#x}", x.ic))),
    };
    let ai = x.sums.to_values().map(Fp::from_u64);
    let mut row = Row {
        stamp: stamp(x.i).map_err(at)?,
        rpc: x.rpc,
        dp: x.dp,
        op,
        mask,
        v: Fp2::ZERO,
        ai,
        ao: ai,
        slots: slots(&x, &mask, ai[J]),
        u: [Fp::ZERO; WIDTH],
        lanes: [0; 4],
        ic,
        x: [0; CHUNKS],
        inv: [Fp::ZERO; LANES],
        top: [false; LANES],
        inv_k: Fp::ZERO,
    };
    match kind {
        ChalKind::Table => table(&x, &mut row),
        ChalKind::Pick => pick(&x, &mut row),
        ChalKind::Check128 => check(&x, false, &mut row),
        ChalKind::Check64 => check(&x, true, &mut row),
    }
    .map_err(at)?;
    sums_out(&mut row);
    Ok(row)
}

/// Every slot as its carry gives it, with what any row computes from it:
/// `tj_q = t_q·(ai.j + Σ_{r≤q} t_r)` and `m_q = t_q − 2·sg_q − 2·sg_q·t_q
/// + bin_q`, the weight `(1 − 2·sg_q)(1 + t_q)` where the slot is used.
fn slots(x: &ChalCarry, mask: &ChalMask, twos_in: Fp) -> [Slot; SLOTS] {
    let mut twos = twos_in;
    core::array::from_fn(|q| {
        let carried = x.slots[q];
        let bit = |on: bool| Fp::from_u64(on as u64);
        let (sg, t) = (bit(carried.sg), bit(carried.t));
        twos += t;
        Slot {
            c: carried.c,
            sg: carried.sg,
            t: carried.t,
            tj: t * twos,
            p: fp2(x.reads[q]),
            m: t - sg - sg - sg * t - sg * t + bit(mask.bin[q]),
            b: [0; 3],
        }
    })
}

/// A `TABLE` (§2.4): its value the lanes at its ports, which its seven reads
/// find in its own entry, `d` and every position 0.
fn table(x: &ChalCarry, row: &mut Row) -> Result<(), String> {
    let own = x.reads[0];
    if row.op.d != 0 || x.slots.iter().any(|s| s.c != 0) || x.reads.iter().any(|r| *r != own) {
        return Err("a TABLE's seven reads are not its own value".into());
    }
    row.v = fp2(own);
    Ok(())
}

/// A `PICK` (§5.4): each used slot's position after the last, its gap below
/// `2^16`, and its binomial entry at position `kb + q + 1`; each unused slot
/// without a sign or a two.
fn pick(x: &ChalCarry, row: &mut Row) -> Result<(), String> {
    let m = row.mask;
    if m.first && x.sums != ChalSums::START {
        return Err("a first PICK's sums in are not the start".into());
    }
    let (positions, dim, twos) = match m.fam64 {
        false => (bn::POSITIONS_128, bn::DIM_128, 0),
        true => (bn::POSITIONS_64, bn::DIM_64, bn::TWOS_64),
    };
    let mut before = row.ai[LAST];
    for q in 0..SLOTS {
        let s = &mut row.slots[q];
        let here = Fp::from_u64(s.c);
        if !m.bin[q] {
            if s.sg || s.t {
                return Err(format!("its unused slot {q} carries a sign or a two"));
            }
            before = here;
            continue;
        }
        let gap = (here - before - Fp::ONE).to_u64();
        if gap >> 16 != 0 {
            let last = before.to_u64();
            return Err(format!(
                "slot {q}'s position {} does not follow {last}",
                s.c
            ));
        }
        row.x[q] = gap;
        let k = row.op.kb as u128 + q as u128 + 1;
        let j = s.tj.to_u64();
        if k > positions as u128 || s.c >= dim as u64 || j > twos as u64 {
            return Err(format!(
                "slot {q}'s position ({k}, {}, {j}) is no RX_BINOMIAL entry",
                s.c
            ));
        }
        s.b = binomial_pieces(binomial_entry(m.fam64, k as u32, s.c as u32, j as u32));
        before = here;
    }
    Ok(())
}

/// A `CHECK` (§2.4, §5.4): seeded from its root, its nonce and its
/// coordinate `i + ic`, the permutation's
/// input `u = M_E·Y` of the coordinate's block `Y`; its lanes split into
/// canonical halfwords; its quotient below `K`, its family's twos, and the
/// identity `2^δ·(N − sb) = 2^32·(k·G + Σ_r 2^{32r}·s_r)` held digit by digit.
fn check(x: &ChalCarry, fam64: bool, row: &mut Row) -> Result<(), String> {
    if x.slots[0].c != 0 || x.slots[1].c != 1 {
        return Err("its slots 0 and 1 do not read its root and nonce".into());
    }
    let (big_k, twos) = match fam64 {
        false => (K128, 0),
        true => (K64, bn::TWOS_64 as u64),
    };
    if x.sums.j != twos {
        return Err(format!("it reads {} twos, not {twos}", x.sums.j));
    }
    if x.k >= big_k {
        return Err(format!("its quotient {} is not below K = {big_k}", x.k));
    }
    if let Some(j) = x
        .lanes
        .iter()
        .position(|l| Fp::from_canonical(*l).is_none())
    {
        return Err(format!("its lane {j}, {:#x}, is at or above p", x.lanes[j]));
    }
    let mut y = [Fp::ZERO; WIDTH];
    let [root, nonce] = [row.slots[0].p, row.slots[1].p];
    let coordinate = Fp::from_u64(row.op.i) + row.ic;
    y[..4].copy_from_slice(&[root.c0, root.c1, nonce.c0, coordinate]);
    y[5] = Fp::from_u64(DOMAIN);
    transcript::external(&mut y);
    row.u = y;
    row.lanes = x.lanes;
    for j in 0..LANES {
        let h: [u64; 4] = core::array::from_fn(|a| (x.lanes[j] >> (16 * a)) & HALF);
        row.x[4 * j..4 * j + 4].copy_from_slice(&h);
        let short = 3 * HALF - h[1] - h[2] - h[3];
        row.top[j] = short == 0;
        row.inv[j] = Fp::from_u64(short).inverse().unwrap_or(Fp::ZERO);
        row.x[BOUND + j] = (HALF - WRAP * row.top[j] as u64)
            .checked_sub(h[0])
            .expect("a canonical lane's lowest halfword is within its bound");
    }
    for a in 0..4 {
        row.x[QUOTIENT + a] = (x.k >> (16 * a)) & HALF;
    }
    let carries = identity(&row.x, x.sums.s, x.sums.sb, fam64)
        .ok_or("its quotient and the sums it reads do not give its lanes' index")?;
    for (t, y) in carries.into_iter().enumerate() {
        let held = (y + CARRY as i64) as u64;
        row.x[CARRIES + 2 * t] = held & HALF;
        row.x[CARRIES + 2 * t + 1] = held >> 16;
    }
    row.inv_k = (Fp::from_u64(x.k) - Fp::from_u64(big_k))
        .inverse()
        .expect("k is below K");
    Ok(())
}

/// The identity's carries `y_0 … y_4` over the integers (§5.4, §6.5), from
/// a `CHECK` row's halfwords and quotient chunks in `x`, the rank's sums `s`
/// and the signs `sb` it reads: digit `t` is `2^δ·ν_t − π_{t−1} − s_{t−1} +
/// y_{t−1} = 2^32·y_t`, `y_5 = 0`. `None` where a digit does not hold or a
/// carry leaves `[−2^31, 2^31)`.
fn identity(x: &[u64; CHUNKS], s: [u64; 3], sb: u64, fam64: bool) -> Option<[i64; DIGITS - 1]> {
    let h: [i128; DIGITS] = core::array::from_fn(|n| (x[2 * n] + (x[2 * n + 1] << 16)) as i128);
    let (w, w2) = (WRAP as i128, (WRAP * WRAP) as i128);
    let nu = [
        h[0] - w * h[2] + w2 * h[4] - sb as i128,
        h[1] - w * h[3] + w2 * h[5],
        h[2] - 2 * w * h[4],
        h[3] - 2 * w * h[5],
        h[4],
        h[5],
    ];
    let g = if fam64 { G64 } else { G128 };
    let mut pi = [0i128; DIGITS - 1];
    for a in 0..4 {
        let kappa = x[QUOTIENT + a] as i128;
        for (j, gj) in g.iter().enumerate() {
            let weight = if (a + j) % 2 == 1 { 1 << 16 } else { 1 };
            pi[(a + j) / 2] += kappa * *gj as i128 * weight;
        }
    }
    let scale = if fam64 { 1 } else { 2 };
    let mut y = [0i64; DIGITS - 1];
    let mut carry = 0i128;
    for (t, nu) in nu.into_iter().enumerate() {
        let mut e = scale * nu + carry;
        if t > 0 {
            e -= pi[t - 1];
        }
        if (1..=3).contains(&t) {
            e -= s[t - 1] as i128;
        }
        if t + 1 == DIGITS {
            return (e == 0).then_some(y);
        }
        if e & 0xffff_ffff != 0 {
            return None;
        }
        carry = e >> 32;
        if !(-(1i128 << 31)..1i128 << 31).contains(&carry) {
            return None;
        }
        y[t] = carry as i64;
    }
    None
}

/// The sums out, which every row's gates give (§5.4): `ao.acc = ai.acc +
/// Σ_q m_q·P_q`, `ao.s_r = ai.s_r + Σ_q b{r}_q`, `ao.sb = ai.sb + w·Σ_q
/// 2^q·sg_q`, `ao.last = c_6`, `ao.j = ai.j + Σ_q t_q`.
fn sums_out(row: &mut Row) {
    let mut ao = row.ai;
    let w = Fp::from_u64(row.op.w);
    let mut acc = Fp2 {
        c0: ao[0],
        c1: ao[1],
    };
    for (q, s) in row.slots.iter().enumerate() {
        acc += s.p * s.m;
        for r in 0..3 {
            ao[S + r] += Fp::from_u64(s.b[r]);
        }
        if s.sg {
            ao[SB] += w * Fp::from_u64(1 << q);
        }
        if s.t {
            ao[J] += Fp::ONE;
        }
    }
    [ao[0], ao[1]] = [acc.c0, acc.c1];
    ao[LAST] = Fp::from_u64(row.slots[SLOTS - 1].c);
    row.ao = ao;
}

/// `RX_CHAL`'s columns, each resolved once by the name the circuit gives it.
struct Columns {
    /// `live call stamp rpc dp`.
    head: [usize; 5],
    v: [usize; 2],
    ai: Vec<usize>,
    ao: Vec<usize>,
    u: Vec<usize>,
    l: [usize; 4],
    ic: usize,
    /// `table pick check rdacc dyn`.
    kinds: [usize; 5],
    /// `mask d kb w i`.
    fields: [usize; 5],
    /// `first fam64 k128 k64`.
    flags: [usize; 4],
    bin: Vec<usize>,
    /// Each slot's integers, `c sg t b0 b1 b2`.
    ints: Vec<[usize; 6]>,
    /// Each slot's field elements, `tj p0 p1 m`.
    fps: Vec<[usize; 4]>,
    x: Vec<usize>,
    /// `inv_j top_j`.
    canonical: Vec<[usize; 2]>,
    inv_k: usize,
}

impl Columns {
    fn new(w: &mut Witness) -> Columns {
        let sums = |side: &str, w: &mut Witness| -> Vec<usize> {
            SUM_NAMES
                .iter()
                .map(|n| w.fcol(&format!("{side}_{n}")))
                .collect()
        };
        Columns {
            head: ["live", "call", "stamp", "rpc", "dp"].map(|n| w.col(n)),
            v: ["v0", "v1"].map(|n| w.fcol(n)),
            ai: sums("ai", w),
            ao: sums("ao", w),
            u: (0..WIDTH).map(|n| w.fcol(&format!("u_{n}"))).collect(),
            l: ["l0", "l1", "l2", "l3"].map(|n| w.col(n)),
            ic: w.fcol("ic"),
            kinds: ["table", "pick", "check", "rdacc", "dyn"].map(|n| w.col(n)),
            fields: ["mask", "d", "kb", "w", "i"].map(|n| w.col(n)),
            flags: ["first", "fam64", "k128", "k64"].map(|n| w.col(n)),
            bin: (0..SLOTS).map(|q| w.col(&format!("bin_{q}"))).collect(),
            ints: (0..SLOTS)
                .map(|q| ["c", "sg", "t", "b0", "b1", "b2"].map(|n| w.col(&format!("{n}_{q}"))))
                .collect(),
            fps: (0..SLOTS)
                .map(|q| {
                    [
                        format!("tj_{q}"),
                        format!("p_{q}0"),
                        format!("p_{q}1"),
                        format!("m_{q}"),
                    ]
                    .map(|n| w.fcol(&n))
                })
                .collect(),
            x: (0..CHUNKS).map(|n| w.col(&format!("x_{n}"))).collect(),
            canonical: (0..LANES)
                .map(|j| [w.fcol(&format!("inv_{j}")), w.col(&format!("top_{j}"))])
                .collect(),
            inv_k: w.fcol("inv_k"),
        }
    }

    /// Row `r`, the entry of `call` that `row` is.
    fn put(&self, w: &mut Witness, r: usize, call: u64, row: &Row) {
        for (c, value) in self.head.iter().zip([1, call, row.stamp, row.rpc, row.dp]) {
            w.put(*c, r, value);
        }
        w.put_fp(self.v[0], r, row.v.c0);
        w.put_fp(self.v[1], r, row.v.c1);
        for (cols, values) in [(&self.ai, row.ai), (&self.ao, row.ao)] {
            for (c, value) in cols.iter().zip(values) {
                w.put_fp(*c, r, value);
            }
        }
        for (c, value) in self.u.iter().zip(row.u) {
            w.put_fp(*c, r, value);
        }
        for (c, value) in self.l.iter().zip(row.lanes) {
            w.put(*c, r, value);
        }
        w.put_fp(self.ic, r, row.ic);
        let m = &row.mask;
        let check = m.k128 || m.k64;
        let rdacc = (m.pick && !m.first) || check;
        for (c, on) in self
            .kinds
            .iter()
            .zip([m.table, m.pick, check, rdacc, m.data])
        {
            w.put(*c, r, on as u64);
        }
        let f = &row.op;
        for (c, value) in self.fields.iter().zip([f.mask, f.d, f.kb, f.w, f.i]) {
            w.put(*c, r, value);
        }
        for (c, on) in self.flags.iter().zip([m.first, m.fam64, m.k128, m.k64]) {
            w.put(*c, r, on as u64);
        }
        for (c, on) in self.bin.iter().zip(m.bin) {
            w.put(*c, r, on as u64);
        }
        for (q, s) in row.slots.iter().enumerate() {
            let ints = [s.c, s.sg as u64, s.t as u64, s.b[0], s.b[1], s.b[2]];
            for (c, value) in self.ints[q].iter().zip(ints) {
                w.put(*c, r, value);
            }
            for (c, value) in self.fps[q].iter().zip([s.tj, s.p.c0, s.p.c1, s.m]) {
                w.put_fp(*c, r, value);
            }
        }
        for (c, value) in self.x.iter().zip(row.x) {
            w.put(*c, r, value);
        }
        for (j, [inv, top]) in self.canonical.iter().enumerate() {
            w.put_fp(*inv, r, row.inv[j]);
            w.put(*top, r, row.top[j] as u64);
        }
        w.put_fp(self.inv_k, r, row.inv_k);
    }
}
