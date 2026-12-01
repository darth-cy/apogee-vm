//! `RX_IO`'s fill (`docs/spec/rx.md` §5.2, §7): a call's frame row and one
//! row an IO op, from each entry's words and its carry, `IoCarry`, in the
//! columns `constraints::rx_io` names.
//!
//! **The seam.** The fill reads its shard's entries through [`IoEntries`]
//! alone, which is [`RxEntries`] with each entry's sixteen words, and takes
//! them from its source in `super::entries` alone, as `RX_ARITH`'s and
//! `RX_ROUNDS`' fills do. `RX_RUN`'s buffer is `trace::DelegationTrace`, cut
//! to a shard as a [`FrameSlice`]; a buffer of another shape plugs in by
//! implementing both traits and changing that one function.
//!
//! An entry is the frame's where its carry's `op` is 0 and an IO op's where
//! it is 1 (§7). The frame's words are 0–3, its `PROG`, `COUNT`, `DATA` and
//! `ZERO`; an op's word `w` is lane `⌊w/2⌋`'s low or high word at
//! `addr + 4w`, `addr` computed from the op's fields and the call's `dp`,
//! never from the entry's base. The fill checks what the circuit holds
//! before it writes a row — the frame's count, its `ZERO` and its place
//! below the advice, every word where its row's address puts it and read
//! before the call, a load written back, a store writing its lane's words, a
//! loaded lane canonical, one source a lane, a fresh state the initial one —
//! and refuses an entry that breaks one, naming its cycle and op, rather than
//! leaving a proof that does not verify.

use constants::delegation::rx::{io as iok, COUNT, FRAME, IO_WORDS, MAX_OPS, PROG, ZERO};
use constants::{ecall, family, memory};
use constraints::rx::K;
use constraints::rx_io::ROOM;
use constraints::PolyAddress;
use field::Fp;
use poly::MultilinearPoly;
use program::rx::{IoCarry, IoLane, IoMask, IoOp, RxOp};
use trace::{FrameSlice, Query};
use transcript::WIDTH;

use super::{carry, entries, stamp, RxEntries};
use crate::fill::{ShardSource, Witness};
use crate::Program;

/// One shard's `RX_IO` entries, as the fill reads them: [`RxEntries`]' cycle
/// and carry, and each entry's words (`docs/spec/rx.md` §7).
pub(crate) trait IoEntries: RxEntries {
    /// Entry `e`'s word `w`: its address, read timestamp and the values it
    /// read and wrote, `Query::ABSENT` where the entry does not access it.
    fn query(&self, e: usize, w: usize) -> Query;
}

impl IoEntries for FrameSlice<'_> {
    fn query(&self, e: usize, w: usize) -> Query {
        let s = self.word(w);
        Query {
            addr: s.addr[e],
            read_ts: s.read_ts[e],
            read_value: s.read_value[e],
            write_value: s.write_value[e],
        }
    }
}

/// A lane slot's bits by the names the circuit gives them, `<name>_{j}`, in
/// `L_j`'s order (`constants::delegation::rx::io`).
const SLOT_BITS: [&str; 11] = [
    "acc", "st", "pin", "xr", "xc", "ka", "kb", "ar", "ac", "pout", "sq",
];

fn slot_bits(l: &IoLane) -> [bool; 11] {
    [
        l.acc, l.st, l.pin, l.xr, l.xc, l.ka, l.kb, l.ar, l.ac, l.pout, l.sq,
    ]
}

/// What one `RX_IO` row is beside its call: everything the circuit does not
/// compute from it (`constraints::rx_io`).
struct Row {
    frame: bool,
    stamp: u64,
    rpc: u64,
    dp: u64,
    /// The address word `w` is at less `4w`, canonical.
    addr: u64,
    state_at: Fp,
    /// The program table's fields: the op's, or for the frame row its masks
    /// and zeros.
    fields: IoOp,
    mask: IoMask,
    /// Each word the row accesses.
    words: [Option<Query>; IO_WORDS],
    v: [Fp; iok::LANES],
    x: [Fp; WIDTH],
}

/// `RX_IO`, `constraints::rx_io`: one row an entry, the frame's or an IO
/// op's, from its words and its carry, its op's fields by its rpc; and the
/// program table, the family's setup columns (`program::rx::program_table`).
pub(in crate::fill) fn io(
    src: &ShardSource,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    io_columns(src.program, &entries(src, family::RX_IO)?, src.height)
}

fn io_columns(
    program: &Program,
    entries: &impl IoEntries,
    height: usize,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, String> {
    let fam = family::RX_IO;
    let ops = program::rx::ops(&program.image);
    let mut w = Witness::new(fam, entries.len());
    let cols = Columns::new(&mut w);
    for e in 0..entries.len() {
        let call = entries.cycle(e);
        let values = carry(entries, e, IoCarry::LEN);
        if values[IoCarry::OP] > 1 {
            let flag = values[IoCarry::OP];
            return Err(format!("cycle {call}: an RX_IO entry whose op is {flag}"));
        }
        let x = IoCarry::from_carry(&values);
        let row = match x.op {
            false => frame_row(entries, e, call)?,
            true => op_row(&ops, entries, e, call, &x)?,
        };
        cols.put(&mut w, e, call, &row);
    }
    let mut columns = w.finish(height);
    let table = program::rx::program_table(&program.image, fam, height as u32);
    for (j, column) in table.into_iter().enumerate() {
        columns.push((PolyAddress::Setup(j as u32), column));
    }
    Ok(columns)
}

/// Every word of `words` read before the call's timestamp `4·call`, so that
/// its gap `4·call − 1 − rts` is in `[0, 2^38)`, and a word the row leaves
/// out owes `4·call − 1`: the call's cycle is at least 1 and below `2^36`.
fn check_time(call: u64, words: &[Option<Query>]) -> Result<(), String> {
    if call == 0 || call >> (memory::TS_BITS - 2) != 0 {
        return Err(format!("an RX_RUN call at cycle {call}"));
    }
    let now = memory::TS_STEP * call;
    for (w, q) in words.iter().enumerate() {
        if let Some(q) = q.filter(|q| q.read_ts >= now) {
            let ts = q.read_ts;
            return Err(format!("cycle {call}: RX_IO word {w} last written at {ts}"));
        }
    }
    Ok(())
}

/// The frame row (`docs/spec/rx.md` §4.1, §5.2): its four words read and
/// written back at the frame's address, the rest absent; `COUNT` below
/// `2^20`, `ZERO` 0 and the frame below the advice, as `count`, `zero` and
/// `room` hold them.
fn frame_row(entries: &impl IoEntries, e: usize, call: u64) -> Result<Row, String> {
    let at = |why: String| format!("cycle {call}: RX_RUN's frame: {why}");
    let a0 = entries.query(e, 0).addr as u64;
    let mut words = [None; IO_WORDS];
    for (w, word) in words.iter_mut().enumerate() {
        let q = entries.query(e, w);
        if w >= FRAME {
            if q != Query::ABSENT {
                return Err(at(format!("its entry names word {w}, past the frame's")));
            }
            continue;
        }
        if q.addr as u64 != a0 + 4 * w as u64 {
            return Err(at(format!("word {w} is at {:#x}", q.addr)));
        }
        if q.write_value != q.read_value {
            return Err(at(format!("word {w} is not written back unchanged")));
        }
        *word = Some(q);
    }
    let read = |w: usize| words[w].map_or(0, |q| q.read_value);
    if read(COUNT) >= MAX_OPS as u64 {
        return Err(at(format!("COUNT {} is not below 2^20", read(COUNT))));
    }
    if read(ZERO) != 0 {
        return Err(at(format!("ZERO is {}", read(ZERO))));
    }
    if a0 > ROOM {
        return Err(at(format!("it is at {a0:#x}, reaching the advice")));
    }
    check_time(call, &words)?;
    let mut v = [Fp::ZERO; iok::LANES];
    for (l, lane) in v.iter_mut().enumerate().take(FRAME / 2) {
        *lane = Fp::from_u64(read(2 * l) | read(2 * l + 1) << 32);
    }
    let (mask_a, mask_b) = IoMask::FRAME.pack();
    Ok(Row {
        frame: true,
        stamp: 0,
        rpc: 0,
        dp: 0,
        addr: a0,
        state_at: Fp::ZERO,
        fields: IoOp {
            mask_a,
            mask_b,
            ..IoOp::default()
        },
        mask: IoMask::FRAME,
        words,
        v,
        x: [Fp::ZERO; WIDTH],
    })
}

/// An IO op's row (`docs/spec/rx.md` §2.3, §5.2): its op by its rpc, its
/// state `X` and port lanes from its carry, its lane slots' values by their
/// sources, and its accessed words where `addr + 4w` puts them.
fn op_row(
    ops: &[RxOp],
    entries: &impl IoEntries,
    e: usize,
    call: u64,
    x: &IoCarry,
) -> Result<Row, String> {
    let at = |why: String| format!("cycle {call}: RX_IO op {} at rpc {}: {why}", x.i, x.rpc);
    let op = match ops.get(x.rpc as usize) {
        Some(RxOp::Io(op)) => *op,
        _ => return Err(at("no RX_IO op has the rpc".into())),
    };
    let mask = IoMask::unpack(op.mask_a, op.mask_b).ok_or_else(|| {
        at(format!(
            "its masks {:#x} and {:#x} are no op's",
            op.mask_a, op.mask_b
        ))
    })?;
    let s = stamp(x.i).map_err(at)?;
    let state = x.x.map(Fp::from_u64);
    if mask.fresh && state != transcript::initial_state() {
        return Err(at(
            "it reads a fresh state that is not the initial one".into()
        ));
    }
    let dp = match mask.abs {
        true => Fp::ZERO,
        false => Fp::from_u64(x.dp),
    };
    let addr = (Fp::from_u64(op.base) + dp).to_u64();
    let mut words = [None; IO_WORDS];
    let mut v = [Fp::ZERO; iok::LANES];
    for (j, lane) in mask.lanes.iter().enumerate() {
        let load = lane.acc && !lane.st;
        let sources = [load, lane.pin, lane.xr, lane.xc, lane.ka, lane.kb];
        if sources.iter().filter(|on| **on).count() > 1 {
            return Err(at(format!("lane slot {j} has two sources")));
        }
        let pair = [2 * j, 2 * j + 1].map(|w| entries.query(e, w));
        v[j] = if load {
            let raw = pair[0].read_value | pair[1].read_value << 32;
            Fp::from_canonical(raw)
                .ok_or_else(|| at(format!("lane slot {j} loads {raw:#x}, at or above p")))?
        } else if lane.pin {
            Fp::from_u64(x.ports[j])
        } else if lane.xr {
            state[j]
        } else if lane.xc {
            state[iok::LANES + j]
        } else if lane.ka {
            Fp::from_u64(op.ka)
        } else if lane.kb {
            Fp::from_u64(op.kb)
        } else {
            Fp::ZERO
        };
        if !lane.acc {
            continue;
        }
        let stored = v[j].to_u64();
        for (half, q) in pair.into_iter().enumerate() {
            let w = 2 * j + half;
            if q.addr as u128 != addr as u128 + 4 * w as u128 {
                return Err(at(format!("word {w} is at {:#x}", q.addr)));
            }
            let written = match lane.st {
                true => (stored >> (32 * half)) & 0xffff_ffff,
                false => q.read_value,
            };
            if q.write_value != written {
                let what = if lane.st {
                    "its lane's word"
                } else {
                    "what it read"
                };
                return Err(at(format!(
                    "word {w} writes {:#x}, not {what}",
                    q.write_value
                )));
            }
            words[w] = Some(q);
        }
    }
    check_time(call, &words)?;
    Ok(Row {
        frame: false,
        stamp: s,
        rpc: x.rpc,
        dp: x.dp,
        addr,
        state_at: Fp::from_u64(s) - Fp::from_u64(op.prev),
        fields: op,
        mask,
        words,
        v,
        x: state,
    })
}

/// `RX_IO`'s columns, each resolved once by the name the circuit gives it.
struct Columns {
    /// `live call stamp rpc dp frame op number addr`.
    head: [usize; 9],
    /// `last end state_at`, field elements.
    derived: [usize; 3],
    /// `rts_w rv_w wv_w h_w g0_w g1_w`, a word each.
    words: Vec<[usize; 6]>,
    v: Vec<usize>,
    /// `x_k y_k u_k`.
    state: Vec<[usize; 3]>,
    /// Each lane slot's bits, [`SLOT_BITS`]' order.
    slots: Vec<[usize; 11]>,
    /// `rd fresh perm keep abs`.
    bits: [usize; 5],
    /// `mask_a mask_b base prev ka kb`.
    fields: [usize; 6],
    /// `inv_j top_j`.
    canonical: Vec<[usize; 2]>,
    /// `dpa cnt cnt_c0 room room_h16`.
    tail: [usize; 5],
}

impl Columns {
    fn new(w: &mut Witness) -> Columns {
        let head = [
            "live", "call", "stamp", "rpc", "dp", "frame", "op", "number", "addr",
        ]
        .map(|n| w.col(n));
        let derived = ["last", "end", "state_at"].map(|n| w.fcol(n));
        let words = (0..IO_WORDS)
            .map(|i| ["rts", "rv", "wv", "h", "g0", "g1"].map(|n| w.col(&format!("{n}_{i}"))))
            .collect();
        let v = (0..iok::LANES).map(|j| w.fcol(&format!("v_{j}"))).collect();
        let state = (0..WIDTH)
            .map(|i| ["x", "y", "u"].map(|n| w.fcol(&format!("{n}_{i}"))))
            .collect();
        let slots = (0..iok::LANES)
            .map(|j| SLOT_BITS.map(|n| w.col(&format!("{n}_{j}"))))
            .collect();
        let bits = ["rd", "fresh", "perm", "keep", "abs"].map(|n| w.col(n));
        let fields = ["mask_a", "mask_b", "base", "prev", "ka", "kb"].map(|n| w.col(n));
        let canonical = (0..iok::LANES)
            .map(|j| [w.fcol(&format!("inv_{j}")), w.col(&format!("top_{j}"))])
            .collect();
        let tail = ["dpa", "cnt", "cnt_c0", "room", "room_h16"].map(|n| w.col(n));
        Columns {
            head,
            derived,
            words,
            v,
            state,
            slots,
            bits,
            fields,
            canonical,
            tail,
        }
    }

    /// Row `r`, the entry of `call` that `row` is.
    fn put(&self, w: &mut Witness, r: usize, call: u64, row: &Row) {
        let read = |i: usize| row.words[i].map_or(0, |q| q.read_value);
        let wrote = |i: usize| row.words[i].map_or(0, |q| q.write_value);
        let frame = row.frame as u64;
        let head = [
            1,
            call,
            row.stamp,
            row.rpc,
            row.dp,
            frame,
            1 - frame,
            frame * ecall::RX_RUN as u64,
            row.addr,
        ];
        for (c, value) in self.head.iter().zip(head) {
            w.put(*c, r, value);
        }
        let derived = [
            Fp::from_u64(K) * Fp::from_u64(read(COUNT)),
            Fp::from_u64(read(PROG)) + Fp::from_u64(read(COUNT)),
            row.state_at,
        ];
        for (c, value) in self.derived.iter().zip(derived) {
            w.put_fp(*c, r, value);
        }
        // A word's gap below the call's timestamp, `4·call − 1 − rts`, its
        // read timestamp 0 where the row leaves it out (`check_time`).
        for (i, cols) in self.words.iter().enumerate() {
            let rts = row.words[i].map_or(0, |q| q.read_ts);
            let gap = memory::TS_STEP * call - 1 - rts;
            let cells = [
                rts,
                read(i),
                wrote(i),
                wrote(i) >> 16,
                (gap >> 16) & 0xffff,
                gap >> 32,
            ];
            for (c, value) in cols.iter().zip(cells) {
                w.put(*c, r, value);
            }
        }
        for (c, value) in self.v.iter().zip(row.v) {
            w.put_fp(*c, r, value);
        }
        // `Y`, `X` with the slots overwritten, and `u = M_E·Y`.
        let mut y = row.x;
        for (j, lane) in row.mask.lanes.iter().enumerate() {
            if lane.ar {
                y[j] = row.v[j];
            }
            if lane.ac {
                y[iok::LANES + j] = row.v[j];
            }
        }
        let mut u = y;
        transcript::external(&mut u);
        for (i, [cx, cy, cu]) in self.state.iter().enumerate() {
            w.put_fp(*cx, r, row.x[i]);
            w.put_fp(*cy, r, y[i]);
            w.put_fp(*cu, r, u[i]);
        }
        for (cols, lane) in self.slots.iter().zip(&row.mask.lanes) {
            for (c, on) in cols.iter().zip(slot_bits(lane)) {
                w.put(*c, r, on as u64);
            }
        }
        let m = &row.mask;
        for (c, on) in self.bits.iter().zip([m.rd, m.fresh, m.perm, m.keep, m.abs]) {
            w.put(*c, r, on as u64);
        }
        let f = &row.fields;
        for (c, value) in self
            .fields
            .iter()
            .zip([f.mask_a, f.mask_b, f.base, f.prev, f.ka, f.kb])
        {
            w.put(*c, r, value);
        }
        // Each lane's top test over its written words: 1 where every halfword
        // but the lowest is all ones, else the inverse of their shortfall.
        for (j, [inv, top]) in self.canonical.iter().enumerate() {
            let (lo, hi) = (wrote(2 * j), wrote(2 * j + 1));
            let short = 3 * 0xffff - (lo >> 16) - (hi & 0xffff) - (hi >> 16);
            match Fp::from_u64(short).inverse() {
                Some(i) => w.put_fp(*inv, r, i),
                None => w.put(*top, r, 1),
            }
        }
        let (cnt, room) = match row.frame {
            true => (read(COUNT), ROOM - row.addr),
            false => (0, 0),
        };
        let dpa = if row.mask.abs { row.dp } else { 0 };
        let tail = [dpa, cnt, cnt >> 16, room, room >> 16];
        for (c, value) in self.tail.iter().zip(tail) {
            w.put(*c, r, value);
        }
    }
}
