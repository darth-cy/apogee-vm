//! `RX_IO`, RX's frame family (`docs/spec/rx.md` §2.3, §5.2): the call's
//! frame row and one row an IO op, sharing one layout, on
//! `crate::delegation`'s builder and [`crate::rx`]'s op row.
//!
//! The frame row (`frame`) reads the anchor and the frame's four words, its
//! lanes 0 and 1, written back, and starts and ends the call's control chain.
//! An op row (`op`) reads the state it overwrites, fills its eight lane slots
//! from RAM, ports, the state or its constants, and stores, sends, squeezes,
//! permutes or keeps as its two masks say:
//!
//! ```text
//! M   live call stamp rpc dp frame op number addr last end state_at
//!     rts_w rv_w wv_w (w < 16)   V_j (j < 8)   X_k Y_k u_k (k < 16)
//!     acc_j pin_j pout_j sq_j (j < 8)   rd keep perm
//! W   mask_a mask_b base prev ka kb
//!     st_j xr_j xc_j ka_j kb_j ar_j ac_j (j < 8)   fresh abs   dpa
//!     g0_w g1_w h_w (w < 16)   inv_j top_j (j < 8)   cnt cnt_c0 room room_h16   mult_range16 mult_decoder
//! S   the program table (7)
//!
//! mask_a = rd + 2·fresh + 4·perm + 8·keep + 16·abs + Σ_{j<4} 2^{5+11j}·L_j     mask_b = Σ_{j<4} 2^{11j}·L_{4+j}
//! L_j    = acc_j + 2·st_j + 4·pin_j + 8·xr_j + 16·xc_j + 32·ka_j + 64·kb_j + 128·ar_j + 256·ac_j
//!          + 512·pout_j + 1024·sq_j
//!
//! kinds        frame − frame·live      op − live + frame, op boolean
//! frame_masks  frame·(mask_a − (2^5 + 2^16)),  frame·mask_b             the frame row: acc_0, acc_1
//! number       number − RX_RUN·frame
//! count        cnt − frame·rv_1, cnt < 2^20 (cnt_c0, its top scaled, the rest)
//! zero         frame·rv_3                                             the frame's ZERO is 0
//! last, end    last − K·rv_1        end − rv_0 − rv_1
//! room         room − (ADVICE_ORIGIN − 16)·frame + frame·addr, a word (room_h16)
//! addr_rule    op·(addr − base − dp + dpa)        dpa − abs·dp
//! state_rule   state_at − stamp + prev
//! word w       wv_w a word (h_w and the low halfword);  gap 4·call − live − rts_w ∈ [0, 2^38) (g0_w, g1_w)
//!              (acc_j − st_j)·(wv_w − rv_w), w ∈ {2j, 2j + 1}           a load writes back what it read
//! lane j       acc_j·(V_j − wv_{2j} − 2^32·wv_{2j+1})
//!              z_j = 3·0xFFFF·live − h_{2j} − (wv_{2j+1} − 2^16·h_{2j+1}) − h_{2j+1}
//!              z_j·top_j,  z_j·inv_j + top_j − live,  0xFFFF·live − 59·top_j − (wv_{2j} − 2^16·h_{2j}) ∈ [0, 2^16)
//!              xr_j·(V_j − X_j)   xc_j·(V_j − X_{8+j})   ka_j·(V_j − ka)   kb_j·(V_j − kb)
//!              Y_j − X_j − ar_j·(V_j − X_j)      Y_{8+j} − X_{8+j} − ac_j·(V_j − X_{8+j})
//! fresh        fresh·(X_k − IV_k), k < 16                  IV the transcript's initial state
//! u_rule       u_k − Σ_l M_E[k][l]·Y_l
//! read   anchor (DELEGATION, addr, call, number) under frame;   frame end (RX_CONTROL, call, last, end, rv_2) under frame
//!        control (RX_CONTROL, call, stamp, rpc, dp) under op;   state (RX, call, state_at + 256 + m, X_2m, X_2m+1) under rd
//!        port (RX, call, stamp + 8 + j, V_j, 0) under pin_j;   word w (RAM, addr + 4w, rts_w, rv_w) under acc_⌊w/2⌋
//! write  frame start (RX_CONTROL, call, 0, rv_0, rv_2) under frame;   control (RX_CONTROL, call, stamp + K, rpc + 1, dp) under op
//!        output (RX, call, stamp + 256 + m, Y_2m, Y_2m+1) under keep, (RX, call, stamp + 16 + m, u_2m, u_2m+1) under perm
//!        port (RX, call, stamp + 8 + j, V_j, 0) under pout_j;   squeeze (RX, call, stamp + 272 + j, X_j, 0) under sq_j
//!        word w (RAM, addr + 4w, 4·call, wv_w) under acc_⌊w/2⌋
//! lookup DECODER (rpc, mask_a, mask_b, base, prev, ka, kb) under op
//! ```
//!
//! A column the page writes `V_j`, `X_k` or `Y_k` is named in lower case,
//! `v_{j}`, `x_{k}`, `y_{k}`, and every indexed column with its index after
//! an underscore, as the page writes it: `rts_{w}`, `g0_{w}`, `acc_{j}`.
//!
//! Every leaf's mask has its own `m − m·m` gate, as
//! `constraints::memory::check_memory` asks of a leaf mask
//! (`docs/spec/memory.md` §8): `frame` one beside the two kind rules that
//! already imply it. 293 committed columns (151 `M`, 135 `W`, 7 `S`), 233
//! gates, 109 `RANGE16` obligations (the tree of 128 leaves, 18 free) and the
//! `DECODER` lookup, 35 and 50 leaves.

use alloc::format;
use alloc::vec::Vec;

use constants::delegation::rx::{io, COUNT, DATA, FRAME, IO_WORDS, PROG, ZERO};
pub use constants::delegation::rx::{LANE, SQUEEZE};
use constants::delegation::{self, Per};
use constants::{address_space, ecall, family, guest_memory, memory as mem};
use field::Fp;
use transcript::WIDTH;

use crate::delegation::{Builder, Part};
use crate::family::{k, Expr, T16, T32};
use crate::gadgets;
use crate::lookup::ChannelSpec;
use crate::poseidon2::{external_entry, PAIRS};
use crate::rx::{self, Control, K, OUTPUT, STRIDE};
use crate::{CircuitArtifact, Coeff, PolyAddress};

/// Boundary 1, the permutation's input `u = M_E·Y`: pair `m` at
/// `stamp + BOUNDARY + m`. Lane slot `j`'s port is at `stamp + LANE + j` and
/// squeezed lane `j`'s at `stamp + SQUEEZE + j`, after the output state
/// (`docs/spec/rx.md` §4.2).
pub const BOUNDARY: u64 = STRIDE;
/// The frame row's `mask_a` (`frame_masks`): lane slots 0 and 1 loaded, the
/// frame's `PROG` and `COUNT`, `DATA` and `ZERO`, and nothing else. Its
/// `mask_b` is 0.
pub const FRAME_MASK_A: u64 =
    1 << (io::LANES_A + io::ACC) | 1 << (io::LANES_A + io::LANE_BITS + io::ACC);
/// `ADVICE_ORIGIN − 16`: the frame, four words, ends at or below the advice.
pub const ROOM: u64 = guest_memory::ADVICE_ORIGIN as u64 - 4 * FRAME as u64;
/// `0xFFFF`, a halfword's top.
const HALF: u64 = 0xffff;
/// `2^64 − p`: a lane both of whose words' halfwords but the lowest are all
/// ones is canonical exactly when that one is at most `0xFFFF − 59`.
const WRAP: u64 = 59;
/// The gap's top chunk's bits, `TS_BITS = 32 + GAP_TOP`.
const GAP_TOP: u32 = mem::TS_BITS - 32;

const _: () = {
    assert!(FRAME_MASK_A == (1 << 5) + (1 << 16));
    assert!(SQUEEZE == OUTPUT + STRIDE && SQUEEZE + io::LANES as u64 <= K);
    assert!(LANE + io::LANES as u64 <= BOUNDARY && BOUNDARY + PAIRS as u64 <= 2 * STRIDE);
    // An entry's words are its lanes', two a lane; the frame is lanes 0 and
    // 1, PROG and COUNT, DATA and ZERO.
    assert!(IO_WORDS == 2 * io::LANES && WIDTH == 2 * io::LANES && PAIRS == io::LANES);
    assert!(FRAME == 4 && PROG == 0 && COUNT == 1 && DATA == 2 && ZERO == 3);
    // A gap is two chunks and a top below 2^16, and the write is at 4·call.
    assert!(mem::TS_BITS > 32 && mem::TS_BITS < 48 && delegation::FRAME_DELTA == 0);
    assert!(0u64.wrapping_sub(field::A64_C5) == WRAP);
    // The registry's words an entry and rows an entry.
    let t = &delegation::TYPES;
    assert!(t[11].0 == family::RX_IO && t[11].1 == ecall::RX_RUN);
    assert!(t[11].2 == IO_WORDS && t[11].3 == 1 && matches!(t[11].4, Per::RxIo));
};

/// Where lane slot `j`'s bits begin, and in which mask: `(false, at)` in
/// `mask_a`, `(true, at)` in `mask_b` (`program::rx::IoMask::lane_at`).
pub fn lane_at(j: usize) -> (bool, u32) {
    assert!(j < io::LANES, "lane slot {j}");
    match j < io::LANES_IN_A {
        true => (false, io::LANES_A + io::LANE_BITS * j as u32),
        false => (true, io::LANE_BITS * (j - io::LANES_IN_A) as u32),
    }
}

/// Lane slot `j`'s eleven bits: `acc pin pout sq` leaf masks, `M` columns,
/// and the rest `W` columns.
#[derive(Clone, Copy)]
struct Slot {
    acc: PolyAddress,
    pin: PolyAddress,
    pout: PolyAddress,
    sq: PolyAddress,
    st: PolyAddress,
    xr: PolyAddress,
    xc: PolyAddress,
    ka: PolyAddress,
    kb: PolyAddress,
    ar: PolyAddress,
    ac: PolyAddress,
}

impl Slot {
    /// `L_j`'s bits, each at its position within the slot.
    fn bits(&self) -> [(u32, PolyAddress); 11] {
        [
            (io::ACC, self.acc),
            (io::ST, self.st),
            (io::PIN, self.pin),
            (io::XR, self.xr),
            (io::XC, self.xc),
            (io::KA, self.ka),
            (io::KB, self.kb),
            (io::AR, self.ar),
            (io::AC, self.ac),
            (io::POUT, self.pout),
            (io::SQ, self.sq),
        ]
    }
}

/// `n` new `M` columns `<name>_{i}`.
fn mcols(b: &mut Builder, name: &str, n: usize) -> Vec<PolyAddress> {
    (0..n).map(|i| b.mcol(&format!("{name}_{i}"))).collect()
}

/// `RX_IO`'s row: the columns in the page's order, then its rules, its
/// obligations, its leaves and its `DECODER` lookup.
fn io_row() -> Builder {
    let mut b = Builder::new(family::RX_IO);
    let live = b.live;

    // `M`: the control, the kinds, the frame's, the words, the lanes, the
    // state, the leaf masks.
    let c = Control::columns(&mut b);
    let frame = rx::mask_column(&mut b, "frame");
    let op = rx::mask_column(&mut b, "op");
    let [number, addr, last, end, state_at] =
        ["number", "addr", "last", "end", "state_at"].map(|n| b.mcol(n));
    let (mut rts, mut rv, mut wv) = (Vec::new(), Vec::new(), Vec::new());
    for w in 0..IO_WORDS {
        rts.push(b.mcol(&format!("rts_{w}")));
        rv.push(b.mcol(&format!("rv_{w}")));
        wv.push(b.mcol(&format!("wv_{w}")));
    }
    let v = mcols(&mut b, "v", io::LANES);
    let (mut x, mut y, mut u) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..WIDTH {
        x.push(b.mcol(&format!("x_{i}")));
        y.push(b.mcol(&format!("y_{i}")));
        u.push(b.mcol(&format!("u_{i}")));
    }
    let masks: Vec<[PolyAddress; 4]> = (0..io::LANES)
        .map(|j| ["acc", "pin", "pout", "sq"].map(|n| rx::mask_column(&mut b, &format!("{n}_{j}"))))
        .collect();
    let [rd, keep, perm] = ["rd", "keep", "perm"].map(|n| rx::mask_column(&mut b, n));

    // `W`: the program table's fields, the slots' other bits, the op's, then
    // the bounds' and the canonical tests' columns.
    let [mask_a, mask_b, base, prev, ka, kb] =
        ["mask_a", "mask_b", "base", "prev", "ka", "kb"].map(|n| b.col(n));
    let mut slots = Vec::with_capacity(io::LANES);
    for (j, [acc, pin, pout, sq]) in masks.into_iter().enumerate() {
        let [st, xr, xc, ka_j, kb_j, ar, ac] =
            ["st", "xr", "xc", "ka", "kb", "ar", "ac"].map(|n| b.bit(&format!("{n}_{j}")));
        slots.push(Slot {
            acc,
            pin,
            pout,
            sq,
            st,
            xr,
            xc,
            ka: ka_j,
            kb: kb_j,
            ar,
            ac,
        });
    }
    let fresh = b.bit("fresh");
    let abs = b.bit("abs");
    let dpa = b.col("dpa");
    let (mut g0, mut g1, mut h) = (Vec::new(), Vec::new(), Vec::new());
    for w in 0..IO_WORDS {
        g0.push(b.col(&format!("g0_{w}")));
        g1.push(b.col(&format!("g1_{w}")));
        h.push(b.col(&format!("h_{w}")));
    }
    let (mut inv, mut top) = (Vec::new(), Vec::new());
    for j in 0..io::LANES {
        inv.push(b.col(&format!("inv_{j}")));
        top.push(b.col(&format!("top_{j}")));
    }
    // `count` and `room`, each with the chunk its bound names after it.
    let cnt = b.col("cnt");
    b.gate("count_rule", cnt - frame * rv[COUNT]);
    b.bounded("cnt", cnt.into(), rx::OP_BITS);
    let room = b.col("room");
    b.gate("room_rule", room - frame * ROOM + frame * addr);
    b.word("room", room.into());

    // §5.1: the masks, packed, each bit boolean.
    let mut bits_a = Vec::from([
        (io::RD, rd),
        (io::FRESH, fresh),
        (io::PERM, perm),
        (io::KEEP, keep),
        (io::ABS, abs),
    ]);
    let mut bits_b = Vec::new();
    for (j, s) in slots.iter().enumerate() {
        let (in_b, first) = lane_at(j);
        let side = if in_b { &mut bits_b } else { &mut bits_a };
        side.extend(s.bits().map(|(at, x)| (first + at, x)));
    }
    rx::packed(&mut b, "mask_a", mask_a, &bits_a);
    rx::packed(&mut b, "mask_b", mask_b, &bits_b);

    // The kinds and the frame row's.
    b.gate("frame_rule", frame - frame * live);
    b.gate("op_rule", op - live + frame);
    b.gate("frame_mask_a", (mask_a - k(FRAME_MASK_A)) * frame);
    b.gate("frame_mask_b", frame * mask_b);
    b.gate("number_rule", number - frame * ecall::RX_RUN as u64);
    b.gate("zero_rule", frame * rv[ZERO]);
    b.gate("last_rule", last - rv[COUNT] * K);
    b.gate("end_rule", end - rv[PROG] - rv[COUNT]);
    b.gate("addr_rule", (addr - base - c.dp + dpa) * op);
    b.gate("dpa_rule", dpa - abs * c.dp);
    b.gate("state_rule", state_at - c.stamp + prev);

    // Each word a word, its gap below the call's timestamp under `live`, a
    // masked-off word's too, and a load's written back.
    for w in 0..IO_WORDS {
        let s = &slots[w / 2];
        b.range16(&format!("wv_{w}_hi_range"), h[w].into());
        b.range16(&format!("wv_{w}_lo_range"), wv[w] - h[w] * T16);
        let gap = c.call * mem::TS_STEP - live - rts[w];
        b.range16(&format!("gap_{w}_c0_range"), g0[w].into());
        b.small(&format!("gap_{w}_c1"), g1[w], GAP_TOP);
        b.range16(
            &format!("gap_{w}_lo_range"),
            gap - g0[w] * T16 - g1[w] * T32,
        );
        b.gate(&format!("write_back_{w}"), (s.acc - s.st) * (wv[w] - rv[w]));
    }

    // Each lane its words', canonical, and its slot's source; `Y` the state
    // with the slots overwritten.
    let lit = |v: u64| Coeff::Literal(Fp::from_u64(v));
    for (j, s) in slots.iter().enumerate() {
        let (lo, hi) = (2 * j, 2 * j + 1);
        b.gate(&format!("lane_{j}"), (v[j] - wv[lo] - wv[hi] * T32) * s.acc);
        // `z_j`: every halfword of the lane but the lowest all ones.
        let z = [
            (lit(3 * HALF), live),
            (Coeff::Literal(Fp::MINUS_ONE), h[lo]),
            (Coeff::Literal(Fp::MINUS_ONE), wv[hi]),
            (lit(T16 - 1), h[hi]),
        ];
        let [inverse, at_nonzero] = gadgets::is_zero(&z, inv[j], top[j], live);
        b.push_gate(&format!("top_{j}_inverse"), inverse);
        b.push_gate(&format!("top_{j}_at_nonzero"), at_nonzero);
        b.range16(
            &format!("canonical_{j}"),
            live * HALF - top[j] * WRAP - (wv[lo] - h[lo] * T16),
        );
        b.gate(&format!("xr_{j}_rule"), (v[j] - x[j]) * s.xr);
        b.gate(&format!("xc_{j}_rule"), (v[j] - x[8 + j]) * s.xc);
        b.gate(&format!("ka_{j}_rule"), (v[j] - ka) * s.ka);
        b.gate(&format!("kb_{j}_rule"), (v[j] - kb) * s.kb);
        b.gate(&format!("y_{j}_rule"), y[j] - x[j] - (v[j] - x[j]) * s.ar);
        b.gate(
            &format!("y_{}_rule", 8 + j),
            y[8 + j] - x[8 + j] - (v[j] - x[8 + j]) * s.ac,
        );
    }
    let iv = transcript::initial_state();
    for (i, xi) in x.iter().enumerate() {
        b.gate(
            &format!("fresh_{i}"),
            fresh * *xi - Expr::from(fresh) * iv[i],
        );
    }
    for (i, ui) in u.iter().enumerate() {
        let mut e = Expr::from(*ui);
        for (l, yl) in y.iter().enumerate() {
            e = e - Expr::from(*yl) * external_entry(i, l);
        }
        b.gate(&format!("u_{i}_rule"), e);
    }

    // The leaves.
    let (control, space, ram) = (
        address_space::RX_CONTROL,
        address_space::RX,
        address_space::RAM,
    );
    let call = || Part::of(c.call);
    let anchor = [Part::of(addr), call(), Part::of(number), Part::default()];
    b.leaf_under(
        frame,
        false,
        "read_anchor",
        address_space::DELEGATION,
        anchor,
    );
    let frame_end = [call(), Part::of(last), Part::of(end), Part::of(rv[DATA])];
    b.leaf_under(frame, false, "read_frame_end", control, frame_end);
    let frame_start = [
        call(),
        Part::default(),
        Part::of(rv[PROG]),
        Part::of(rv[DATA]),
    ];
    b.leaf_under(frame, true, "write_frame_start", control, frame_start);
    c.chain(&mut b, op);
    for m in 0..PAIRS {
        let at = Part::plus(state_at, OUTPUT + m as u64);
        let state = [call(), at, Part::of(x[2 * m]), Part::of(x[2 * m + 1])];
        b.leaf_under(rd, false, &format!("read_state{m}"), space, state);
    }
    for (j, s) in slots.iter().enumerate() {
        let at = Part::plus(c.stamp, LANE + j as u64);
        let port = [call(), at, Part::of(v[j]), Part::default()];
        b.leaf_under(s.pin, false, &format!("read_port{j}"), space, port);
    }
    for w in 0..IO_WORDS {
        let at = Part::plus(addr, 4 * w as u64);
        let word = [at, Part::of(rts[w]), Part::of(rv[w]), Part::default()];
        b.leaf_under(slots[w / 2].acc, false, &format!("read_w{w}"), ram, word);
    }
    for m in 0..PAIRS {
        let at = Part::plus(c.stamp, OUTPUT + m as u64);
        let output = [call(), at, Part::of(y[2 * m]), Part::of(y[2 * m + 1])];
        b.leaf_under(keep, true, &format!("write_output{m}"), space, output);
    }
    for m in 0..PAIRS {
        let at = Part::plus(c.stamp, BOUNDARY + m as u64);
        let input = [call(), at, Part::of(u[2 * m]), Part::of(u[2 * m + 1])];
        b.leaf_under(perm, true, &format!("write_u{m}"), space, input);
    }
    for (j, s) in slots.iter().enumerate() {
        let at = Part::plus(c.stamp, LANE + j as u64);
        let port = [call(), at, Part::of(v[j]), Part::default()];
        b.leaf_under(s.pout, true, &format!("write_port{j}"), space, port);
    }
    for (j, s) in slots.iter().enumerate() {
        let at = Part::plus(c.stamp, SQUEEZE + j as u64);
        let squeezed = [call(), at, Part::of(x[j]), Part::default()];
        b.leaf_under(s.sq, true, &format!("write_squeeze{j}"), space, squeezed);
    }
    for w in 0..IO_WORDS {
        let at = Part::plus(addr, 4 * w as u64);
        let now = Part {
            columns: alloc::vec![c.call; mem::TS_STEP as usize],
            plus: delegation::FRAME_DELTA,
        };
        let word = [at, now, Part::of(wv[w]), Part::default()];
        b.leaf_under(slots[w / 2].acc, true, &format!("write_w{w}"), ram, word);
    }

    b.decoder_under(
        op,
        &[
            ("rpc", c.rpc),
            ("mask_a", mask_a),
            ("mask_b", mask_b),
            ("base", base),
            ("prev", prev),
            ("ka", ka),
            ("kb", kb),
        ],
    );
    b
}

/// `RX_IO`'s circuit over `2^trace_vars` rows; at least `2^16`, its
/// `RANGE16` table's, which the registry refuses below.
pub fn artifact(trace_vars: u32) -> CircuitArtifact {
    io_row().artifact(trace_vars)
}

/// `RX_IO`'s channels: `RANGE16` and `DECODER`.
pub fn channels() -> Vec<ChannelSpec> {
    io_row().channels()
}
