//! RX's programs as derivation reads them (`docs/spec/rx.md` §3, §4.3, §5,
//! §7): the image's records as ops, the three program tables and `RX_CHAL`'s
//! binomial table as setup columns, the masks' packings, and what each
//! family's entry carries.
//!
//! The masks and the carries are the contract the executor, the circuits'
//! fills and derivation's checks share: the executor writes an entry's carry
//! with [`IoCarry`], [`ArithCarry`], [`ChalCarry`] and [`RoundsCarry`] and a
//! fill reads it back with the same type; a row's bits are [`IoMask`]'s,
//! [`ArithKind`]'s and [`ChalMask`]'s reading of its table row. The bits'
//! positions are `constants::delegation::rx`'s, which the circuits name too.
//! Which masks and fields form an op is [`rx_check`]'s (§3.3), each refusal a
//! [`RxRefusal`]: elsewhere here a mask is only its bits.
//!
//! # The tables, in one paragraph
//!
//! An op's **rpc** is its record's index in the image's programs concatenated.
//! Each of `RX_IO`, `RX_ARITH` and `RX_CHAL` has a program table: its ops'
//! rows ascending by rpc from row 0, each the rpc then the record's fields,
//! and `Fp::MINUS_ONE` in every column of every row after the last, of which
//! derivation keeps at least one (`RxTableTooShort`). It is the family's first
//! setup columns and its `DECODER` table; `RX_CHAL`'s next four are the
//! binomial table, the same at every height but for its zero rows.

use constants::delegation::rx::{arith as ak, binomial as bn, chal as ck, io as iok};
use constants::family;
use field::Fp;
use loader::{ProgramImage, RxRecord};
use poly::{MultilinearPoly, PolyBacking};

use crate::{lookup_tuple, FamilyId, ProgramError};

mod check;

pub use check::{rx_check, RxRefusal};

// ---------------------------------------------------------------------------
// Families and ops
// ---------------------------------------------------------------------------

/// The families whose ops are records, in family order: each has a program
/// table. `RX_ROUNDS`, the fourth, expands permutations and has none.
pub const PROGRAM_FAMILIES: [FamilyId; 3] = [family::RX_IO, family::RX_ARITH, family::RX_CHAL];

/// Whether `family` has a program table: `RX_IO`, `RX_ARITH` or `RX_CHAL`.
pub fn has_program_table(family: FamilyId) -> bool {
    PROGRAM_FAMILIES.contains(&family)
}

/// Whether `family` is one of `RX_RUN`'s four.
pub fn is_rx(family: FamilyId) -> bool {
    has_program_table(family) || family == family::RX_ROUNDS
}

/// An `RX_IO` op's fields, its program table's columns 1–6
/// (`docs/spec/rx.md` §2.3, §5.2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IoOp {
    /// The op's five bits and lane slots 0–3's ([`IoMask`]).
    pub mask_a: u64,
    /// Lane slots 4–7's bits.
    pub mask_b: u64,
    /// The RAM lanes' address less `dp`, or with `abs` the address: lane
    /// slot `j`'s RAM lane is at `addr + 8j`.
    pub base: u64,
    /// The stamp distance to the op whose output state it reads under `rd`,
    /// 0 without.
    pub prev: u64,
    /// The constant a lane slot takes under `ka_j`, a message's tag.
    pub ka: u64,
    /// The constant a lane slot takes under `kb_j`, a message's length.
    pub kb: u64,
}

/// An `RX_ARITH` op's fields, its program table's columns 1–6
/// (`docs/spec/rx.md` §2.2, §5.3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArithOp {
    /// The kind's one bit ([`ArithKind`]).
    pub mask: u64,
    /// The operands' distances, multiples of `K`: `a` at `s − da`, `b` at
    /// `s − db + K·idx`, `c` at `s − dc`.
    pub da: u64,
    pub db: u64,
    pub dc: u64,
    /// The kind's constants: `CONST`'s value `(k0, k1)`; `RANGE`'s and
    /// `SPLIT`'s `0` or `2^s`, and `2^(32−s)`; `READ`'s `len`; a port op's
    /// offset in `k0`; 0 otherwise.
    pub k0: u64,
    pub k1: u64,
}

/// An `RX_CHAL` op's fields, its program table's columns 1–5
/// (`docs/spec/rx.md` §2.4, §5.4).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChalOp {
    /// The kind's bits and a `PICK`'s slots ([`ChalMask`]).
    pub mask: u64,
    /// The distance to the block the op reads: a `PICK`'s power block, a
    /// `CHECK`'s root and nonce.
    pub d: u64,
    /// A `PICK`'s positions' offset, `7r` on its `r`-th: slot `q` is position
    /// `kb + q + 1`.
    pub kb: u64,
    /// A `PICK`'s sign weight, `2^kb`.
    pub w: u64,
    /// A `CHECK`'s coordinate in the constant mode; 0 in the data mode,
    /// whose coordinate is the lane at its lane slot 2 ([`ChalMask::data`]).
    pub i: u64,
}

/// An RX op: a record's family and fields (`docs/spec/rx.md` §3.1, §3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RxOp {
    Io(IoOp),
    Arith(ArithOp),
    Chal(ChalOp),
}

impl RxOp {
    /// The op `record` holds.
    ///
    /// Panics on a record `loader::is_rx_record` refuses, which no image
    /// holds: the loader and the wire form's reader refuse it first.
    pub fn decode(record: &RxRecord) -> RxOp {
        assert!(
            loader::is_rx_record(record),
            "an RX record the loader refuses: {record:?}"
        );
        let [f, a, b, c, d, e, g] = *record;
        match f as u32 {
            family::RX_IO => RxOp::Io(IoOp {
                mask_a: a,
                mask_b: b,
                base: c,
                prev: d,
                ka: e,
                kb: g,
            }),
            family::RX_ARITH => RxOp::Arith(ArithOp {
                mask: a,
                da: b,
                db: c,
                dc: d,
                k0: e,
                k1: g,
            }),
            _ => RxOp::Chal(ChalOp {
                mask: a,
                d: b,
                kb: c,
                w: d,
                i: e,
            }),
        }
    }

    /// The record holding the op: [`RxOp::decode`]'s inverse.
    pub fn record(&self) -> RxRecord {
        match *self {
            RxOp::Io(o) => [
                family::RX_IO as u64,
                o.mask_a,
                o.mask_b,
                o.base,
                o.prev,
                o.ka,
                o.kb,
            ],
            RxOp::Arith(o) => [
                family::RX_ARITH as u64,
                o.mask,
                o.da,
                o.db,
                o.dc,
                o.k0,
                o.k1,
            ],
            RxOp::Chal(o) => [family::RX_CHAL as u64, o.mask, o.d, o.kb, o.w, o.i, 0],
        }
    }

    /// The op's family, whose program table holds its row.
    pub fn family(&self) -> FamilyId {
        match self {
            RxOp::Io(_) => family::RX_IO,
            RxOp::Arith(_) => family::RX_ARITH,
            RxOp::Chal(_) => family::RX_CHAL,
        }
    }

    /// The op's row of its program table at `rpc`: the rpc, then its fields,
    /// [`lookup_tuple`]`(family)`'s columns.
    pub fn row(&self, rpc: u64) -> Vec<u64> {
        let record = self.record();
        let width = lookup_tuple(self.family()).len();
        std::iter::once(rpc)
            .chain(record[1..width].iter().copied())
            .collect()
    }
}

/// Every op of the image's programs, by rpc: the records concatenated in
/// section order (`docs/spec/rx.md` §3.1).
pub fn ops(image: &ProgramImage) -> Vec<RxOp> {
    image.rx.iter().flatten().map(RxOp::decode).collect()
}

/// Each program of the image, in section order, with the rpc of its first
/// op: program `k`'s op `t` is rpc `first + t`. `rx_check` reads a program
/// within its own records (`docs/spec/rx.md` §3.3).
pub fn programs(image: &ProgramImage) -> impl Iterator<Item = (u64, &[RxRecord])> {
    image.rx.iter().scan(0u64, |first, program| {
        let at = *first;
        *first += program.len() as u64;
        Some((at, program.as_slice()))
    })
}

/// How many of the image's ops are `family`'s.
pub fn op_count(image: &ProgramImage, family: FamilyId) -> u64 {
    image
        .rx
        .iter()
        .flatten()
        .filter(|r| r[0] == family as u64)
        .count() as u64
}

// ---------------------------------------------------------------------------
// The program tables
// ---------------------------------------------------------------------------

/// `RxTableTooShort` unless `family`'s program table keeps a `−1` row at
/// `height`: fewer ops than rows. The `−1` row is the neutral tuple a padding
/// row's `DECODER` lookup and `RX_IO`'s frame row's find, so a table of
/// `height` ops would leave no shard able to balance (`docs/spec/rx.md`
/// §3.2).
pub fn check_fits(image: &ProgramImage, family: FamilyId, height: u32) -> Result<(), ProgramError> {
    let ops = op_count(image, family);
    if ops >= height as u64 {
        return Err(ProgramError::RxTableTooShort {
            family,
            ops,
            height,
        });
    }
    Ok(())
}

/// `family`'s program table at `height`, its first setup columns and its
/// `DECODER` table (`docs/spec/rx.md` §3.2): [`lookup_tuple`]`(family)`'s
/// columns, row `y` the family's `y`-th op ascending by rpc, its rpc then its
/// record's fields, and `Fp::MINUS_ONE` in every column of every row after
/// the last op.
///
/// Panics unless `family` has a program table and its ops fit
/// ([`check_fits`], which derivation runs first).
pub fn program_table(image: &ProgramImage, family: FamilyId, height: u32) -> Vec<MultilinearPoly> {
    assert!(
        has_program_table(family),
        "family {family} has no program table"
    );
    let width = lookup_tuple(family).len();
    let rows = height as usize;
    let mut columns = vec![vec![Fp::MINUS_ONE; rows]; width];
    let mut y = 0usize;
    for (rpc, record) in image.rx.iter().flatten().enumerate() {
        if record[0] != family as u64 {
            continue;
        }
        assert!(
            y + 1 < rows,
            "family {family}'s program table of height {height} keeps no -1 row"
        );
        columns[0][y] = Fp::from_u64(rpc as u64);
        for (k, column) in columns.iter_mut().enumerate().skip(1) {
            column[y] =
                Fp::from_canonical(record[k]).expect("a loaded record's field is canonical");
        }
        y += 1;
    }
    columns
        .into_iter()
        .map(|c| MultilinearPoly::new(PolyBacking::Fp(c)))
        .collect()
}

/// An RX family's setup columns at `height`, in `S` order: its program table,
/// then for `RX_CHAL` its binomial table; none for `RX_ROUNDS`.
pub fn setup_columns(image: &ProgramImage, family: FamilyId, height: u32) -> Vec<MultilinearPoly> {
    let mut out = if has_program_table(family) {
        program_table(image, family, height)
    } else {
        Vec::new()
    };
    if family == family::RX_CHAL {
        out.extend(binomial_table(height));
    }
    out
}

// ---------------------------------------------------------------------------
// The binomial table
// ---------------------------------------------------------------------------

/// `C(n, k)`, exact: the table takes it at `n < 128` and `k ≤ 31`, or at
/// `n < 64`, where each partial product `C(n, i)·(n − i)` is below `2^105`.
fn choose(n: u32, k: u32) -> u128 {
    if k > n {
        return 0;
    }
    (0..k).fold(1u128, |c, i| c * (n - i) as u128 / (i + 1) as u128)
}

/// A binomial table entry's key (`docs/spec/rx.md` §4.3):
/// `tag + 4k + 2^8·c + 2^30·j`, the tag 1 for `FAMILY_128` and 2 for
/// `FAMILY_64`. `k` is a position's index, `c` the position and `j` the count
/// of twos through it where it is a two, else 0.
pub fn binomial_key(fam64: bool, k: u32, c: u32, j: u32) -> u64 {
    let tag = if fam64 { bn::TAG_64 } else { bn::TAG_128 };
    tag + bn::KEY_K * k as u64 + bn::KEY_C * c as u64 + bn::KEY_J * j as u64
}

/// The entry `e′` the table holds at `(fam64, k, c, j)`, a position's share
/// of `2^(s+δ−32)·rank` (`docs/spec/rx.md` §2.4, §4.3):
///
/// ```text
/// FAMILY_128   e′ = C(c, k)
/// FAMILY_64    e′ = 2^9·(C(41,10)·C(c, k) + [j ≥ 1]·C(k − 1, j))
/// ```
///
/// Below `2^98.3` and `2^98.8` over the table's ranges, so its pieces
/// ([`binomial_pieces`]) are two words and a third below `2^35`.
pub fn binomial_entry(fam64: bool, k: u32, c: u32, j: u32) -> u128 {
    if !fam64 {
        return choose(c, k);
    }
    let twos = if j >= 1 { choose(k - 1, j) } else { 0 };
    let support = choose(bn::POSITIONS_64, bn::TWOS_64) * choose(c, k);
    (support + twos) << bn::SCALE_64
}

/// `e′`'s pieces `[b0, b1, b2]`: `e′ = b0 + 2^32·b1 + 2^64·b2`, `b0` and
/// `b1` below `2^32`.
pub fn binomial_pieces(e: u128) -> [u64; 3] {
    let word = (1u128 << 32) - 1;
    [
        (e & word) as u64,
        ((e >> 32) & word) as u64,
        (e >> 64) as u64,
    ]
}

/// The binomial table's rows, `(key, b0, b1, b2)` (`docs/spec/rx.md` §4.3):
/// row 0 all zero, the neutral entry no key is, then every entry ascending by
/// key, 3,968 of `FAMILY_128` and 28,864 of `FAMILY_64`,
/// `constants::delegation::rx::binomial::ROWS` in all.
pub fn binomial_rows() -> Vec<[u64; bn::WIDTH]> {
    let mut entries: Vec<[u64; bn::WIDTH]> = Vec::with_capacity(bn::ROWS);
    let mut put = |fam64: bool, k: u32, c: u32, j: u32| {
        let [b0, b1, b2] = binomial_pieces(binomial_entry(fam64, k, c, j));
        entries.push([binomial_key(fam64, k, c, j), b0, b1, b2]);
    };
    for k in 1..=bn::POSITIONS_128 {
        for c in 0..bn::DIM_128 {
            put(false, k, c, 0);
        }
    }
    for k in 1..=bn::POSITIONS_64 {
        for c in 0..bn::DIM_64 {
            for j in 0..=bn::TWOS_64 {
                put(true, k, c, j);
            }
        }
    }
    entries.sort_unstable_by_key(|e| e[0]);
    let mut rows = Vec::with_capacity(bn::ROWS);
    rows.push([0; bn::WIDTH]);
    rows.extend(entries);
    assert_eq!(rows.len(), bn::ROWS, "the binomial table's rows");
    rows
}

/// `RX_BINOMIAL`'s table at `height`, `RX_CHAL`'s setup columns after its
/// program table: [`binomial_rows`] as four columns, `(key, b0, b1, b2)`,
/// zero past them. Panics below `ROWS` rows, which no menu height at or
/// above `RX_CHAL`'s floor is.
pub fn binomial_table(height: u32) -> Vec<MultilinearPoly> {
    let rows = binomial_rows();
    assert!(
        rows.len() <= height as usize,
        "the binomial table's {} rows exceed height {height}",
        rows.len()
    );
    (0..bn::WIDTH)
        .map(|k| {
            let mut column = vec![Fp::ZERO; height as usize];
            for (y, row) in rows.iter().enumerate() {
                column[y] = Fp::from_u64(row[k]);
            }
            MultilinearPoly::new(PolyBacking::Fp(column))
        })
        .collect()
}

// ---------------------------------------------------------------------------
// The masks
// ---------------------------------------------------------------------------

/// One lane slot's bits in an `RX_IO` op's masks, `L_j`
/// (`docs/spec/rx.md` §2.3, §5.2), at `constants::delegation::rx::io`'s
/// positions:
///
/// ```text
/// L_j = acc_j + 2·st_j + 4·pin_j + 8·xr_j + 16·xc_j + 32·ka_j + 64·kb_j
///       + 128·ar_j + 256·ac_j + 512·pout_j + 1024·sq_j
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IoLane {
    /// The slot's RAM lane is accessed, read and written back: a load
    /// without `st`, a store with it.
    pub acc: bool,
    /// The slot's value is stored into its RAM lane.
    pub st: bool,
    /// The slot's value is read from port `s + 8 + j`.
    pub pin: bool,
    /// The slot's value is `X_j`.
    pub xr: bool,
    /// The slot's value is `X_{8+j}`.
    pub xc: bool,
    /// The slot's value is the constant `ka`.
    pub ka: bool,
    /// The slot's value is the constant `kb`.
    pub kb: bool,
    /// `Y_j` is the slot's value.
    pub ar: bool,
    /// `Y_{8+j}` is the slot's value.
    pub ac: bool,
    /// The slot's value is written to port `s + 8 + j`.
    pub pout: bool,
    /// `X_j` is written to port `s + 272 + j`.
    pub sq: bool,
}

impl IoLane {
    /// No bit: a slot the op does not use.
    pub const NONE: IoLane = IoLane {
        acc: false,
        st: false,
        pin: false,
        xr: false,
        xc: false,
        ka: false,
        kb: false,
        ar: false,
        ac: false,
        pout: false,
        sq: false,
    };

    /// A load: the slot's RAM lane read and written back, and nothing else.
    pub const LOAD: IoLane = IoLane {
        acc: true,
        ..IoLane::NONE
    };

    fn flags(&self) -> [(bool, u32); 11] {
        [
            (self.acc, iok::ACC),
            (self.st, iok::ST),
            (self.pin, iok::PIN),
            (self.xr, iok::XR),
            (self.xc, iok::XC),
            (self.ka, iok::KA),
            (self.kb, iok::KB),
            (self.ar, iok::AR),
            (self.ac, iok::AC),
            (self.pout, iok::POUT),
            (self.sq, iok::SQ),
        ]
    }

    /// `L_j`, below `2^LANE_BITS`.
    pub fn bits(&self) -> u64 {
        self.flags()
            .iter()
            .fold(0, |m, &(on, at)| m | (u64::from(on) << at))
    }

    /// The slot `bits` packs, or `None` at or above `2^LANE_BITS`.
    pub fn from_bits(bits: u64) -> Option<IoLane> {
        if bits >> iok::LANE_BITS != 0 {
            return None;
        }
        let on = |at: u32| (bits >> at) & 1 == 1;
        Some(IoLane {
            acc: on(iok::ACC),
            st: on(iok::ST),
            pin: on(iok::PIN),
            xr: on(iok::XR),
            xc: on(iok::XC),
            ka: on(iok::KA),
            kb: on(iok::KB),
            ar: on(iok::AR),
            ac: on(iok::AC),
            pout: on(iok::POUT),
            sq: on(iok::SQ),
        })
    }
}

/// An `RX_IO` op's masks' bits, as its row's columns hold them
/// (`docs/spec/rx.md` §5.2):
///
/// ```text
/// mask_a = rd + 2·fresh + 4·perm + 8·keep + 16·abs + Σ_{j<4} 2^{5+11j}·L_j
/// mask_b = Σ_{j<4} 2^{11j}·L_{4+j}
/// ```
///
/// So `mask_a` is below `2^49` and `mask_b` below `2^44`, and every pair of
/// masks below those is exactly one `IoMask`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IoMask {
    /// The op reads the output state of the op `prev` before it.
    pub rd: bool,
    /// The op reads the transcript's initial state.
    pub fresh: bool,
    /// The op's output state is `P(Y)`, sent to `RX_ROUNDS`.
    pub perm: bool,
    /// The op's output state is `Y`.
    pub keep: bool,
    /// The op's RAM lanes are at `base`, not `base + dp`.
    pub abs: bool,
    /// Lane slots `V_0 … V_7`.
    pub lanes: [IoLane; iok::LANES],
}

impl IoMask {
    /// The frame row's bits, `frame_masks`: lane slots 0 and 1 loaded, the
    /// frame's `PROG` and `COUNT`, `DATA` and `ZERO`, so `mask_a` is
    /// `2^5 + 2^16` and `mask_b` 0.
    pub const FRAME: IoMask = IoMask {
        rd: false,
        fresh: false,
        perm: false,
        keep: false,
        abs: false,
        lanes: [
            IoLane::LOAD,
            IoLane::LOAD,
            IoLane::NONE,
            IoLane::NONE,
            IoLane::NONE,
            IoLane::NONE,
            IoLane::NONE,
            IoLane::NONE,
        ],
    };

    /// Where lane slot `j`'s bits begin, and in which mask: `(false, at)` for
    /// `mask_a`, `(true, at)` for `mask_b`.
    pub fn lane_at(j: usize) -> (bool, u32) {
        assert!(j < iok::LANES, "lane slot {j}");
        if j < iok::LANES_IN_A {
            (false, iok::LANES_A + iok::LANE_BITS * j as u32)
        } else {
            (true, iok::LANE_BITS * (j - iok::LANES_IN_A) as u32)
        }
    }

    /// `(mask_a, mask_b)`.
    pub fn pack(&self) -> (u64, u64) {
        let mut a = (u64::from(self.rd) << iok::RD)
            | (u64::from(self.fresh) << iok::FRESH)
            | (u64::from(self.perm) << iok::PERM)
            | (u64::from(self.keep) << iok::KEEP)
            | (u64::from(self.abs) << iok::ABS);
        let mut b = 0;
        for (j, lane) in self.lanes.iter().enumerate() {
            match IoMask::lane_at(j) {
                (false, at) => a |= lane.bits() << at,
                (true, at) => b |= lane.bits() << at,
            }
        }
        (a, b)
    }

    /// The bits `mask_a` and `mask_b` pack, or `None` where either has a bit
    /// above the packing's.
    pub fn unpack(mask_a: u64, mask_b: u64) -> Option<IoMask> {
        let a_bits = iok::LANES_A + iok::LANE_BITS * iok::LANES_IN_A as u32;
        let b_bits = iok::LANE_BITS * (iok::LANES - iok::LANES_IN_A) as u32;
        if mask_a >> a_bits != 0 || mask_b >> b_bits != 0 {
            return None;
        }
        let on = |at: u32| (mask_a >> at) & 1 == 1;
        let mut lanes = [IoLane::NONE; iok::LANES];
        for (j, lane) in lanes.iter_mut().enumerate() {
            let (in_b, at) = IoMask::lane_at(j);
            let mask = if in_b { mask_b } else { mask_a };
            *lane = IoLane::from_bits((mask >> at) & ((1 << iok::LANE_BITS) - 1))
                .expect("masked to a lane's bits");
        }
        Some(IoMask {
            rd: on(iok::RD),
            fresh: on(iok::FRESH),
            perm: on(iok::PERM),
            keep: on(iok::KEEP),
            abs: on(iok::ABS),
            lanes,
        })
    }
}

/// An `RX_ARITH` op's kind, its mask's one bit at
/// `constants::delegation::rx::arith`'s position (`docs/spec/rx.md` §2.2,
/// §5.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArithKind {
    Const,
    Add,
    Sub,
    Mul,
    MulAdd,
    Inv,
    AssertEq,
    AssertZero,
    Range,
    Split,
    Read,
    In1,
    In2,
    Out1,
    Out2,
}

impl ArithKind {
    /// Every kind, in bit order.
    pub const ALL: [ArithKind; ak::KINDS as usize] = [
        ArithKind::Const,
        ArithKind::Add,
        ArithKind::Sub,
        ArithKind::Mul,
        ArithKind::MulAdd,
        ArithKind::Inv,
        ArithKind::AssertEq,
        ArithKind::AssertZero,
        ArithKind::Range,
        ArithKind::Split,
        ArithKind::Read,
        ArithKind::In1,
        ArithKind::In2,
        ArithKind::Out1,
        ArithKind::Out2,
    ];

    /// The kind's bit in the mask.
    pub fn bit(self) -> u32 {
        match self {
            ArithKind::Const => ak::CONST,
            ArithKind::Add => ak::ADD,
            ArithKind::Sub => ak::SUB,
            ArithKind::Mul => ak::MUL,
            ArithKind::MulAdd => ak::MULADD,
            ArithKind::Inv => ak::INV,
            ArithKind::AssertEq => ak::ASSERT_EQ,
            ArithKind::AssertZero => ak::ASSERT_ZERO,
            ArithKind::Range => ak::RANGE,
            ArithKind::Split => ak::SPLIT,
            ArithKind::Read => ak::READ,
            ArithKind::In1 => ak::IN1,
            ArithKind::In2 => ak::IN2,
            ArithKind::Out1 => ak::OUT1,
            ArithKind::Out2 => ak::OUT2,
        }
    }

    /// The mask of an op of this kind: its one bit.
    pub fn mask(self) -> u64 {
        1 << self.bit()
    }

    /// The kind whose one bit `mask` is, or `None` for a mask that is not one
    /// kind's.
    pub fn from_mask(mask: u64) -> Option<ArithKind> {
        ArithKind::ALL.into_iter().find(|k| k.mask() == mask)
    }

    /// The kind's bit as `RX_ARITH`'s circuit names it (`docs/spec/rx.md`
    /// §5.3).
    pub fn name(self) -> &'static str {
        match self {
            ArithKind::Const => "const",
            ArithKind::Add => "add",
            ArithKind::Sub => "sub",
            ArithKind::Mul => "mul",
            ArithKind::MulAdd => "muladd",
            ArithKind::Inv => "inv",
            ArithKind::AssertEq => "eq",
            ArithKind::AssertZero => "zero",
            ArithKind::Range => "range",
            ArithKind::Split => "split",
            ArithKind::Read => "read",
            ArithKind::In1 => "in1",
            ArithKind::In2 => "in2",
            ArithKind::Out1 => "out1",
            ArithKind::Out2 => "out2",
        }
    }
}

/// An `RX_CHAL` op's kind: one of its mask's first four bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChalKind {
    Table,
    Pick,
    /// A `FAMILY_128` challenge's `CHECK`.
    Check128,
    /// A `FAMILY_64` challenge's `CHECK`.
    Check64,
}

/// An `RX_CHAL` op's mask's bits, as its row's columns hold them
/// (`docs/spec/rx.md` §5.4), at `constants::delegation::rx::chal`'s
/// positions:
///
/// ```text
/// mask = table + 2·pick + 4·k128 + 8·k64 + 16·first + 32·fam64 + Σ_{q<7} 2^{6+q}·bin_q + 2^13·dyn
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChalMask {
    pub table: bool,
    pub pick: bool,
    pub k128: bool,
    pub k64: bool,
    /// A challenge's first `PICK`.
    pub first: bool,
    /// A `PICK` of a `FAMILY_64` challenge.
    pub fam64: bool,
    /// `bin_q`: slot `q` is used.
    pub bin: [bool; ck::SLOTS],
    /// `dyn`: a `CHECK` in the data mode, its coordinate the lane at its
    /// lane slot 2, port `s + 10`, which an earlier `OUT1` writes.
    pub data: bool,
}

impl ChalMask {
    /// The mask.
    pub fn pack(&self) -> u64 {
        let mut m = (u64::from(self.table) << ck::TABLE)
            | (u64::from(self.pick) << ck::PICK)
            | (u64::from(self.k128) << ck::K128)
            | (u64::from(self.k64) << ck::K64)
            | (u64::from(self.first) << ck::FIRST)
            | (u64::from(self.fam64) << ck::FAM64);
        for (q, &on) in self.bin.iter().enumerate() {
            m |= u64::from(on) << (ck::BIN + q as u32);
        }
        m | (u64::from(self.data) << ck::DYN)
    }

    /// The bits `mask` packs, or `None` where it has a bit above them.
    pub fn unpack(mask: u64) -> Option<ChalMask> {
        if mask >> ck::BITS != 0 {
            return None;
        }
        let on = |at: u32| (mask >> at) & 1 == 1;
        let mut bin = [false; ck::SLOTS];
        for (q, b) in bin.iter_mut().enumerate() {
            *b = on(ck::BIN + q as u32);
        }
        Some(ChalMask {
            table: on(ck::TABLE),
            pick: on(ck::PICK),
            k128: on(ck::K128),
            k64: on(ck::K64),
            first: on(ck::FIRST),
            fam64: on(ck::FAM64),
            bin,
            data: on(ck::DYN),
        })
    }

    /// The op's kind, where exactly one of `table`, `pick`, `k128` and `k64`
    /// is set.
    pub fn kind(&self) -> Option<ChalKind> {
        match (self.table, self.pick, self.k128, self.k64) {
            (true, false, false, false) => Some(ChalKind::Table),
            (false, true, false, false) => Some(ChalKind::Pick),
            (false, false, true, false) => Some(ChalKind::Check128),
            (false, false, false, true) => Some(ChalKind::Check64),
            _ => None,
        }
    }

    /// How many slots are used: the length of `bin`'s run of set bits from
    /// slot 0.
    pub fn used(&self) -> usize {
        self.bin.iter().take_while(|&&b| b).count()
    }
}

// ---------------------------------------------------------------------------
// The carries
// ---------------------------------------------------------------------------

/// What an entry of `family`, one of RX's four, carries: its carry type's
/// `LEN` (`docs/spec/rx.md` §7). Panics on any other family.
pub fn carry_len(family: FamilyId) -> usize {
    match family {
        family::RX_IO => IoCarry::LEN,
        family::RX_ARITH => ArithCarry::LEN,
        family::RX_CHAL => ChalCarry::LEN,
        family::RX_ROUNDS => RoundsCarry::LEN,
        other => panic!("family {other} is not RX's"),
    }
}

/// `values[at]` as a boolean the carry holds as 0 or 1.
fn flag(values: &[u64], at: usize) -> bool {
    match values[at] {
        0 => false,
        1 => true,
        v => panic!("a carried flag is 0 or 1, not {v}"),
    }
}

/// `N` values from `values[at..]`.
fn take<const N: usize>(values: &[u64], at: usize) -> [u64; N] {
    values[at..at + N].try_into().expect("N values")
}

/// Panics unless `values` is exactly `len` long.
fn check_len(values: &[u64], len: usize, what: &str) {
    assert_eq!(values.len(), len, "{what} carries {len} values");
}

/// What an `RX_IO` entry carries, [`IoCarry::LEN`] values in this order
/// (`docs/spec/rx.md` §7), each a canonical `Fp`:
///
/// | values | |
/// | --- | --- |
/// | 0 `I` | `i`, the op's index in its call: its stamp is `K·i` |
/// | 1 `RPC` | the op's rpc |
/// | 2 `DP` | the call's data pointer |
/// | 3 `OP` | 1 for an op's entry, 0 for the frame's, which carries nothing else |
/// | 4–19 `X` | `X_0 … X_15`, the state the op reads, zeros where it reads none |
/// | 20–27 `PORTS` | `p_0 … p_7`: `p_j` the lane read at port `s + 8 + j` under `pin_j`, 0 elsewhere |
///
/// The rest of the row is its words', its table row's or computed: a lane
/// slot's value from RAM, `X`, `ka` or `kb`, `Y`, `u = M_E·Y`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IoCarry {
    pub i: u64,
    pub rpc: u64,
    pub dp: u64,
    pub op: bool,
    pub x: [u64; 16],
    pub ports: [u64; iok::LANES],
}

impl IoCarry {
    pub const I: usize = 0;
    pub const RPC: usize = 1;
    pub const DP: usize = 2;
    pub const OP: usize = 3;
    pub const X: usize = 4;
    pub const PORTS: usize = IoCarry::X + 16;
    pub const LEN: usize = IoCarry::PORTS + iok::LANES;

    /// The frame entry's carry: nothing.
    pub const FRAME: IoCarry = IoCarry {
        i: 0,
        rpc: 0,
        dp: 0,
        op: false,
        x: [0; 16],
        ports: [0; iok::LANES],
    };

    /// The values, in order.
    pub fn to_carry(&self) -> [u64; IoCarry::LEN] {
        let mut out = [0; IoCarry::LEN];
        out[IoCarry::I] = self.i;
        out[IoCarry::RPC] = self.rpc;
        out[IoCarry::DP] = self.dp;
        out[IoCarry::OP] = u64::from(self.op);
        out[IoCarry::X..IoCarry::PORTS].copy_from_slice(&self.x);
        out[IoCarry::PORTS..].copy_from_slice(&self.ports);
        out
    }

    /// The carry `values` holds; panics unless it is [`IoCarry::LEN`] long
    /// with `OP` 0 or 1.
    pub fn from_carry(values: &[u64]) -> IoCarry {
        check_len(values, IoCarry::LEN, "an RX_IO entry");
        IoCarry {
            i: values[IoCarry::I],
            rpc: values[IoCarry::RPC],
            dp: values[IoCarry::DP],
            op: flag(values, IoCarry::OP),
            x: take(values, IoCarry::X),
            ports: take(values, IoCarry::PORTS),
        }
    }
}

/// What an `RX_ARITH` entry carries, [`ArithCarry::LEN`] values in this
/// order (`docs/spec/rx.md` §7), each value of `Fp2` its `(c0, c1)`:
///
/// | values | |
/// | --- | --- |
/// | 0 `I`, 1 `RPC`, 2 `DP` | the control, as [`IoCarry`]'s |
/// | 3–4 `A` | `a`, the operand at `s − da` |
/// | 5–6 `B` | `b`, at `s − db + K·idx`: `INV`'s is its value |
/// | 7–8 `C` | `c`, at `s − dc` |
/// | 9–10 `O` | `o`, the value the op defines |
///
/// Every operand is read, an unused one at offset 0 as the op's own value.
/// A port op's lanes are its value's (`IN`) or `a`'s (`OUT`), so it carries
/// them once; `p = a·b`, the bound's halfwords and `idx` are computed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArithCarry {
    pub i: u64,
    pub rpc: u64,
    pub dp: u64,
    pub a: [u64; 2],
    pub b: [u64; 2],
    pub c: [u64; 2],
    pub o: [u64; 2],
}

impl ArithCarry {
    pub const I: usize = 0;
    pub const RPC: usize = 1;
    pub const DP: usize = 2;
    pub const A: usize = 3;
    pub const B: usize = 5;
    pub const C: usize = 7;
    pub const O: usize = 9;
    pub const LEN: usize = 11;

    /// The values, in order.
    pub fn to_carry(&self) -> [u64; ArithCarry::LEN] {
        let mut out = [0; ArithCarry::LEN];
        out[ArithCarry::I] = self.i;
        out[ArithCarry::RPC] = self.rpc;
        out[ArithCarry::DP] = self.dp;
        out[ArithCarry::A..ArithCarry::B].copy_from_slice(&self.a);
        out[ArithCarry::B..ArithCarry::C].copy_from_slice(&self.b);
        out[ArithCarry::C..ArithCarry::O].copy_from_slice(&self.c);
        out[ArithCarry::O..].copy_from_slice(&self.o);
        out
    }

    /// The carry `values` holds; panics unless it is [`ArithCarry::LEN`]
    /// long.
    pub fn from_carry(values: &[u64]) -> ArithCarry {
        check_len(values, ArithCarry::LEN, "an RX_ARITH entry");
        ArithCarry {
            i: values[ArithCarry::I],
            rpc: values[ArithCarry::RPC],
            dp: values[ArithCarry::DP],
            a: take(values, ArithCarry::A),
            b: take(values, ArithCarry::B),
            c: take(values, ArithCarry::C),
            o: take(values, ArithCarry::O),
        }
    }
}

/// A challenge's running sums, eight values in this order: `acc0 acc1 s0 s1
/// s2 sb last j` (`docs/spec/rx.md` §5.4). `ai`, into a `PICK` or a `CHECK`,
/// and `ao`, out of a `PICK`: `acc` the sum `Σ ±m_k·α^{c_k}` so far, `s0 …
/// s2` the sums of the binomial pieces, `sb` the signs at their weights,
/// `last` the last position, `j` the twos.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChalSums {
    pub acc: [u64; 2],
    pub s: [u64; 3],
    pub sb: u64,
    pub last: u64,
    pub j: u64,
}

impl ChalSums {
    pub const LEN: usize = 8;

    /// A first `PICK`'s sums in, as its `first` gates hold them: zero, but
    /// `last`, −1, the position before position 0.
    pub const START: ChalSums = ChalSums {
        acc: [0; 2],
        s: [0; 3],
        sb: 0,
        last: Fp::MINUS_ONE.to_u64(),
        j: 0,
    };

    /// The values, in order.
    pub fn to_values(&self) -> [u64; ChalSums::LEN] {
        [
            self.acc[0],
            self.acc[1],
            self.s[0],
            self.s[1],
            self.s[2],
            self.sb,
            self.last,
            self.j,
        ]
    }

    /// The sums `values` holds; panics unless it is [`ChalSums::LEN`] long.
    pub fn from_values(values: &[u64]) -> ChalSums {
        check_len(values, ChalSums::LEN, "a challenge's sums");
        ChalSums {
            acc: take(values, 0),
            s: take(values, 2),
            sb: values[5],
            last: values[6],
            j: values[7],
        }
    }
}

/// One slot of an `RX_CHAL` row: its position `c_q`, its sign `sg_q` and
/// whether it is a two `t_q`, three values in that order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChalSlot {
    pub c: u64,
    pub sg: bool,
    pub t: bool,
}

/// What an `RX_CHAL` entry carries, [`ChalCarry::LEN`] values in this order
/// (`docs/spec/rx.md` §7):
///
/// | values | |
/// | --- | --- |
/// | 0 `I`, 1 `RPC`, 2 `DP` | the control, as [`IoCarry`]'s |
/// | 3–10 `SUMS` | the sums in, `ai` ([`ChalSums`]): read by a `PICK` but a first and by a `CHECK`, a first `PICK`'s [`ChalSums::START`], a `TABLE`'s zeros |
/// | 11–24 `READS` | `P_q0 P_q1` for `q < 7`: the store's entry each slot reads, at `s − d + K·c_q`; a `TABLE`'s each its own value `v` |
/// | 25–45 `SLOTS` | `c_q sg_q t_q` for `q < 7` ([`ChalSlot`]): a `CHECK`'s `c_0 = 0`, `c_1 = 1`; zeros where a row holds none |
/// | 46–49 `LANES` | `l0 … l3`, a `CHECK`'s stream lanes 0–3, zeros elsewhere |
/// | 50 `K` | `k`, a `CHECK`'s quotient `⌊N/|C_0|⌋`, 0 elsewhere |
/// | 51 `IC` | `ic`, the lane a data `CHECK` reads at its lane slot 2, its coordinate; 0 elsewhere |
///
/// A `PICK`'s `ao`, its binomial pieces, weights and gaps, and a `CHECK`'s
/// `u`, halfwords, digits and carries are computed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChalCarry {
    pub i: u64,
    pub rpc: u64,
    pub dp: u64,
    pub sums: ChalSums,
    pub reads: [[u64; 2]; ck::SLOTS],
    pub slots: [ChalSlot; ck::SLOTS],
    pub lanes: [u64; 4],
    pub k: u64,
    /// A data `CHECK`'s coordinate, the lane its port holds; 0 elsewhere.
    pub ic: u64,
}

impl ChalCarry {
    pub const I: usize = 0;
    pub const RPC: usize = 1;
    pub const DP: usize = 2;
    pub const SUMS: usize = 3;
    pub const READS: usize = ChalCarry::SUMS + ChalSums::LEN;
    pub const SLOTS: usize = ChalCarry::READS + 2 * ck::SLOTS;
    pub const LANES: usize = ChalCarry::SLOTS + 3 * ck::SLOTS;
    pub const K: usize = ChalCarry::LANES + 4;
    pub const IC: usize = ChalCarry::K + 1;
    pub const LEN: usize = ChalCarry::IC + 1;

    /// The values, in order.
    pub fn to_carry(&self) -> [u64; ChalCarry::LEN] {
        let mut out = [0; ChalCarry::LEN];
        out[ChalCarry::I] = self.i;
        out[ChalCarry::RPC] = self.rpc;
        out[ChalCarry::DP] = self.dp;
        out[ChalCarry::SUMS..ChalCarry::READS].copy_from_slice(&self.sums.to_values());
        for (q, read) in self.reads.iter().enumerate() {
            out[ChalCarry::READS + 2 * q..][..2].copy_from_slice(read);
        }
        for (q, slot) in self.slots.iter().enumerate() {
            out[ChalCarry::SLOTS + 3 * q..][..3].copy_from_slice(&[
                slot.c,
                u64::from(slot.sg),
                u64::from(slot.t),
            ]);
        }
        out[ChalCarry::LANES..ChalCarry::K].copy_from_slice(&self.lanes);
        out[ChalCarry::K] = self.k;
        out[ChalCarry::IC] = self.ic;
        out
    }

    /// The carry `values` holds; panics unless it is [`ChalCarry::LEN`] long
    /// with every sign and two 0 or 1.
    pub fn from_carry(values: &[u64]) -> ChalCarry {
        check_len(values, ChalCarry::LEN, "an RX_CHAL entry");
        let mut reads = [[0; 2]; ck::SLOTS];
        let mut slots = [ChalSlot::default(); ck::SLOTS];
        for q in 0..ck::SLOTS {
            reads[q] = take(values, ChalCarry::READS + 2 * q);
            let at = ChalCarry::SLOTS + 3 * q;
            slots[q] = ChalSlot {
                c: values[at],
                sg: flag(values, at + 1),
                t: flag(values, at + 2),
            };
        }
        ChalCarry {
            i: values[ChalCarry::I],
            rpc: values[ChalCarry::RPC],
            dp: values[ChalCarry::DP],
            sums: ChalSums::from_values(&values[ChalCarry::SUMS..ChalCarry::READS]),
            reads,
            slots,
            lanes: take(values, ChalCarry::LANES),
            k: values[ChalCarry::K],
            ic: values[ChalCarry::IC],
        }
    }
}

/// What an `RX_ROUNDS` entry carries, [`RoundsCarry::LEN`] values in this
/// order (`docs/spec/rx.md` §5.5, §7):
///
/// | values | |
/// | --- | --- |
/// | 0 `I` | the permuting op's index in its call: row `k`'s stamp is `K·i + 16(k + 1)` |
/// | 1 `NARROW` | 1 for a `CHECK`'s permutation, whose row 14 writes pairs 0 and 1 alone, 0 for an `RX_IO` op's |
/// | 2–17 `U` | `u_0 … u_15`, the permutation's input |
///
/// Every round state and output is computed from `u`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RoundsCarry {
    pub i: u64,
    pub narrow: bool,
    pub u: [u64; 16],
}

impl RoundsCarry {
    pub const I: usize = 0;
    pub const NARROW: usize = 1;
    pub const U: usize = 2;
    pub const LEN: usize = RoundsCarry::U + 16;

    /// The values, in order.
    pub fn to_carry(&self) -> [u64; RoundsCarry::LEN] {
        let mut out = [0; RoundsCarry::LEN];
        out[RoundsCarry::I] = self.i;
        out[RoundsCarry::NARROW] = u64::from(self.narrow);
        out[RoundsCarry::U..].copy_from_slice(&self.u);
        out
    }

    /// The carry `values` holds; panics unless it is [`RoundsCarry::LEN`]
    /// long with `NARROW` 0 or 1.
    pub fn from_carry(values: &[u64]) -> RoundsCarry {
        check_len(values, RoundsCarry::LEN, "an RX_ROUNDS entry");
        RoundsCarry {
            i: values[RoundsCarry::I],
            narrow: flag(values, RoundsCarry::NARROW),
            u: take(values, RoundsCarry::U),
        }
    }
}
