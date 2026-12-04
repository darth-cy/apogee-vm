//! RX, the recursion coprocessor, the guest's half (`docs/spec/rx.md`): its
//! programs, written at compile time as records by this module's `const`
//! encoders and placed in the ELF section `.apogee.rx` by
//! [`rx_programs!`](crate::rx_programs), and [`rx_run`], the call that runs
//! ops of them over a data pointer.
//!
//! # A program, in one paragraph
//!
//! A program is straight-line, op `t` at stamp `K·t` ([`stamp`]). An op names
//! what it reads by a distance back to an earlier op of its program, `K`
//! times the ops between ([`back`]); a port op names its port, an `RX_IO`
//! op's lane slot or squeezed lane or a `TABLE`'s or `CHECK`'s lane slot
//! ([`lane`], [`squeezed`]), by the offset in `Fp` from its own stamp
//! ([`offset`]), back or forward. The records go in the section in order, the
//! programs concatenated, so op `t` of program `k` is rpc
//! [`first_rpc`]`(programs, k) + t`, and a call runs `count` consecutive rpcs
//! from its frame's first. Derivation holds each program to rx.md §3.3's
//! forms and pairings (`program::rx_check`): the encoders here build a record
//! of every form, and derivation names the rule a program breaks.
//!
//! RX serves a verifier's fixed-shape work, a node program's
//! (`docs/spec/recursion.md` §2), whose image the verifier compiler emits.
//! `guests/rx-chain` and `guests/rx-ops` declare it from Rust to prove its
//! four families end to end.

use constants::delegation::rx::{
    arith as ak, binomial as bn, chal as ck, io as iok, COUNT, DATA, FRAME, K, LANE, MAX_OPS, PROG,
    RECORD, SECTION, SQUEEZE, ZERO,
};
use constants::family;

/// An op's record: its family, `RX_IO` 29, `RX_ARITH` 30 or `RX_CHAL` 31,
/// then its fields in its program table's order, each a canonical `Fp`, the
/// unused ones 0 (`docs/spec/rx.md` §3.1, §3.2).
pub type Record = [u64; RECORD];

/// `p = 2^64 − 59`: every field of a record is below it.
const P: u64 = field::A64_C5;

/// The section [`rx_programs!`](crate::rx_programs) names, which must be
/// `constants::delegation::rx::SECTION`, the loader's: an attribute takes only
/// a literal.
const _: () = {
    let (a, b) = (SECTION.as_bytes(), b".apogee.rx");
    assert!(a.len() == b.len());
    let mut i = 0;
    while i < a.len() {
        assert!(a[i] == b[i]);
        i += 1;
    }
};

// ---------------------------------------------------------------------------
// Stamps, distances and ports
// ---------------------------------------------------------------------------

/// `a − b` in `Fp`, for `a` and `b` below `p`.
pub const fn fp_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        P - (b - a)
    }
}

/// Op `t`'s stamp, `K·t`.
pub const fn stamp(t: usize) -> u64 {
    K as u64 * t as u64
}

/// The distance from op `t` back to op `of`, `K·(t − of)`: an operand's
/// `da`, `db` or `dc`, a store read's `d`, an `rd`'s `prev`; 0 for `of = t`,
/// where an unused operand is read.
pub const fn back(t: usize, of: usize) -> u64 {
    assert!(of <= t, "rx::back: a distance names an earlier op");
    stamp(t - of)
}

/// Op `op`'s lane slot `j`, a port: `K·op + LANE + j`. An `RX_IO` op has
/// eight, a `TABLE` or a `CHECK` two, a data `CHECK` three (its coordinate at
/// slot 2).
pub const fn lane(op: usize, j: usize) -> u64 {
    stamp(op) + LANE + j as u64
}

/// `RX_IO` op `op`'s squeezed lane `j`, a port: `K·op + SQUEEZE + j`.
pub const fn squeezed(op: usize, j: usize) -> u64 {
    stamp(op) + SQUEEZE + j as u64
}

/// A port op's `k0` at op `t` for the port at timestamp `at`: `K·t − at` in
/// `Fp`, so that its port `s − k0` is `at`, an earlier op's or a later one's.
pub const fn offset(t: usize, at: u64) -> u64 {
    fp_sub(stamp(t), at)
}

// ---------------------------------------------------------------------------
// RX_IO
// ---------------------------------------------------------------------------

/// One lane slot's bits in an `RX_IO` op, `L_j` (`docs/spec/rx.md` §2.3,
/// §5.2): where the slot's value `V_j` comes from, and where it goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lane(u64);

impl Lane {
    /// No source and nowhere to go.
    pub const NONE: Lane = Lane(0);

    /// `acc`: the RAM lane at `addr + 8j`, its two words read and written
    /// back; the value where no other source is named, a load.
    pub const fn load(self) -> Lane {
        self.with(iok::ACC)
    }

    /// `acc` and `st`: the value, from another source, stored into the RAM
    /// lane at `addr + 8j`.
    pub const fn store(self) -> Lane {
        self.with(iok::ACC).with(iok::ST)
    }

    /// `pin`: the value read from the port `s + 8 + j`.
    pub const fn pin(self) -> Lane {
        self.with(iok::PIN)
    }

    /// `xr`: the value `X_j`.
    pub const fn xr(self) -> Lane {
        self.with(iok::XR)
    }

    /// `xc`: the value `X_{8+j}`.
    pub const fn xc(self) -> Lane {
        self.with(iok::XC)
    }

    /// `ka_j`: the value the op's `ka`.
    pub const fn ka(self) -> Lane {
        self.with(iok::KA)
    }

    /// `kb_j`: the value the op's `kb`.
    pub const fn kb(self) -> Lane {
        self.with(iok::KB)
    }

    /// `ar`: `Y_j` is the value.
    pub const fn ar(self) -> Lane {
        self.with(iok::AR)
    }

    /// `ac`: `Y_{8+j}` is the value.
    pub const fn ac(self) -> Lane {
        self.with(iok::AC)
    }

    /// `pout`: the value written to the port `s + 8 + j`.
    pub const fn pout(self) -> Lane {
        self.with(iok::POUT)
    }

    /// `sq`: `X_j` written to the port `s + 272 + j`.
    pub const fn sq(self) -> Lane {
        self.with(iok::SQ)
    }

    /// `L_j`.
    pub const fn bits(self) -> u64 {
        self.0
    }

    const fn with(self, bit: u32) -> Lane {
        Lane(self.0 | 1 << bit)
    }
}

/// An `RX_IO` op (`docs/spec/rx.md` §2.3): the state `X` it reads, its eight
/// lane slots, its output, and its fields. [`Io::NONE`] reads no state, has
/// no slot and outputs nothing; an op is it with what it does set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Io {
    /// `X` is the transcript's initial state.
    pub fresh: bool,
    /// `X` is the output state of the op `prev` names, [`back`] to it.
    pub rd: bool,
    /// The output is `P(Y)`, sent to `RX_ROUNDS`.
    pub perm: bool,
    /// The output is `Y`.
    pub keep: bool,
    /// The RAM lanes are at `base`, not `base + dp`.
    pub abs: bool,
    pub lanes: [Lane; iok::LANES],
    /// The RAM lanes' address less `dp`, lane slot `j`'s at `+ 8j`.
    pub base: u64,
    pub prev: u64,
    /// The constants a slot takes under `ka_j` and `kb_j`.
    pub ka: u64,
    pub kb: u64,
}

impl Io {
    pub const NONE: Io = Io {
        fresh: false,
        rd: false,
        perm: false,
        keep: false,
        abs: false,
        lanes: [Lane::NONE; iok::LANES],
        base: 0,
        prev: 0,
        ka: 0,
        kb: 0,
    };

    /// The op's record, `(mask_a, mask_b, base, prev, ka, kb)`:
    ///
    /// ```text
    /// mask_a = rd + 2·fresh + 4·perm + 8·keep + 16·abs + Σ_{j<4} 2^{5+11j}·L_j
    /// mask_b = Σ_{j<4} 2^{11j}·L_{4+j}
    /// ```
    pub const fn record(&self) -> Record {
        let mut a = (self.rd as u64) << iok::RD
            | (self.fresh as u64) << iok::FRESH
            | (self.perm as u64) << iok::PERM
            | (self.keep as u64) << iok::KEEP
            | (self.abs as u64) << iok::ABS;
        let mut b = 0;
        let mut j = 0;
        while j < iok::LANES {
            let bits = self.lanes[j].0;
            if j < iok::LANES_IN_A {
                a |= bits << (iok::LANES_A + iok::LANE_BITS * j as u32);
            } else {
                b |= bits << (iok::LANE_BITS * (j - iok::LANES_IN_A) as u32);
            }
            j += 1;
        }
        [
            family::RX_IO as u64,
            a,
            b,
            self.base,
            self.prev,
            self.ka,
            self.kb,
        ]
    }
}

// ---------------------------------------------------------------------------
// RX_ARITH
// ---------------------------------------------------------------------------

/// An `RX_ARITH` op of `kind` (`constants::delegation::rx::arith`): its
/// operands' distances and its constants (`docs/spec/rx.md` §2.2). Each op
/// below is one, its unused operands at distance 0.
pub const fn arith(kind: u32, da: u64, db: u64, dc: u64, k0: u64, k1: u64) -> Record {
    assert!(kind < ak::KINDS, "rx::arith: a kind");
    [family::RX_ARITH as u64, 1 << kind, da, db, dc, k0, k1]
}

/// `CONST`: the value `(c0, c1)`, each below `p`.
pub const fn konst(c0: u64, c1: u64) -> Record {
    arith(ak::CONST, 0, 0, 0, c0, c1)
}

/// `ADD` at op `t`: op `a`'s value plus op `b`'s.
pub const fn add(t: usize, a: usize, b: usize) -> Record {
    arith(ak::ADD, back(t, a), back(t, b), 0, 0, 0)
}

/// `SUB` at op `t`: op `a`'s value less op `b`'s.
pub const fn sub(t: usize, a: usize, b: usize) -> Record {
    arith(ak::SUB, back(t, a), back(t, b), 0, 0, 0)
}

/// `MUL` at op `t`: op `a`'s value times op `b`'s.
pub const fn mul(t: usize, a: usize, b: usize) -> Record {
    arith(ak::MUL, back(t, a), back(t, b), 0, 0, 0)
}

/// `MULADD` at op `t`: `a·b + c`, the values of ops `a`, `b` and `c`.
pub const fn muladd(t: usize, a: usize, b: usize, c: usize) -> Record {
    arith(ak::MULADD, back(t, a), back(t, b), back(t, c), 0, 0)
}

/// `INV` at op `t`: `1/a`, advised and held by `a·o = 1`, so op `a`'s value
/// is owed nonzero. Its `b` is read at offset 0: it is `o`.
pub const fn inv(t: usize, a: usize) -> Record {
    arith(ak::INV, back(t, a), 0, 0, 0, 0)
}

/// `ASSERT_EQ` at op `t`: op `a`'s value, held equal to op `b`'s.
pub const fn assert_equal(t: usize, a: usize, b: usize) -> Record {
    arith(ak::ASSERT_EQ, back(t, a), back(t, b), 0, 0, 0)
}

/// `ASSERT_ZERO` at op `t`: op `a`'s value, held 0.
pub const fn assert_zero(t: usize, a: usize) -> Record {
    arith(ak::ASSERT_ZERO, back(t, a), 0, 0, 0, 0)
}

/// `RANGE` at op `t`: op `a`'s value, held a base value below `2^s`,
/// `16 ≤ s ≤ 32`.
pub const fn range(t: usize, a: usize, s: u32) -> Record {
    assert!(16 <= s && s <= 32, "rx::range: 16 ≤ s ≤ 32");
    arith(ak::RANGE, back(t, a), 0, 0, 0, 1 << (32 - s))
}

/// `SPLIT` at op `t`: `⌊a/2^s⌋` of op `a`'s value, a base value, advised;
/// `a − 2^s·o` is held in `[0, 2^s)`, `16 ≤ s ≤ 32`. The value is the high
/// part only once a later op bounds it below `2^(63−s)`
/// (`docs/spec/rx.md` §2.2).
pub const fn split(t: usize, a: usize, s: u32) -> Record {
    assert!(16 <= s && s <= 32, "rx::split: 16 ≤ s ≤ 32");
    arith(ak::SPLIT, back(t, a), 0, 0, 1 << s, 1 << (32 - s))
}

/// `READ` at op `t`: value `idx` of the `len` consecutive ops from op
/// `block`, `idx` op `idx`'s value, a base value owed below `len ≤ 2^16`.
pub const fn read(t: usize, idx: usize, block: usize, len: u64) -> Record {
    assert!(1 <= len && len <= 1 << 16, "rx::read: 1 ≤ len ≤ 2^16");
    arith(ak::READ, back(t, idx), back(t, block), 0, len, 0)
}

/// `IN1` at op `t`: `(q, 0)`, `q` the lane at the port `at`.
pub const fn in1(t: usize, at: u64) -> Record {
    arith(ak::IN1, 0, 0, 0, offset(t, at), 0)
}

/// `IN2` at op `t`: `(q, q′)`, the lanes at the ports `at` and `at + 1`.
pub const fn in2(t: usize, at: u64) -> Record {
    arith(ak::IN2, 0, 0, 0, offset(t, at), 0)
}

/// `OUT1` at op `t`: op `a`'s value, a base value, its `c0` to the port
/// `at`.
pub const fn out1(t: usize, a: usize, at: u64) -> Record {
    arith(ak::OUT1, back(t, a), 0, 0, offset(t, at), 0)
}

/// `OUT2` at op `t`: op `a`'s value, its `c0` to the port `at` and its `c1`
/// to `at + 1`.
pub const fn out2(t: usize, a: usize, at: u64) -> Record {
    arith(ak::OUT2, back(t, a), 0, 0, offset(t, at), 0)
}

// ---------------------------------------------------------------------------
// RX_CHAL
// ---------------------------------------------------------------------------

/// A `TABLE`: the entry of the call's challenge store that the lanes at its
/// ports `s + 8` and `s + 9` make, an `OUT2`'s (`docs/spec/rx.md` §2.4).
pub const fn table() -> Record {
    [family::RX_CHAL as u64, 1 << ck::TABLE, 0, 0, 0, 0, 0]
}

/// A challenge's positions `P`: 41 for `FAMILY_64`, 31 for `FAMILY_128`.
pub const fn positions(fam64: bool) -> usize {
    (if fam64 {
        bn::POSITIONS_64
    } else {
        bn::POSITIONS_128
    }) as usize
}

/// The power block a challenge's `PICK`s read, `α^0 … α^{dim−1}`: 64 or
/// 128 consecutive `TABLE` entries. A `FAMILY_64` challenge may read the
/// first 64 of a `FAMILY_128` one's block at the same base.
pub const fn dim(fam64: bool) -> usize {
    (if fam64 { bn::DIM_64 } else { bn::DIM_128 }) as usize
}

/// A challenge's `PICK`s, `⌈P/7⌉`: 6 or 5.
pub const fn picks(fam64: bool) -> usize {
    positions(fam64).div_ceil(ck::SLOTS)
}

/// The `r`-th `PICK` at op `t` of a challenge of `fam64`'s family, over the
/// power block whose first `TABLE` is op `block` (`docs/spec/rx.md` §3.3,
/// rule 3): `kb = 7r`, `w = 2^kb`, `min(7, P − kb)` slots used, the first
/// marked `first`.
pub const fn pick(t: usize, block: usize, fam64: bool, r: usize) -> Record {
    let p = positions(fam64);
    let kb = ck::SLOTS * r;
    assert!(kb < p, "rx::pick: a PICK past its challenge's positions");
    let used = if p - kb < ck::SLOTS {
        p - kb
    } else {
        ck::SLOTS
    };
    let mut mask = 1 << ck::PICK | (fam64 as u64) << ck::FAM64 | ((r == 0) as u64) << ck::FIRST;
    let mut q = 0;
    while q < used {
        mask |= 1 << (ck::BIN + q as u32);
        q += 1;
    }
    [
        family::RX_CHAL as u64,
        mask,
        back(t, block),
        kb as u64,
        1 << kb,
        0,
        0,
    ]
}

/// The `CHECK` at op `t` ending a challenge of `fam64`'s family: coordinate
/// `i` of the fold whose root and nonce are the two `TABLE` entries from op
/// `root`. It sends `c(α)` to its ports `s + 8` and `s + 9`.
pub const fn check(t: usize, root: usize, fam64: bool, i: u64) -> Record {
    let kind = if fam64 { ck::K64 } else { ck::K128 };
    [family::RX_CHAL as u64, 1 << kind, back(t, root), 0, 0, i, 0]
}

/// [`check`] in the data mode (`docs/spec/rx.md` §5.4): its coordinate the
/// lane at its lane slot 2, [`lane`]`(t, 2)`, which exactly one earlier
/// `OUT1` writes before the challenge's first `PICK`; its `i` 0.
pub const fn check_at(t: usize, root: usize, fam64: bool) -> Record {
    let kind = if fam64 { ck::K64 } else { ck::K128 };
    let mask = 1 << kind | 1 << ck::DYN;
    [family::RX_CHAL as u64, mask, back(t, root), 0, 0, 0, 0]
}

// ---------------------------------------------------------------------------
// Programs and the section
// ---------------------------------------------------------------------------

/// A program of `N` ops under construction, at compile time: ops pushed in
/// order, each [`Program::push`] returning the op's index, which later ops
/// name it by.
#[derive(Clone, Copy, Debug)]
pub struct Program<const N: usize> {
    ops: [Record; N],
    len: usize,
}

impl<const N: usize> Default for Program<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> Program<N> {
    pub const fn new() -> Self {
        Program {
            ops: [[0; RECORD]; N],
            len: 0,
        }
    }

    /// The next op's index.
    pub const fn next(&self) -> usize {
        self.len
    }

    /// Append `op`, returning its index.
    pub const fn push(&mut self, op: Record) -> usize {
        assert!(self.len < N, "rx::Program: more ops than N");
        self.ops[self.len] = op;
        self.len += 1;
        self.len - 1
    }

    // Each op of the module's encoders at the next index, its operands named
    // by their ops' indices. Each returns its own index.

    pub const fn io(&mut self, op: Io) -> usize {
        self.push(op.record())
    }

    pub const fn konst(&mut self, c0: u64, c1: u64) -> usize {
        self.push(konst(c0, c1))
    }

    pub const fn add(&mut self, a: usize, b: usize) -> usize {
        self.push(add(self.len, a, b))
    }

    pub const fn sub(&mut self, a: usize, b: usize) -> usize {
        self.push(sub(self.len, a, b))
    }

    pub const fn mul(&mut self, a: usize, b: usize) -> usize {
        self.push(mul(self.len, a, b))
    }

    pub const fn muladd(&mut self, a: usize, b: usize, c: usize) -> usize {
        self.push(muladd(self.len, a, b, c))
    }

    pub const fn inv(&mut self, a: usize) -> usize {
        self.push(inv(self.len, a))
    }

    pub const fn assert_equal(&mut self, a: usize, b: usize) -> usize {
        self.push(assert_equal(self.len, a, b))
    }

    pub const fn assert_zero(&mut self, a: usize) -> usize {
        self.push(assert_zero(self.len, a))
    }

    pub const fn range(&mut self, a: usize, s: u32) -> usize {
        self.push(range(self.len, a, s))
    }

    pub const fn split(&mut self, a: usize, s: u32) -> usize {
        self.push(split(self.len, a, s))
    }

    pub const fn read(&mut self, idx: usize, block: usize, len: u64) -> usize {
        self.push(read(self.len, idx, block, len))
    }

    pub const fn in1(&mut self, at: u64) -> usize {
        self.push(in1(self.len, at))
    }

    pub const fn in2(&mut self, at: u64) -> usize {
        self.push(in2(self.len, at))
    }

    pub const fn out1(&mut self, a: usize, at: u64) -> usize {
        self.push(out1(self.len, a, at))
    }

    pub const fn out2(&mut self, a: usize, at: u64) -> usize {
        self.push(out2(self.len, a, at))
    }

    /// The values of the `n` ops from op `first` on as `n` consecutive
    /// `TABLE` entries: an `OUT2` each to its `TABLE`'s ports, then the
    /// `TABLE`s. Returns the first `TABLE`'s index.
    pub const fn entries(&mut self, first: usize, n: usize) -> usize {
        let tables = self.len + n;
        let mut k = 0;
        while k < n {
            self.out2(first + k, lane(tables + k, 0));
            k += 1;
        }
        let mut k = 0;
        while k < n {
            self.push(table());
            k += 1;
        }
        tables
    }

    /// A challenge of `fam64`'s family: its [`picks`] `PICK`s over the power
    /// block from op `block`, its `CHECK` at coordinate `i` over the root and
    /// nonce `TABLE`s from op `root`, then an `IN2` taking `c(α)` from the
    /// `CHECK`'s ports. Returns the `IN2`'s index, whose value is `c(α)`.
    pub const fn challenge(&mut self, fam64: bool, block: usize, root: usize, i: u64) -> usize {
        let mut r = 0;
        while r < picks(fam64) {
            self.push(pick(self.len, block, fam64, r));
            r += 1;
        }
        let c = self.push(check(self.len, root, fam64, i));
        self.in2(lane(c, 0))
    }

    /// [`Program::challenge`] at the coordinate op `coordinate`'s value, a
    /// base value the program computed: an `OUT1` of it to the `CHECK`'s
    /// lane slot 2, then the [`picks`] `PICK`s and the data `CHECK`
    /// ([`check_at`]), then the `IN2` of `c(α)`. Returns the `IN2`'s index.
    pub const fn challenge_at(
        &mut self,
        fam64: bool,
        block: usize,
        root: usize,
        coordinate: usize,
    ) -> usize {
        let c = self.len + 1 + picks(fam64);
        self.out1(coordinate, lane(c, ck::COORDINATE as usize));
        let mut r = 0;
        while r < picks(fam64) {
            self.push(pick(self.len, block, fam64, r));
            r += 1;
        }
        let c = self.push(check_at(self.len, root, fam64));
        self.in2(lane(c, 0))
    }

    /// The program, all `N` ops pushed.
    pub const fn finish(self) -> [Record; N] {
        assert!(self.len == N, "rx::Program: fewer ops than N");
        self.ops
    }
}

/// The bytes of the section holding `programs`: `4` for the count, and per
/// program `4` and its records' `56` each (`docs/spec/rx.md` §3.1).
pub const fn section_len(programs: &[&[Record]]) -> usize {
    let mut n = 4;
    let mut k = 0;
    while k < programs.len() {
        n += 4 + 8 * RECORD * programs[k].len();
        k += 1;
    }
    n
}

/// The section `.apogee.rx` holding `programs`, in order (`docs/spec/rx.md`
/// §3.1): `u32 m`, then each program's `u32 n` and its `n` records, `7 ×
/// u64` each, little-endian. `N` is [`section_len`]`(programs)`. Fails to
/// compile on a record the loader refuses: a family not one of the three, a
/// field at or above `p`, or a nonzero seventh `u64` in an `RX_CHAL` record.
pub const fn section<const N: usize>(programs: &[&[Record]]) -> [u8; N] {
    assert!(N == section_len(programs), "rx::section: N is section_len");
    let mut out = [0u8; N];
    let mut at = put(&mut out, 0, programs.len() as u64, 4);
    let mut k = 0;
    while k < programs.len() {
        let program = programs[k];
        at = put(&mut out, at, program.len() as u64, 4);
        let mut t = 0;
        while t < program.len() {
            let record = program[t];
            let f = record[0];
            assert!(
                f == family::RX_IO as u64
                    || f == family::RX_ARITH as u64
                    || f == family::RX_CHAL as u64,
                "rx::section: a record's family is RX_IO, RX_ARITH or RX_CHAL"
            );
            assert!(
                f != family::RX_CHAL as u64 || record[RECORD - 1] == 0,
                "rx::section: an RX_CHAL record's seventh u64 is 0"
            );
            let mut i = 0;
            while i < RECORD {
                assert!(record[i] < P, "rx::section: a field is below p");
                at = put(&mut out, at, record[i], 8);
                i += 1;
            }
            t += 1;
        }
        k += 1;
    }
    out
}

/// The rpc of program `k`'s op 0: the ops of the programs before it.
pub const fn first_rpc(programs: &[&[Record]], k: usize) -> u32 {
    let mut rpc = 0;
    let mut i = 0;
    while i < k {
        rpc += programs[i].len();
        i += 1;
    }
    rpc as u32
}

/// `v`'s low `bytes` bytes at `out[at..]`, little-endian; returns the index
/// past them.
const fn put<const N: usize>(out: &mut [u8; N], at: usize, v: u64, bytes: usize) -> usize {
    let mut i = 0;
    while i < bytes {
        out[at + i] = (v >> (8 * i)) as u8;
        i += 1;
    }
    at + bytes
}

/// Puts the programs, each a `const` array of [`rx::Record`](crate::rx::Record)s,
/// in the section `.apogee.rx`, in order: program `k`'s op `t` is rpc
/// [`rx::first_rpc`](crate::rx::first_rpc)`(programs, k) + t`
/// (`docs/spec/rx.md` §3.1). An image holds one such section, so a guest
/// names all its programs here, once. `apogee.ld` keeps it, though nothing
/// references it, in no segment: no op word is in RAM.
///
/// A guest that puts programs here and makes no [`rx_run`](crate::rx::rx_run)
/// call has no `RX_RUN` declaration, and the loader refuses its image
/// (`UndeclaredRx`).
#[macro_export]
macro_rules! rx_programs {
    ($($program:expr),+ $(,)?) => {
        #[used]
        #[link_section = ".apogee.rx"]
        static APOGEE_RX_PROGRAMS: [u8; $crate::rx::section_len(&[$(&$program),+])] =
            $crate::rx::section(&[$(&$program),+]);
    };
}

// ---------------------------------------------------------------------------
// The call
// ---------------------------------------------------------------------------

// The declaration record, as the other shims' (`crate`'s delegation shims):
// in a section of its own, kept by `rx_run` reading the number out of it.
#[link_section = ".apogee.delegations.rx_run"]
static RX_RUN: u32 = constants::ecall::RX_RUN;

/// `RX_RUN`'s frame, word for word `constants::delegation::rx`'s: the first
/// op's rpc, the op count, the data pointer, and 0. The call reads it and
/// writes it back unchanged, at the call's one timestamp, so it is four words
/// no op of the call may touch, below the advice region: on the stack, or in
/// `.data` or `.bss`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    prog: u32,
    count: u32,
    data: u32,
    zero: u32,
}

const _: () = {
    assert!(core::mem::offset_of!(Frame, prog) == 4 * PROG);
    assert!(core::mem::offset_of!(Frame, count) == 4 * COUNT);
    assert!(core::mem::offset_of!(Frame, data) == 4 * DATA);
    assert!(core::mem::offset_of!(Frame, zero) == 4 * ZERO);
    assert!(core::mem::size_of::<Frame>() == 4 * FRAME);
};

impl Frame {
    /// The call running ops `prog … prog + count − 1` over the data pointer
    /// `data`. Panics unless `count < 2^20`.
    pub fn new(prog: u32, count: u32, data: *mut u8) -> Frame {
        assert!(count < MAX_OPS, "rx::Frame: fewer than 2^20 ops a call");
        Frame {
            prog,
            count,
            data: data as usize as u32,
            zero: 0,
        }
    }
}

/// The call `frame` names: its ops run in order over its data pointer
/// (`docs/spec/rx.md` §2, §4.1), each `RX_IO` op loading and storing the RAM
/// lanes it names at `dp + base`, or at `base` under `abs`. What the call
/// stores is in RAM when it returns, and it writes nothing into its frame.
///
/// # Safety
///
/// Every lane an op accesses is valid for reads, and where the op stores it
/// for writes, and no reference the caller holds overlaps a lane an op stores.
/// The call refuses, and the execution fails, where the caller owes otherwise
/// what rx.md §4.1 lists: the ops in the image's programs, each read written
/// by an earlier op of the call and each port and state written read once,
/// `INV` of a nonzero value, every bound and `ASSERT` held, every challenge's
/// coordinate accepting its nonce, every lane word-aligned and, where loaded,
/// below `p`, and no RAM word, the frame's included, accessed twice.
pub unsafe fn rx_run(frame: &mut Frame) {
    // SAFETY: the frame is 4 words, 4-aligned, the call's whole frame; every
    // lane the call accesses is the caller's to give, as above.
    unsafe { crate::delegate(&RX_RUN, (frame as *mut Frame).cast()) }
}
