//! The native back end, `docs/spec/recursion.md` §6.2: a program evaluated
//! on values.
//!
//! [`Native`] implements the [`Builder`] over `Fp2` itself. It reads the
//! advice from a [`Tape`] at the call's `dp` and keeps the RAM below the
//! advice that programs store into, and it fails at the first false
//! assertion with the class the program named, the class of the native step
//! it mirrors ([`Fail`]). What an RX call could not prove fails here too, as
//! `VerifyError::Malformed`: a lane at or above `p`, a lane past the advice
//! or at no word's address, a non-base value where a lane must be one, and a
//! word a call touches twice (rx.md §2.5, §4.1). A program's own mistakes,
//! which no advice can cause (a bound past RX's, a family RX does not draw,
//! positions no duplex reaches), are panics.
//!
//! [`Native::call`] runs one call: it names the program, points `dp`, and
//! keeps the call's stores only if every assertion held. The node's run,
//! [`run`], is §4's steps over such calls (`crate::node::run`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::ring::powers;
use pcs_verify::sample::{Family, Shell, Stream, CHALLENGE_DOMAIN};
use transcript::{poseidon2_permute, Tag, PROTOCOL_ID, RATE, WIDTH};
use verifier_core::VerifyError;

use crate::builder::{reachable, At, Builder, Class, Lane, Saved, LANE_BYTES};

pub use crate::node::run::{
    failure, run, run_in, run_join_watched, run_watched, verdict, Call, Item, LeafBatch, Refusal,
    Run, Watch,
};

/// A lane is at or above `p`: no load reads it (rx.md §4.1).
const NONCANONICAL: VerifyError = VerifyError::Malformed("a lane at or above p");
/// A lane lies past the advice's bytes.
const PAST_ADVICE: VerifyError = VerifyError::Malformed("a lane past the advice");
/// A lane's address is not a word's, or its lane passes `2^32`.
const ADDRESS: VerifyError = VerifyError::Malformed("a lane at no word's address");
/// A value a lane is made of, absorbed, restored or stored, is not a base
/// value.
const NOT_BASE: VerifyError = VerifyError::Malformed("a lane that is not a base value");
/// A call touches a word of RAM twice (rx.md §2.5).
const TOUCHED_TWICE: VerifyError = VerifyError::Malformed("a call touches a word twice");

/// What a call reads (`docs/spec/recursion.md` §2.4): the advice's bytes as
/// they lie from [`ADVICE_ORIGIN`], word 0 the payload's byte length, the
/// frame list and every call's data; and `dp`, the call's data pointer, an
/// absolute address. Nothing in it is trusted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tape {
    /// The advice, byte 0 at [`ADVICE_ORIGIN`].
    pub advice: Vec<u8>,
    /// The data pointer: `At::Dp(c)` is `dp + c`.
    pub dp: u32,
}

impl Tape {
    /// The advice `advice`, its data pointer at its start.
    pub fn new(advice: Vec<u8>) -> Tape {
        Tape {
            advice,
            dp: ADVICE_ORIGIN,
        }
    }

    /// The advice word at the absolute address `addr`; `None` outside the
    /// advice's bytes.
    pub fn word(&self, addr: u32) -> Option<u32> {
        let off = addr.checked_sub(ADVICE_ORIGIN)? as usize;
        let bytes = self.advice.get(off..off + 4)?;
        Some(u32::from_le_bytes(bytes.try_into().expect("four bytes")))
    }
}

/// Why a call was refused: the class of the native step its first false
/// assertion mirrors, the program the call ran, and the builder op that
/// failed, counted from 0 in the call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fail {
    pub class: VerifyError,
    pub program: String,
    pub op: u64,
}

impl fmt::Display for Fail {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let Fail { class, program, op } = self;
        write!(f, "{program}, op {op}: {class}")
    }
}

impl std::error::Error for Fail {}

/// transcript.md §2's duplex, written from the page and held to
/// `transcript::Transcript` by the tests: a sponge's sixteen lanes and its
/// two positions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Duplex {
    state: [Fp; WIDTH],
    /// Rate lanes written since the last permutation or squeeze.
    absorbed: usize,
    /// Rate lanes read since the last permutation; `RATE` when none is left.
    squeezed: usize,
}

impl Duplex {
    /// A fresh sponge: rate zero, `PROTOCOL_ID` seven bytes a lane,
    /// little-endian, from lane 8.
    fn fresh() -> Duplex {
        let mut state = [Fp::ZERO; WIDTH];
        for (x, chunk) in state[RATE..].iter_mut().zip(PROTOCOL_ID.chunks(7)) {
            let mut le = [0u8; 8];
            le[..chunk.len()].copy_from_slice(chunk);
            *x = Fp::from_u64(u64::from_le_bytes(le));
        }
        Duplex {
            state,
            absorbed: 0,
            squeezed: RATE,
        }
    }

    /// `absorb(x)`: permute when the rate is full, then overwrite the next
    /// rate lane.
    fn absorb(&mut self, x: Fp) {
        if self.absorbed == RATE {
            poseidon2_permute(&mut self.state);
            self.absorbed = 0;
        }
        self.state[self.absorbed] = x;
        self.absorbed += 1;
        self.squeezed = RATE;
    }

    /// `squeeze()`: permute when no lane is left, then read the next.
    fn squeeze(&mut self) -> Fp {
        if self.squeezed == RATE {
            poseidon2_permute(&mut self.state);
            self.squeezed = 0;
        }
        self.absorbed = 0;
        self.squeezed += 1;
        self.state[self.squeezed - 1]
    }

    /// The positions `(absorbed, squeezed)`, as a [`Saved`] carries them.
    pub fn positions(&self) -> (u8, u8) {
        (self.absorbed as u8, self.squeezed as u8)
    }
}

/// `READ`'s block: consecutive values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block(Vec<Fp2>);

/// A power block: `α^0 … α^{dim−1}` for one challenge family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Powers {
    family: Family,
    pows: Vec<Fp2>,
}

/// `c(α)` of the member that three lanes index in `shell`'s family
/// (`docs/spec/rx.md` §2.4), given `pows`, `α^0 … α^{dim−1}`: `None` where
/// `N = L0 + p·L1 + p²·L2` is at least `K·|C_0|`, a coordinate refusing its
/// nonce.
pub fn chal_value(shell: &Shell, lanes: [Fp; 3], pows: &[Fp2]) -> Option<Fp2> {
    shell.draw(lanes).map(|member| member.sparse().eval(pows))
}

/// The native back end: a program evaluated on values
/// (`docs/spec/recursion.md` §6.2).
pub struct Native {
    tape: Tape,
    /// RAM below the advice, by word address: what earlier calls stored and
    /// the run preloaded. An address never written holds 0.
    ram: BTreeMap<u32, u32>,
    /// The challenge families' shells, built once each.
    shells: Vec<Shell>,
    /// The call in progress: its program, the builder ops it has made, the
    /// words it has touched, its stores, kept only if it accepts, and its
    /// first failure.
    program: String,
    ops: u64,
    touched: BTreeSet<u32>,
    stores: Vec<(u32, u32)>,
    fail: Option<Fail>,
}

impl Native {
    /// A back end over `tape`, its RAM all zero.
    pub fn new(tape: Tape) -> Native {
        Native {
            tape,
            ram: BTreeMap::new(),
            shells: Vec::new(),
            program: String::new(),
            ops: 0,
            touched: BTreeSet::new(),
            stores: Vec::new(),
            fail: None,
        }
    }

    pub fn tape(&self) -> &Tape {
        &self.tape
    }

    /// The tape, for a run to lay the next call's data on.
    pub fn tape_mut(&mut self) -> &mut Tape {
        &mut self.tape
    }

    /// One call: `body`, the program named `program`, run with the data
    /// pointer at `dp`. Its stores reach RAM only if every assertion held;
    /// otherwise the first that failed is the call's [`Fail`].
    pub fn call<T>(
        &mut self,
        program: impl Into<String>,
        dp: u32,
        body: impl FnOnce(&mut Native) -> T,
    ) -> Result<T, Fail> {
        self.program = program.into();
        self.tape.dp = dp;
        self.ops = 0;
        self.touched.clear();
        self.stores.clear();
        self.fail = None;
        let out = body(self);
        match self.fail.take() {
            Some(fail) => {
                self.stores.clear();
                Err(fail)
            }
            None => {
                for (addr, word) in self.stores.drain(..) {
                    self.ram.insert(addr, word);
                }
                Ok(out)
            }
        }
    }

    /// The RAM word at `addr`, below the advice: 0 unless a call stored it
    /// or the run poked it.
    pub fn peek(&self, addr: u32) -> u32 {
        self.ram.get(&addr).copied().unwrap_or(0)
    }

    /// The RAM lane at `addr`, its two words, low first.
    pub fn peek_lane(&self, addr: u32) -> u64 {
        (self.peek(addr) as u64) | ((self.peek(addr + 4) as u64) << 32)
    }

    /// Writes a RAM word below the advice outside any call: the image's data,
    /// the public input window.
    pub fn poke(&mut self, addr: u32, word: u32) {
        assert!(
            addr.is_multiple_of(4) && addr < ADVICE_ORIGIN,
            "RAM below the advice is written a word at a time"
        );
        self.ram.insert(addr, word);
    }

    /// Writes a RAM lane below the advice outside any call.
    pub fn poke_lane(&mut self, addr: u32, lane: Fp) {
        let x = lane.to_u64();
        self.poke(addr, x as u32);
        self.poke(addr + 4, (x >> 32) as u32);
    }

    /// Counts a builder op.
    fn op(&mut self) {
        self.ops += 1;
    }

    /// Records a false assertion of the op in progress, unless one came
    /// first.
    fn refuse(&mut self, class: Class) {
        if self.fail.is_none() {
            self.fail = Some(Fail {
                class,
                program: self.program.clone(),
                op: self.ops.saturating_sub(1),
            });
        }
    }

    /// The address `at` names: a word's, its lane below `2^32`.
    fn address(&mut self, at: At) -> Option<u32> {
        let addr = match at {
            At::Dp(c) => self.tape.dp.checked_add(c),
            At::Abs(a) => Some(a),
        };
        match addr {
            Some(a) if a.is_multiple_of(4) && a.checked_add(LANE_BYTES - 1).is_some() => Some(a),
            _ => {
                self.refuse(ADDRESS);
                None
            }
        }
    }

    /// A word's one touch in the call (rx.md §2.5).
    fn touch(&mut self, addr: u32) {
        if !self.touched.insert(addr) {
            self.refuse(TOUCHED_TWICE);
        }
    }

    /// The word at `addr`: the advice's at and above [`ADVICE_ORIGIN`], RAM's
    /// below.
    fn word(&self, addr: u32) -> Option<u32> {
        if addr >= ADVICE_ORIGIN {
            self.tape.word(addr)
        } else {
            Some(self.peek(addr))
        }
    }

    /// The lane at `at`, read once; 0 after a refusal.
    fn lane(&mut self, at: At) -> Fp {
        let Some(addr) = self.address(at) else {
            return Fp::ZERO;
        };
        self.touch(addr);
        self.touch(addr + 4);
        let (Some(lo), Some(hi)) = (self.word(addr), self.word(addr + 4)) else {
            self.refuse(PAST_ADVICE);
            return Fp::ZERO;
        };
        Fp::from_canonical((lo as u64) | ((hi as u64) << 32)).unwrap_or_else(|| {
            self.refuse(NONCANONICAL);
            Fp::ZERO
        })
    }

    /// `x`'s lane, holding `x` a base value.
    fn base_lane(&mut self, x: Fp2) -> Fp {
        if x.c1 != Fp::ZERO {
            self.refuse(NOT_BASE);
        }
        x.c0
    }

    /// `family`'s shell, built at its first use.
    fn shell(&mut self, family: Family) -> &Shell {
        let k = match self.shells.iter().position(|s| s.family() == family) {
            Some(k) => k,
            None => {
                self.shells.push(Shell::new(family));
                self.shells.len() - 1
            }
        };
        &self.shells[k]
    }
}

impl Builder for Native {
    type V = Fp2;
    type Sponge = Duplex;
    type Block = Block;
    type Powers = Powers;

    fn constant(&mut self, x: Fp2) -> Fp2 {
        self.op();
        x
    }

    fn add(&mut self, a: Fp2, b: Fp2) -> Fp2 {
        self.op();
        a + b
    }

    fn sub(&mut self, a: Fp2, b: Fp2) -> Fp2 {
        self.op();
        a - b
    }

    fn mul(&mut self, a: Fp2, b: Fp2) -> Fp2 {
        self.op();
        a * b
    }

    fn muladd(&mut self, a: Fp2, b: Fp2, c: Fp2) -> Fp2 {
        self.op();
        a * b + c
    }

    fn inv(&mut self, a: Fp2, class: Class) -> Fp2 {
        self.op();
        a.inverse().unwrap_or_else(|| {
            self.refuse(class);
            Fp2::ZERO
        })
    }

    fn assert_eq(&mut self, a: Fp2, b: Fp2, class: Class) -> Fp2 {
        self.op();
        if a != b {
            self.refuse(class);
        }
        a
    }

    fn assert_zero(&mut self, a: Fp2, class: Class) -> Fp2 {
        self.op();
        if a != Fp2::ZERO {
            self.refuse(class);
        }
        a
    }

    fn range(&mut self, a: Fp2, bits: u32, class: Class) -> Fp2 {
        self.op();
        assert!((16..=32).contains(&bits), "RANGE bounds 16 to 32 bits");
        if a.c1 != Fp::ZERO || (a.c0.to_u64() >> bits) != 0 {
            self.refuse(class);
        }
        a
    }

    fn split(&mut self, a: Fp2, bits: u32, class: Class) -> Fp2 {
        self.op();
        assert!((16..=32).contains(&bits), "SPLIT splits at 16 to 32 bits");
        if a.c1 != Fp::ZERO {
            self.refuse(class);
            return Fp2::ZERO;
        }
        Fp2::from(Fp::from_u64(a.c0.to_u64() >> bits))
    }

    fn block(&mut self, xs: &[Fp2]) -> Block {
        self.op();
        assert!(
            (1..=1 << 16).contains(&xs.len()),
            "a READ block holds 1 to 2^16 values"
        );
        Block(xs.to_vec())
    }

    fn read(&mut self, block: &Block, idx: Fp2, class: Class) -> Fp2 {
        self.op();
        let i = idx.c0.to_u64();
        if idx.c1 == Fp::ZERO && i < block.0.len() as u64 {
            block.0[i as usize]
        } else {
            self.refuse(class);
            Fp2::ZERO
        }
    }

    fn load(&mut self, at: At, n: usize) -> Vec<Fp2> {
        self.op();
        (0..n).map(|j| Fp2::from(self.lane(at.lane(j)))).collect()
    }

    fn load_ext(&mut self, at: At, n: usize) -> Vec<Fp2> {
        self.op();
        (0..n)
            .map(|j| Fp2 {
                c0: self.lane(at.lane(2 * j)),
                c1: self.lane(at.lane(2 * j + 1)),
            })
            .collect()
    }

    fn store(&mut self, at: u32, xs: &[Fp2]) {
        self.op();
        for (j, &x) in xs.iter().enumerate() {
            let addr = u32::try_from(j)
                .ok()
                .and_then(|j| j.checked_mul(LANE_BYTES))
                .and_then(|off| at.checked_add(off))
                .filter(|a| a.is_multiple_of(4))
                .filter(|a| {
                    a.checked_add(LANE_BYTES)
                        .is_some_and(|end| end <= ADVICE_ORIGIN)
                })
                .expect("a program stores whole lanes below the advice");
            let lane = self.base_lane(x).to_u64();
            self.touch(addr);
            self.touch(addr + 4);
            self.stores.push((addr, lane as u32));
            self.stores.push((addr + 4, (lane >> 32) as u32));
        }
    }

    fn fresh(&mut self) -> Duplex {
        self.op();
        Duplex::fresh()
    }

    fn absorb(&mut self, sp: &mut Duplex, lanes: &[Lane<Fp2>]) {
        self.op();
        for &lane in lanes {
            match lane {
                Lane::Const(x) => sp.absorb(x),
                Lane::Base(v) => {
                    let x = self.base_lane(v);
                    sp.absorb(x);
                }
                Lane::Ext(v) => {
                    sp.absorb(v.c0);
                    sp.absorb(v.c1);
                }
                Lane::Ram(at) => {
                    let x = self.lane(at);
                    sp.absorb(x);
                }
            }
        }
    }

    fn absorb_load(&mut self, sp: &mut Duplex, at: At, n: usize) -> Vec<Fp2> {
        self.op();
        (0..n)
            .map(|j| {
                let x = self.lane(at.lane(j));
                sp.absorb(x);
                Fp2::from(x)
            })
            .collect()
    }

    fn absorb_load_ext(&mut self, sp: &mut Duplex, at: At, n: usize) -> Vec<Fp2> {
        self.op();
        (0..n)
            .map(|j| {
                let c0 = self.lane(at.lane(2 * j));
                let c1 = self.lane(at.lane(2 * j + 1));
                sp.absorb(c0);
                sp.absorb(c1);
                Fp2 { c0, c1 }
            })
            .collect()
    }

    fn challenge(&mut self, sp: &mut Duplex, tag: Tag) -> Fp2 {
        self.op();
        sp.absorb(Fp::from_u64(tag));
        let c0 = sp.squeeze();
        let c1 = sp.squeeze();
        Fp2 { c0, c1 }
    }

    fn digest(&mut self, mut sp: Duplex) -> [Fp2; RATE] {
        self.op();
        core::array::from_fn(|_| Fp2::from(sp.squeeze()))
    }

    fn save(&mut self, sp: Duplex) -> Saved<Fp2> {
        self.op();
        let (absorbed, squeezed) = sp.positions();
        Saved {
            lanes: sp.state.map(Fp2::from),
            absorbed,
            squeezed,
        }
    }

    fn restore(&mut self, saved: &Saved<Fp2>) -> Duplex {
        self.op();
        assert!(
            reachable(saved.absorbed, saved.squeezed),
            "a sponge is restored at positions the duplex reaches"
        );
        let mut state = [Fp::ZERO; WIDTH];
        for (x, &v) in state.iter_mut().zip(&saved.lanes) {
            *x = self.base_lane(v);
        }
        Duplex {
            state,
            absorbed: saved.absorbed as usize,
            squeezed: saved.squeezed as usize,
        }
    }

    fn restore_load(&mut self, at: At, absorbed: u8, squeezed: u8) -> (Duplex, Saved<Fp2>) {
        self.op();
        assert!(
            reachable(absorbed, squeezed),
            "a sponge is restored at positions the duplex reaches"
        );
        let state: [Fp; WIDTH] = core::array::from_fn(|j| self.lane(at.lane(j)));
        let saved = Saved {
            lanes: state.map(Fp2::from),
            absorbed,
            squeezed,
        };
        let sp = Duplex {
            state,
            absorbed: absorbed as usize,
            squeezed: squeezed as usize,
        };
        (sp, saved)
    }

    fn chal_powers(&mut self, family: Family, alpha: Fp2) -> Powers {
        self.op();
        assert!(
            family == FAMILY_128 || family == FAMILY_64,
            "RX_CHAL draws FAMILY_128 and FAMILY_64 only"
        );
        Powers {
            family,
            pows: powers(alpha, family.dim),
        }
    }

    fn chal_eval(&mut self, root: Fp2, nonce: Fp2, i: u32, powers: &Powers, class: Class) -> Fp2 {
        self.op();
        self.chal_value_at(root, nonce, Fp::from_u64(i as u64), powers, class)
    }

    fn chal_eval_at(
        &mut self,
        root: Fp2,
        nonce: Fp2,
        i: Fp2,
        powers: &Powers,
        class: Class,
    ) -> Fp2 {
        self.op();
        if i.c1 != Fp::ZERO {
            self.refuse(class);
            return Fp2::ZERO;
        }
        self.chal_value_at(root, nonce, i.c0, powers, class)
    }
}

impl Native {
    /// `c(α)` of coordinate `i`'s challenge at `root` and `nonce`, as
    /// `pcs_verify::sample` draws it; a refusal of `class` where the
    /// coordinate refuses its nonce.
    fn chal_value_at(
        &mut self,
        root: Fp2,
        nonce: Fp2,
        i: Fp,
        powers: &Powers,
        class: Class,
    ) -> Fp2 {
        let key = [root.c0, root.c1, nonce.c0, i];
        let block = Stream::block(key, CHALLENGE_DOMAIN, 0);
        let value = chal_value(
            self.shell(powers.family),
            [block[0], block[1], block[2]],
            &powers.pows,
        );
        value.unwrap_or_else(|| {
            self.refuse(class);
            Fp2::ZERO
        })
    }
}
