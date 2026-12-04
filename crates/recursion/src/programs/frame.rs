//! The frame every phase program runs in, `docs/spec/recursion.md` §3: the
//! ledger's record `R` (§3.4), the node blob `N`, a block context `C` (§4.1),
//! and the program's entry and exit.
//!
//! A phase program's op 0 loads `Σ` from `LEDGER_IN`, it reads `R` at its
//! `dp`, absorbed into its seal where it lies, and holds it to `Σ`
//! ([`enter`], L1 and L2); it reads each blob it
//! touches beside `R`, held to the seal `R` keeps of it ([`blob`]); and its
//! last op stores `Σ′ = seal(LEDGER, R′)` at `LEDGER_OUT`, every lane through
//! the anchor the check returned ([`leave`], L3 to L5). `START`, `FINISH` and
//! `FLIP` hold no record and are not written here.
//!
//! A call's data is laid out by the plan (§6.5) as the program reads it:
//! `R` at `dp`, then the blobs, then the program's own lanes, which a
//! [`Cursor`] walks.

use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use transcript::{RATE, WIDTH};
use verifier_core::VerifyError;

pub use crate::node::take::Seg;

use crate::builder::{At, Builder, Class, Lane, Ledger, LANE_BYTES};

/// A digest's lanes as values.
pub type Digest<V> = [V; RATE];

/// `R` is not the record `Σ` seals: a call on another record than the
/// ledger's.
pub const LEDGER: Class = VerifyError::Malformed("a record not the ledger's");
/// A blob is not the one its seal in `R` names.
pub const BLOB: Class = VerifyError::Malformed("a blob not its seal's");
/// A program run out of order: in another phase or stage than its own, or a
/// carried sponge resumed at another position than the one it was saved at.
pub const ORDER: Class = VerifyError::Malformed("a program out of its order");

/// A block context's kind (§4.1): a base block, verified at layer 0.
pub const BASE: u64 = 0;
/// A child node's block, verified at the child's layer.
pub const NODE: u64 = 1;

/// Where the ledger lies and how it seals: `LEDGER_IN` and `LEDGER_OUT`, the
/// image's addresses (§2.2), `NODE_SEAL` and the kind `LEDGER`.
pub fn ledger(input: u32, output: u32) -> Ledger {
    Ledger {
        input,
        output,
        tag: tags::NODE_SEAL,
        kind: seal::LEDGER,
    }
}

/// The ledger's record `R`, 33 lanes (§3.4): the phase, the node blob's seal,
/// the two contexts' seals and the batch's, each 0 when none is open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record<V> {
    pub phase: V,
    pub node: Digest<V>,
    pub ctx: [Digest<V>; 2],
    pub batch: Digest<V>,
}

impl<V: Copy> Record<V> {
    pub const LANES: usize = 1 + 4 * RATE;

    /// Its lanes, in §3.4's order.
    pub fn lanes(&self) -> Vec<V> {
        let mut out = Vec::with_capacity(Self::LANES);
        out.push(self.phase);
        out.extend_from_slice(&self.node);
        out.extend_from_slice(&self.ctx[0]);
        out.extend_from_slice(&self.ctx[1]);
        out.extend_from_slice(&self.batch);
        out
    }

    /// The record of 33 lanes.
    pub fn from_lanes(lanes: &[V]) -> Record<V> {
        assert_eq!(lanes.len(), Self::LANES, "a record is 33 lanes");
        let digest = |at: usize| core::array::from_fn(|j| lanes[at + j]);
        Record {
            phase: lanes[0],
            node: digest(1),
            ctx: [digest(1 + RATE), digest(1 + 2 * RATE)],
            batch: digest(1 + 3 * RATE),
        }
    }

    pub fn map<W>(&self, f: impl Fn(V) -> W) -> Record<W> {
        let d = |x: &Digest<V>| x.map(&f);
        Record {
            phase: f(self.phase),
            node: d(&self.node),
            ctx: [d(&self.ctx[0]), d(&self.ctx[1])],
            batch: d(&self.batch),
        }
    }
}

/// The node blob `N`, 44 lanes (§3.4): `layer`, `fam`, `items`, `claim`,
/// `nblocks`, `h_start`, `h_end`, `nsegs`, `segs`. Where `fam` lies in it.
pub const NODE_LANES: usize = 44;
pub const NODE_FAM: usize = 1;

/// `START`'s node blob for a node of `layer` admitting the digest `fam`:
/// nothing verified, no claim.
pub fn initial_node(layer: u32, fam: &transcript::Digest) -> Vec<Fp> {
    let mut n = vec![Fp::ZERO; NODE_LANES];
    n[0] = Fp::from_u64(layer.into());
    n[NODE_FAM..NODE_FAM + RATE].copy_from_slice(fam);
    n
}

/// `START`'s record over the node blob `node`: phase `IDLE`, no context or
/// batch open.
pub fn initial_record(node: &[Fp]) -> Record<Fp> {
    Record {
        phase: Fp::from_u64(phase::IDLE),
        node: verifier_core::seal(seal::NODE, node),
        ctx: [[Fp::ZERO; RATE]; 2],
        batch: [Fp::ZERO; RATE],
    }
}

/// A block context `C`, 171 lanes (`docs/spec/recursion.md` §4.1): its kind
/// and layer, the merged segment it holds, and once `OPEN_END` has run, the
/// statement's values its closing holds the segment to: the recomputed
/// `identity` and `kt`, `g_0` after G6, the positions `n`, the final
/// cursor's seal `w_n`, `io`, `glob` and the boundary's `factors`. `opened`
/// is 0 until then, and every value past it 0. `glob` and `factors` are
/// `Fp2` values, two lanes each, as are the segment's; every other field is
/// base lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context<V> {
    pub kind: V,
    pub layer: V,
    pub seg: Seg<V>,
    pub opened: V,
    pub identity: Digest<V>,
    pub kt: Digest<V>,
    /// `g_0`: its position, then its 16 lanes, as a segment carries a state.
    pub g_0: [V; 1 + WIDTH],
    pub n: V,
    pub w_n: Digest<V>,
    pub io: Digest<V>,
    /// The five memory challenges, then the global state digest.
    pub glob: [V; 6],
    /// `(W_b, R_b)`, `boundary_factors`' pair.
    pub factors: [V; 2],
}

impl<V: Copy> Context<V> {
    pub const LANES: usize =
        2 + Seg::<()>::LANES + 1 + 2 * RATE + 1 + WIDTH + 1 + 2 * RATE + 12 + 4;

    /// A context of `kind` holding `seg` alone, not opened: what a sink into
    /// an empty context makes (§4.4).
    pub fn holding(kind: V, zero: V, seg: Seg<V>) -> Context<V> {
        Context {
            kind,
            layer: zero,
            seg,
            opened: zero,
            identity: [zero; RATE],
            kt: [zero; RATE],
            g_0: [zero; 1 + WIDTH],
            n: zero,
            w_n: [zero; RATE],
            io: [zero; RATE],
            glob: [zero; 6],
            factors: [zero; 2],
        }
    }

    /// Its lanes as a seal absorbs them, in §4.1's order; a global state its
    /// 16 lanes then its position, as a segment's.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let base = |xs: &[V]| xs.iter().map(|&x| Lane::Base(x)).collect::<Vec<_>>();
        let ext = |xs: &[V]| xs.iter().map(|&x| Lane::Ext(x)).collect::<Vec<_>>();
        let mut out = base(&[self.kind, self.layer]);
        out.extend(self.seg.lanes());
        out.push(Lane::Base(self.opened));
        out.extend(base(&self.identity));
        out.extend(base(&self.kt));
        out.extend(base(&self.g_0[1..]));
        out.push(Lane::Base(self.g_0[0]));
        out.push(Lane::Base(self.n));
        out.extend(base(&self.w_n));
        out.extend(base(&self.io));
        out.extend(ext(&self.glob));
        out.extend(ext(&self.factors));
        debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), Self::LANES);
        out
    }

    /// The context whose lanes lie at `dp + at`, each read once. Its seal
    /// is the caller's to check, over [`Context::lanes`].
    pub fn load<B: Builder<V = V>>(b: &mut B, at: u32) -> Context<V> {
        let mut cur = Cursor(at);
        let digest = |xs: &[V]| -> Digest<V> { core::array::from_fn(|j| xs[j]) };
        let head = b.load(cur.take(2), 2);
        let seg = Seg::load(b, &mut cur);
        let n = 1 + 2 * RATE + WIDTH + 1 + 1 + 2 * RATE;
        let mid = b.load(cur.take(n), n);
        let glob = b.load_ext(cur.take(12), 6);
        let factors = b.load_ext(cur.take(4), 2);
        let g = &mid[1 + 2 * RATE..];
        Context {
            kind: head[0],
            layer: head[1],
            seg,
            opened: mid[0],
            identity: digest(&mid[1..]),
            kt: digest(&mid[1 + RATE..]),
            g_0: core::array::from_fn(|j| if j == 0 { g[WIDTH] } else { g[j - 1] }),
            n: g[WIDTH + 1],
            w_n: digest(&g[WIDTH + 2..]),
            io: digest(&g[WIDTH + 2 + RATE..]),
            glob: core::array::from_fn(|j| glob[j]),
            factors: [factors[0], factors[1]],
        }
    }
}

/// Lanes read in order as values: a base lane as itself, an `Fp2` value
/// from its two lanes, `c0` then `c1`.
pub struct LaneReader<'a> {
    lanes: &'a [Fp],
    at: usize,
}

impl<'a> LaneReader<'a> {
    pub fn new(lanes: &'a [Fp]) -> LaneReader<'a> {
        LaneReader { lanes, at: 0 }
    }

    pub fn base(&mut self) -> Fp2 {
        let x = Fp2::from(self.lanes[self.at]);
        self.at += 1;
        x
    }

    pub fn ext(&mut self) -> Fp2 {
        let x = Fp2 {
            c0: self.lanes[self.at],
            c1: self.lanes[self.at + 1],
        };
        self.at += 2;
        x
    }

    pub fn digest(&mut self) -> Digest<Fp2> {
        core::array::from_fn(|_| self.base())
    }

    /// A global state as a segment lays it, its 16 lanes then its position,
    /// as values its position first.
    pub fn state(&mut self) -> [Fp2; 1 + WIDTH] {
        let lanes: [Fp2; WIDTH] = core::array::from_fn(|_| self.base());
        let at = self.base();
        core::array::from_fn(|j| if j == 0 { at } else { lanes[j - 1] })
    }

    /// Every lane read.
    pub fn done(&self) -> bool {
        self.at == self.lanes.len()
    }
}

impl Context<Fp2> {
    /// The context of these lanes, as the native back end holds a blob.
    pub fn from_lanes(lanes: &[Fp]) -> Context<Fp2> {
        assert_eq!(lanes.len(), Self::LANES, "a context is 171 lanes");
        let mut r = LaneReader::new(lanes);
        let (kind, layer) = (r.base(), r.base());
        let seg = Seg::read(&mut r);
        let ctx = Context {
            kind,
            layer,
            seg,
            opened: r.base(),
            identity: r.digest(),
            kt: r.digest(),
            g_0: r.state(),
            n: r.base(),
            w_n: r.digest(),
            io: r.digest(),
            glob: core::array::from_fn(|_| r.ext()),
            factors: [r.ext(), r.ext()],
        };
        assert!(r.done());
        ctx
    }
}

/// A walk over a call's data at `dp + offset`, a lane at a time.
#[derive(Clone, Copy, Debug)]
pub struct Cursor(pub u32);

impl Cursor {
    /// The next `n` lanes' place, and the cursor past them.
    pub fn take(&mut self, n: usize) -> At {
        let at = At::Dp(self.0);
        self.0 += LANE_BYTES * u32::try_from(n).expect("a call's data is below 2^32 bytes");
        at
    }

    /// The byte offset of the next lane.
    pub fn offset(&self) -> u32 {
        self.0
    }
}

/// What a phase program leaves: `R′`, whose seal it stored, and the blob it
/// rewrote, whose seal `R′` keeps, as lanes. The plan lays both out for the
/// next call; the native run reads them here.
#[derive(Clone, Debug)]
pub struct Out<V> {
    pub record: Record<V>,
    pub blob: Vec<Lane<V>>,
}

/// What [`enter`] returns: `R` and the anchor every stored lane adds (L5).
pub struct Entered<V> {
    pub record: Record<V>,
    pub anchor: V,
}

/// A phase program's entry (L1, L2): op 0 loads `Σ`, then `R` is read at
/// `dp` and held to it, absorbed into its seal where it lies as [`held`]
/// absorbs a blob (`docs/spec/recursion.md` §6.4 item 5).
pub fn enter<B: Builder>(b: &mut B, ledger: &Ledger) -> Entered<B::V> {
    let sigma = b.ledger_load(ledger);
    let (lanes, anchor) =
        b.ledger_check_at(ledger, &sigma, At::Dp(0), Record::<B::V>::LANES, LEDGER);
    Entered {
        record: Record::from_lanes(&lanes),
        anchor,
    }
}

/// A phase program's exit (L3 to L5): `Σ′ = seal(LEDGER, R′)` at
/// `LEDGER_OUT`, its last op.
pub fn leave<B: Builder>(b: &mut B, ledger: &Ledger, record: &Record<B::V>, anchor: B::V) {
    b.ledger_store(ledger, &record.lanes(), anchor);
}

/// The `n` base lanes at `dp + at`, held to `sealed = seal(kind, lanes)`.
pub fn blob<B: Builder>(
    b: &mut B,
    at: u32,
    n: usize,
    kind: u64,
    sealed: &Digest<B::V>,
) -> Vec<B::V> {
    let lanes = b.load(At::Dp(at), n);
    let s = b.seal(tags::NODE_SEAL, kind, &lanes);
    b.assert_all_eq(&s, sealed, BLOB);
    lanes
}

/// The `n` base lanes at `dp + at`, held to `sealed = seal(kind, lanes)` as
/// [`blob`] holds them, but absorbed into the seal where they lie: each word
/// touched once, and an op a lane fewer than loading the lanes and sealing
/// the values (`docs/spec/recursion.md` §6.4 item 4).
pub fn held<B: Builder>(
    b: &mut B,
    at: u32,
    n: usize,
    kind: u64,
    sealed: &Digest<B::V>,
) -> Vec<B::V> {
    let mut sp = b.fresh();
    b.absorb(&mut sp, &seal_frame(kind, n));
    let lanes = b.absorb_load(&mut sp, At::Dp(at), n);
    let s = b.digest(sp);
    b.assert_all_eq(&s, sealed, BLOB);
    lanes
}

/// A seal's three constant lanes, `NODE_SEAL`, `1 + width`, `kind`, before
/// `width` lanes.
pub fn seal_frame<V>(kind: u64, width: usize) -> [Lane<V>; 3] {
    [
        Lane::Const(Fp::from_u64(tags::NODE_SEAL)),
        Lane::Const(Fp::from_u64(1 + width as u64)),
        Lane::Const(Fp::from_u64(kind)),
    ]
}

/// `seal(kind, lanes)` of lanes some of which are `Fp2` values, two lanes
/// each: one `NODE_SEAL` message of `1 + width` lanes.
pub fn seal_lanes<B: Builder>(b: &mut B, kind: u64, lanes: &[Lane<B::V>]) -> Digest<B::V> {
    let width: usize = lanes.iter().map(Lane::width).sum();
    let mut all = vec![
        Lane::Const(Fp::from_u64(tags::NODE_SEAL)),
        Lane::Const(Fp::from_u64(1 + width as u64)),
        Lane::Const(Fp::from_u64(kind)),
    ];
    all.extend_from_slice(lanes);
    let mut sp = b.fresh();
    b.absorb(&mut sp, &all);
    b.digest(sp)
}

/// A chain's next link (§3.5): `χ′ = seal(kind, χ ++ entry)`.
pub fn link<B: Builder>(
    b: &mut B,
    kind: u64,
    chain: &Digest<B::V>,
    entry: &[B::V],
) -> Digest<B::V> {
    let mut lanes = chain.to_vec();
    lanes.extend_from_slice(entry);
    b.seal(tags::NODE_SEAL, kind, &lanes)
}

/// Holds `x` the constant `c`.
pub fn assert_is<B: Builder>(b: &mut B, x: B::V, c: u64, class: Class) {
    let k = b.base(c);
    b.assert_eq(x, k, class);
}

/// A digest of zero lanes: an empty chain, an absent seal.
pub fn zeros<B: Builder>(b: &mut B) -> Digest<B::V> {
    let z = b.zero();
    [z; RATE]
}

/// The native back end's lanes of `lanes`: a base value's `c0`, an `Fp2`
/// value's `c0` then `c1`, a constant as it is.
pub fn native_lanes(lanes: &[Lane<Fp2>]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(lanes.len());
    for lane in lanes {
        match *lane {
            Lane::Base(v) => {
                assert_eq!(v.c1, Fp::ZERO, "a base lane is a base value");
                out.push(v.c0);
            }
            Lane::Ext(v) => out.extend([v.c0, v.c1]),
            Lane::Const(x) => out.push(x),
            Lane::Ram(_) => panic!("a blob's lanes are values, not RAM"),
        }
    }
    out
}
