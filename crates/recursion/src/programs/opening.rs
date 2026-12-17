//! An opening batch's folds, `docs/spec/recursion.md` §4.3 item 3: step 11's
//! batch transcript and the folds of `pcs_verify::verify` (`docs/spec/pcs.md`
//! §4, §7), as fixed programs over the builder.
//!
//! ```text
//! O1                at BATCH_BEGIN: the batch transcript's first message
//! OPENINGS, ROOT(μ), PROFILE, GROUP(κ)*, OPENSLICE*, ROOT_END(μ)
//!                   the root fold, its layout's places values read from data ([`generic`])
//! FOLD(h)*          one a later level, whole: a fixed program of the root's class (R10)
//! ```
//!
//! `TERMINAL` and the merge follow (D5b): the last fold passes on the
//! terminal's claim, the chain of its images and the transcript, and every
//! fold its setup claim, in transcript order.
//!
//! Each program is a body: it takes the opening's state as values and reads
//! the proof's messages and a group's data at the call's data (a
//! [`Cursor`]); the node's phase programs hold that state in the batch blob,
//! enter and leave the ledger around the body and restore and carry the
//! transcript (`programs::frame`). [`run`] lays out a fold's data from a
//! `pcs_verify` proof, as the node's native run reads it.
//!
//! **What fixes a program.** Every offset of a later fold's layout (R10) is
//! a constant of the program that reads it, and so is a challenge's
//! coordinate (`docs/spec/rx.md` §5.4: a `CHECK`'s `i` is decoded): a later
//! fold is a function of the root's class alone ([`Plan`] of a schedule's
//! tail). The root's places are prefix sums over the shards before each, so
//! the generic root computes them from data.

pub mod arith;
pub mod data;
pub mod generic;
pub mod run;
pub mod terms;

use constants::recursion::seal;
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use pcs_verify::params::{Level, Method, Profile, Schedule, D_C, D_F2, SETUP_VARS};
use pcs_verify::relation::Layout;
use pcs_verify::verify::{levels, log2_ceil, successor_shape, tree};
use transcript::{RATE, WIDTH};
use verifier_core::VerifyError;

use self::arith::{affine, bit, conj, eq_eval, konst, log2, node_sum, pow, replay, HALF, IOTA};
use self::terms::{kappa, Open, Weigh};
use super::frame::{seal_lanes, Cursor, Digest};
use crate::builder::{At, Builder, Class, Lane};

// -- classes ------------------------------------------------------------------

/// `pcs_verify::verify`'s refusals of a fold's values, by its messages.
const PARTIALS: Class = VerifyError::Opening("the column partials do not give the claimed value");
const VANISHES: Class = VerifyError::Opening("the tensor factor vanishes");
const NONCE: Class = VerifyError::Opening("the nonce is out of range");
const REFUSES: Class = VerifyError::Opening("a challenge coordinate refuses the nonce");
const NORM: Class = VerifyError::Opening("the response norm exceeds its bound");
const RANGE: Class = VerifyError::Opening("a range stage does not close");
const FUSED: Class = VerifyError::Opening("the fused sumcheck does not close");
const SCAN: Class = VerifyError::Opening("the setup sumcheck does not close");

/// A fold's input payloads are not the ones the fold before it absorbed as
/// its successor: the advice re-supplies them, held to their chain. A
/// natively verified proof has them once, so no native step refuses this.
pub const CARRY: Class =
    VerifyError::Malformed("a fold's input is not the successor the fold before it absorbed");

/// The commitment tags of a shard's column groups `M`, `W` and `S`
/// (`docs/spec/proof.md` §10.1), which their digests are under.
pub const COMMITMENT_TAGS: [u64; 3] = [
    tags::MEMORY_COMMITMENT,
    tags::WITNESS_COMMITMENT,
    tags::SETUP_COMMITMENT,
];

// -- what fixes a program -----------------------------------------------------

/// A shard as its opening sees it, its **kind** `κ = (v, |M|, |W|, |S|)`
/// (`docs/spec/proof.md` §5.3): its columns' variable count and the column
/// counts of its `M`, `W` and `S` groups, 0 for a group it has not. A
/// family's circuit at a height fixes it (`Kind::of`), never a shard's
/// commitments counted in order (`docs/spec/recursion.md` §5.1 item 4).
pub use verifier_core::Kind;

/// The rows of a fold's relation (`pcs_verify::local`'s numbering): per group
/// its fold row and its `n_A` inner rows, groups in order; every outer
/// slice's `n_B` rows; every opening slice's `n_D`; with compression a
/// first-map and then a second-map row a chain; last the scalar row.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rows {
    fold: Vec<usize>,
    images: usize,
    outer: usize,
    chains: usize,
    first_map: usize,
    second_map: usize,
    last: usize,
}

/// One fold of a schedule as its programs read it: the schedule, which fold,
/// its layout and rows, and its claims' numbering. Every message length and
/// every offset its programs use is a function of it.
#[derive(Clone, Debug)]
pub struct Plan {
    pub schedule: Schedule,
    /// The fold: 0 the root, `h` level `h`.
    pub h: usize,
    pub layout: Layout,
    rows: Rows,
    /// Per group, its first claim among the fold's; and the claims' count.
    first_claim: Vec<usize>,
    claims: usize,
}

impl Plan {
    /// Whether the terminal reads this fold's successor: the last fold's.
    pub fn terminal_next(&self) -> bool {
        self.h + 1 == self.schedule.folds()
    }

    /// Fold `h` of `schedule`.
    pub fn new(schedule: Schedule, h: usize) -> Plan {
        assert!(h < schedule.folds(), "a fold of the schedule");
        let parts = schedule.parts(h);
        let layout = Layout::new(&parts);
        let l = parts[0].0;
        let mut fold = Vec::with_capacity(parts.len());
        let mut images = 0;
        for (g, _) in &parts {
            fold.push(images);
            images += 1 + g.n_a;
        }
        let outer = (0..layout.slices.len()).map(|sl| layout.chain(sl).1).sum();
        let chains = layout.chains();
        let first_map = images + outer + layout.opens.len() * l.n_d;
        let second_map = first_map + chains;
        let rows = Rows {
            fold,
            images,
            outer,
            chains,
            first_map,
            second_map,
            last: layout.rows() - 1,
        };
        // A claim a column at the root, one a later fold; numbered group by
        // group (`docs/spec/pcs.md` §7.1).
        let mut first_claim = Vec::with_capacity(parts.len());
        let mut claims = 0;
        for (gi, (g, commitments)) in parts.iter().enumerate() {
            first_claim.push(claims);
            claims += match h {
                0 => {
                    let group = &schedule.groups[gi];
                    let shape = &schedule.shapes[group.shard];
                    let per_column = (1usize << shape.num_vars) / g.block_len();
                    commitments.iter().map(|c| c / per_column).sum::<usize>()
                }
                _ => 1,
            };
        }
        Plan {
            schedule,
            h,
            layout,
            rows,
            first_claim,
            claims,
        }
    }

    /// The fold's groups, each its level and its commitments' blocks.
    pub fn parts(&self) -> Vec<(&Level, Vec<usize>)> {
        self.schedule.parts(self.h)
    }

    /// The fields the fold's groups share: the first's level.
    pub fn level(&self) -> &Level {
        match self.h {
            0 => &self.schedule.groups[0].level,
            h => &self.schedule.levels[h - 1],
        }
    }

    /// `μ`: the fused sumcheck's and the range stages' variables.
    pub fn mu(&self) -> usize {
        self.layout.vars()
    }

    /// `τ₁`'s challenges, `⌈log₂ rows⌉`.
    pub fn tau1(&self) -> usize {
        log2_ceil(self.layout.rows())
    }

    /// The fold's claims: a column at the root, one after it.
    pub fn claims(&self) -> usize {
        self.claims
    }

    /// An opening payload's length.
    pub fn open_len(&self) -> usize {
        let l = self.level();
        if l.compress {
            D_F2
        } else {
            l.n_d * D_C
        }
    }

    /// Group `g`'s input commitments as their payloads lie: per commitment,
    /// its slice count and each payload's length (`docs/spec/pcs.md` §3).
    pub fn inputs(&self, g: usize) -> Vec<(usize, usize)> {
        let parts = self.parts();
        let (gl, blocks) = &parts[g];
        let len = if gl.compress { D_F2 } else { gl.n_b * D_C };
        blocks
            .iter()
            .map(|&c| (c.div_ceil(gl.slice_blocks), len))
            .collect()
    }

    /// The successor's payload count and length: the next level's slices,
    /// or at the final fold the terminal's images, one a block (R6).
    pub fn successor(&self) -> (usize, usize) {
        successor_shape(&self.schedule, self.h, self.layout.class())
    }

    /// The tensor reduction's rounds at an evaluation-trace level: the
    /// incoming point's length less one; `None` at a packing level.
    pub fn traced(&self) -> Option<usize> {
        match self.level().method {
            Method::Pack => None,
            Method::Trace => Some(log2(self.level().input_len) - 1),
        }
    }

    /// The range tree's stages: each its fan-in and the claims it leaves.
    pub fn stages(&self) -> Vec<(usize, usize)> {
        let l = self.level();
        let fans = tree(l.log_b);
        let counts = levels(l.log_b);
        (0..fans.len())
            .map(|i| match i + 1 == fans.len() {
                true => (fans[i], 1 + l.s_max.is_some() as usize),
                false => (fans[i], counts[i + 1]),
            })
            .collect()
    }
}

// -- the state the calls carry ------------------------------------------------

/// A setup claim `S̃(ρ) = s` (`docs/spec/pcs.md` §7.3) as values: a fold's,
/// which the merge takes in transcript order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim<V> {
    pub rho: Vec<V>,
    pub s: V,
}

impl<V: Copy> Claim<V> {
    /// Its lanes: `ρ`'s 22 values, then `s`, two lanes each.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        self.rho
            .iter()
            .chain([&self.s])
            .map(|&x| Lane::Ext(x))
            .collect()
    }

    /// The claim whose 46 lanes lie at the cursor.
    pub fn load<B: Builder<V = V>>(b: &mut B, cur: &mut Cursor) -> Claim<V> {
        let xs = b.load_ext(cur.take(2 * (SETUP_VARS + 1)), SETUP_VARS + 1);
        Claim {
            rho: xs[..SETUP_VARS].to_vec(),
            s: xs[SETUP_VARS],
        }
    }
}

/// The batch transcript's position at a fold's successor: just after the
/// fold's root challenge, which leaves two lanes squeezed and none absorbed
/// (`docs/spec/transcript.md` §3).
pub const SUCCESSOR_AT: (u8, u8) = (0, 2);

/// How a fold passes its successor on (`docs/spec/recursion.md` §6.4 item
/// 6): the chain of its payloads, which the next fold reads its input
/// against; or, for the terminal, whose images they are (R6), the batch
/// transcript's states before the successor's messages, at
/// [`SUCCESSOR_AT`], and after them, which the terminal absorbs its images
/// from and holds its state to, the fold having read no value of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Successor<V> {
    Chain(Digest<V>),
    States([V; WIDTH], [V; WIDTH]),
    /// Under Akita-G, whose folds run in one list (`ops::akita`): the
    /// payloads' lanes themselves.
    Lanes(Vec<V>),
}

impl<V: Copy> Successor<V> {
    /// Its lanes, base lanes: the chain, or the two states.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let xs: Vec<V> = match self {
            Successor::Chain(d) => d.to_vec(),
            Successor::States(before, after) => before.iter().chain(after).copied().collect(),
            Successor::Lanes(xs) => xs.clone(),
        };
        xs.into_iter().map(Lane::Base).collect()
    }

    /// The successor at the cursor, each lane read once: the two states if
    /// `terminal` reads it, else the chain.
    pub fn load<B: Builder<V = V>>(b: &mut B, terminal: bool, cur: &mut Cursor) -> Successor<V> {
        match terminal {
            true => {
                let xs = b.load(cur.take(2 * WIDTH), 2 * WIDTH);
                Successor::States(
                    core::array::from_fn(|j| xs[j]),
                    core::array::from_fn(|j| xs[WIDTH + j]),
                )
            }
            false => {
                let xs = b.load(cur.take(RATE), RATE);
                Successor::Chain(core::array::from_fn(|j| xs[j]))
            }
        }
    }

    /// The chain a fold reads its input against.
    pub fn chain(&self) -> &Digest<V> {
        match self {
            Successor::Chain(d) => d,
            _ => panic!("a fold reads its input against a chain"),
        }
    }
}

/// What a fold passes on (`pcs_verify::verify`'s next `Incoming`): its claim
/// `w̃(r₂) = value` on its successor, and the successor as the next fold or
/// the terminal reads it ([`Successor`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Passed<V> {
    pub point: Vec<V>,
    pub value: V,
    pub successor: Successor<V>,
}

impl<V: Copy> Passed<V> {
    /// Its lanes: the point and the value, two lanes each, then the
    /// successor's.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out: Vec<Lane<V>> = self
            .point
            .iter()
            .chain([&self.value])
            .map(|&x| Lane::Ext(x))
            .collect();
        out.extend(self.successor.lanes());
        out
    }

    /// What a fold of a `vars`-variable successor passed on, at the cursor:
    /// to the terminal (`terminal`) or to the next fold.
    pub fn load<B: Builder<V = V>>(
        b: &mut B,
        vars: usize,
        terminal: bool,
        cur: &mut Cursor,
    ) -> Passed<V> {
        let xs = b.load_ext(cur.take(2 * (vars + 1)), vars + 1);
        Passed {
            point: xs[..vars].to_vec(),
            value: xs[vars],
            successor: Successor::load(b, terminal, cur),
        }
    }
}

/// What a `GROUP` read of its group: the point and values, and each
/// commitment's digest by kind, which the claim chain's link carries.
#[derive(Clone, Debug)]
pub struct Read<V> {
    pub point: Vec<V>,
    pub values: Vec<V>,
    pub digests: Vec<(usize, Digest<V>)>,
}

// -- O1 -------------------------------------------------------------------------

/// O1 (`docs/spec/proof.md` §5.2), `BATCH_BEGIN`'s: the batch transcript's
/// first message, `OPENING_BATCH` `[digest.c0, digest.c1, a, b]`, into the
/// fresh sponge `sp`; `digest` the global state digest, `a` and `b` the
/// batch's range.
pub fn o1<B: Builder>(b: &mut B, sp: &mut B::Sponge, digest: B::V, a: B::V, end: B::V) {
    b.begin(sp, tags::OPENING_BATCH, Lane::Const(Fp::from_u64(4)));
    b.absorb(sp, &[Lane::Ext(digest), Lane::Base(a), Lane::Base(end)]);
}

// -- the messages a fold reads --------------------------------------------------

/// A sumcheck round's message: `deg` values, two lanes each, absorbed, then
/// its challenge (`verify::absorb_round`).
pub fn absorb_round<B: Builder>(
    b: &mut B,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    deg: usize,
) -> (Vec<B::V>, B::V) {
    let msg = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2 * deg), deg);
    let x = b.challenge(sp, tags::PCS_CHALLENGE);
    (msg, x)
}

/// `n` rounds of degree `deg`: their messages and their point.
pub fn absorb_rounds<B: Builder>(
    b: &mut B,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    n: usize,
    deg: usize,
) -> (Vec<Vec<B::V>>, Vec<B::V>) {
    (0..n).map(|_| absorb_round(b, sp, cur, deg)).unzip()
}

/// `n` challenges (`verify::challenges`).
pub fn challenges<B: Builder>(b: &mut B, sp: &mut B::Sponge, n: usize) -> Vec<B::V> {
    (0..n)
        .map(|_| b.challenge(sp, tags::PCS_CHALLENGE))
        .collect()
}

/// The `n` lanes of a payload, absorbed as one message and returned.
pub fn payload<B: Builder>(b: &mut B, sp: &mut B::Sponge, cur: &mut Cursor, n: usize) -> Vec<B::V> {
    b.append_load(sp, tags::PCS_MESSAGE, cur.take(n), n)
}

/// Holds the base value `x` at most `max`, `max < 2^62`: `x` and `max − x`
/// both below `2^w`, `w` the bits of `max`.
pub fn at_most<B: Builder>(b: &mut B, x: B::V, max: u128, class: Class) {
    assert!(max < 1 << 62, "a bound below 2^62");
    let w = (128 - max.leading_zeros()).max(1);
    b.bound(x, w, class);
    let m = konst(b, Fp::from_u64(max as u64));
    let d = b.sub(m, x);
    b.bound(d, w, class);
}

/// The tensor reduction's result (`docs/spec/pcs.md` §5.2): `θ·f̄(ρ) =
/// value`, `ρ` cut into its packing, position and block segments.
#[derive(Clone, Debug)]
pub struct Traced<V> {
    pub rho_pack: Vec<V>,
    pub rho_pos: Vec<V>,
    pub rho_blk: Vec<V>,
    pub theta: V,
    pub value: V,
}

/// What a fold reads up to its root challenge (items 1–3 of
/// `docs/spec/pcs.md` §4): the tensor reduction of the incoming claim at an
/// evaluation-trace level, the opening payloads, `ζ_batch`, the nonce and
/// the root.
pub(crate) struct Head<V> {
    pub traced: Option<Traced<V>>,
    pub openings: Vec<Vec<V>>,
    pub zeta: V,
    pub nonce: V,
    pub root: V,
}

/// `verify::tensor` of the claim `w̃(point) = value` at a trace level of
/// ring `d_a` and block length `m` — a fold's or the terminal's:
/// `(1 − r₀)·S₀ + r₀·S₁ = v`, the partials absorbed, `η`, the rounds from
/// `tensor_claim`, and `θ = tensor_factor(r[1..], ρ, η)`, held nonzero. The
/// partials are read as their four lanes, which are the coordinates the
/// claim needs. Its data: the four lanes, then the rounds.
pub fn tensor<B: Builder>(
    b: &mut B,
    (d_a, m): (usize, usize),
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    point: &[B::V],
    value: B::V,
) -> Traced<B::V> {
    let s = b.append_load(sp, tags::PCS_MESSAGE, cur.take(4), 4);
    let iota = b.constant(IOTA);
    let s0 = b.muladd(s[1], iota, s[0]);
    let s1 = b.muladd(s[3], iota, s[2]);
    let claimed = bit(b, point[0], s0, s1);
    b.assert_eq(claimed, value, PARTIALS);
    let eta = b.challenge(sp, tags::PCS_CHALLENGE);
    // `row_u = S_{u,0} + ι·S_{u,1}`, batched by `η`.
    let row0 = b.muladd(iota, s[2], s[0]);
    let row1 = b.muladd(iota, s[3], s[1]);
    let claim = bit(b, eta, row0, row1);
    let (rounds, rho) = absorb_rounds(b, sp, cur, point.len() - 1, 2);
    let fin = replay(b, &rounds, &rho, claim);
    let theta = tensor_factor(b, &point[1..], &rho, eta);
    b.inv(theta, VANISHES);
    let lp = log2(d_a / 2);
    let log_m = log2(m);
    Traced {
        rho_pack: rho[..lp].to_vec(),
        rho_pos: rho[lp..lp + log_m].to_vec(),
        rho_blk: rho[lp + log_m..].to_vec(),
        theta,
        value: fin,
    }
}

/// `A_η(ρ)` (`verify::tensor_factor`). `e = Π_j eq(r_j ⊗ 1, 1 ⊗ ρ_j)` in
/// `E ⊗ E` is `1 ⊗ e₀ + ι ⊗ e₁`; the two maps `a ⊗ c ↦ a·c` and `a ⊗ c ↦
/// ā·c` send it to `P = eq(r, ρ) = e₀ + ι·e₁` and `P̄ = eq(r̄, ρ) = e₀ − ι·e₁`,
/// so `e₀ = (P + P̄)/2`, `e₁ = (P − P̄)·ι/4`, and the factor is
/// `(1 − η)·e₀ + η·e₁`.
fn tensor_factor<B: Builder>(b: &mut B, r: &[B::V], rho: &[B::V], eta: B::V) -> B::V {
    let p = eq_eval(b, r, rho);
    let bars: Vec<B::V> = r.iter().map(|&x| conj(b, x)).collect();
    let pb = eq_eval(b, &bars, rho);
    let half = konst(b, HALF);
    let quarter_iota = b.constant(IOTA * Fp2::from(HALF * HALF));
    let sum = b.add(p, pb);
    let e0 = b.mul(sum, half);
    let diff = b.sub(p, pb);
    let e1 = b.mul(diff, quarter_iota);
    bit(b, eta, e0, e1)
}

/// A fold's messages to its root challenge, `(point, value)` its incoming
/// claim.
pub(crate) fn head<B: Builder>(
    b: &mut B,
    plan: &Plan,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    (point, value): (&[B::V], B::V),
) -> Head<B::V> {
    // 0. The tensor reduction of an evaluation-trace level's one claim.
    let traced = plan.traced().map(|_| {
        let l = plan.level();
        tensor(b, (l.d_a, l.m), sp, cur, point, value)
    });
    // 1. The opening payloads, every one before any challenge of the fold.
    let open_len = plan.open_len();
    let openings = (0..plan.layout.opens.len())
        .map(|_| payload(b, sp, cur, open_len))
        .collect();
    // 2. The batching weight over every claim, drawn for more than one.
    let zeta = match plan.claims() > 1 && traced.is_none() {
        true => b.challenge(sp, tags::PCS_CHALLENGE),
        false => b.one(),
    };
    // 3. The nonce, below `NONCES = 2^8`, then the root.
    let nonce = b.append_load(sp, tags::PCS_MESSAGE, cur.take(1), 1)[0];
    b.bound(nonce, pcs_verify::params::NONCES.ilog2(), NONCE);
    let root = b.challenge(sp, tags::PCS_CHALLENGE);
    Head {
        traced,
        openings,
        zeta,
        nonce,
        root,
    }
}

/// The range tree's result (`verify::RangeOut`): `r_virt`, `s̃(r_virt)` and,
/// on the Euclidean route, `z̃_int(r_virt)`.
pub(crate) struct RangeOut<V> {
    pub point: Vec<V>,
    pub s: V,
    pub z: Option<V>,
}

/// `verify::range`: every stage's rounds over the witness's cube from `τ₀`,
/// the norm on the Euclidean route joining the last stage, each stage's
/// claims absorbed and its last value held to `eq·node_sum`.
fn range<B: Builder>(
    b: &mut B,
    plan: &Plan,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    tau0: &[B::V],
) -> RangeOut<B::V> {
    let l = plan.level();
    let stages = plan.stages();
    let mut point = tau0.to_vec();
    let mut claims = vec![b.zero()];
    let mut out = None;
    for (i, &(fan, want)) in stages.iter().enumerate() {
        let last = i + 1 == stages.len();
        let lambda = match i {
            0 => b.one(),
            _ => b.challenge(sp, tags::PCS_CHALLENGE),
        };
        let mut claim = node_sum(b, &claims, 1, lambda);
        let mut zeta = None;
        if let (true, Some(s_max)) = (last, l.s_max) {
            let norm = b.append_load(sp, tags::PCS_MESSAGE, cur.take(1), 1)[0];
            at_most(b, norm, s_max, NORM);
            let z = b.challenge(sp, tags::PCS_CHALLENGE);
            claim = b.muladd(z, norm, claim);
            zeta = Some(z);
        }
        let deg = (fan + 1).max(2);
        let (rounds, next) = absorb_rounds(b, sp, cur, tau0.len(), deg);
        let fin = replay(b, &rounds, &next, claim);
        let stage = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2 * want), want);
        let children: Vec<B::V> = match last {
            true => (0..1u64 << (l.log_b - 1))
                .map(|j| {
                    let k = konst(b, Fp::from_u64(j * (j + 1)));
                    b.sub(stage[0], k)
                })
                .collect(),
            false => stage.clone(),
        };
        let e = eq_eval(b, &point, &next);
        let ns = node_sum(b, &children, fan, lambda);
        let mut expect = b.mul(e, ns);
        if let Some(z) = zeta {
            let sq = b.mul(stage[1], stage[1]);
            expect = b.muladd(z, sq, expect);
        }
        b.assert_eq(fin, expect, RANGE);
        if last {
            out = Some(RangeOut {
                point: next.clone(),
                s: stage[0],
                z: l.s_max.map(|_| stage[1]),
            });
        }
        point = next;
        claims = stage;
    }
    out.expect("a range tree has a stage")
}

/// What a fold reads from its successor on (items 4–7 of
/// `docs/spec/pcs.md` §4).
pub(crate) struct Tail<V> {
    pub successor: Successor<V>,
    pub alpha: V,
    pub tau1: Vec<V>,
    pub range: RangeOut<V>,
    pub eta: V,
    pub zeta_bin: V,
    pub gamma: V,
    pub r2: Vec<V>,
    pub fused: [V; 2],
    pub value: V,
    sigma: V,
    claim: Claim<V>,
    scan: V,
}

/// A fold's messages from its successor on: the successor's payloads,
/// chained; `α`, `τ₀`, `τ₁`; the range tree; `η_norm`, `ζ_bin`, `γ`; the
/// fused sumcheck to `r₂` and `w̃(r₂)`; `σ_S`; and the scan to `(ρ, s)`,
/// replayed from `σ_S`. Under Akita-G, whose folds run in one list, the
/// successor's lanes are passed on, and there is no `σ_S` message and no
/// scan (`docs/spec/pcs.md` §9).
pub(crate) fn tail<B: Builder>(
    b: &mut B,
    plan: &Plan,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
) -> Tail<B::V> {
    let l = plan.level();
    let g = plan.schedule.profile == Profile::G;
    // 4. The successor: its class, padding included, is the next input.
    let (count, each) = plan.successor();
    let successor = match plan.terminal_next() {
        _ if g => Successor::Lanes((0..count).flat_map(|_| payload(b, sp, cur, each)).collect()),
        // The terminal's images: absorbed where they lie, no value read,
        // and the transcript's states around them passed on.
        true => {
            let held = b.fresh();
            let before = b.save(core::mem::replace(sp, held));
            assert_eq!(
                (before.absorbed, before.squeezed),
                SUCCESSOR_AT,
                "a fold's successor follows its root challenge"
            );
            let mut s = b.restore(&before);
            let at = cur.take(count * each);
            for i in 0..count {
                b.append_ram(&mut s, tags::PCS_MESSAGE, at.lane(i * each), each);
            }
            let after = b.save(s);
            *sp = b.restore(&after);
            Successor::States(before.lanes, after.lanes)
        }
        false => {
            let mut lanes = Vec::with_capacity(count * each);
            for _ in 0..count {
                lanes.extend(payload(b, sp, cur, each));
            }
            Successor::Chain(chain(b, &lanes))
        }
    };
    // 5. α, τ₀, τ₁, the range tree.
    let alpha = b.challenge(sp, tags::PCS_CHALLENGE);
    let tau0 = challenges(b, sp, plan.mu());
    let tau1 = challenges(b, sp, plan.tau1());
    let range = range(b, plan, sp, cur, &tau0);
    let eta = match l.s_max {
        Some(_) => b.challenge(sp, tags::PCS_CHALLENGE),
        None => b.zero(),
    };
    let zeta_bin = match l.compress {
        true => b.challenge(sp, tags::PCS_CHALLENGE),
        false => b.zero(),
    };
    let gamma = b.challenge(sp, tags::PCS_CHALLENGE);
    // 6. The fused sumcheck, kept as a map of its claim, and `w̃(r₂)`.
    let (rounds, r2) = absorb_rounds(b, sp, cur, plan.mu(), 3);
    let fused = affine(b, &rounds, &r2);
    let value = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    // 7. `σ_S`, absorbed before the check that reads it and before the
    // scan's first challenge; the scan's rounds, then `s`.
    let (sigma, rho, s, scan) = match g {
        true => (b.zero(), Vec::new(), b.zero(), b.zero()),
        false => {
            let sigma = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
            let (rounds, rho) = absorb_rounds(b, sp, cur, SETUP_VARS, 2);
            let s = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
            let scan = replay(b, &rounds, &rho, sigma);
            (sigma, rho, s, scan)
        }
    };
    Tail {
        successor,
        alpha,
        tau1,
        range,
        eta,
        zeta_bin,
        gamma,
        r2,
        fused,
        value,
        sigma,
        claim: Claim { rho, s },
        scan,
    }
}

/// A payload list's chain (`docs/spec/recursion.md` §3.5), the list one
/// fold makes and the next reads: one link, `seal(LIST, 0 ++ lanes)`.
pub fn chain<B: Builder>(b: &mut B, lanes: &[B::V]) -> Digest<B::V> {
    let mut all: Vec<Lane<B::V>> = Vec::with_capacity(RATE + lanes.len());
    all.extend((0..RATE).map(|_| Lane::Const(Fp::ZERO)));
    all.extend(lanes.iter().map(|&x| Lane::Base(x)));
    seal_lanes(b, seal::LIST, &all)
}

/// [`chain`] of the `n` lanes at `at`, absorbed into the seal where they
/// lie, as the ledger's record is (`docs/spec/recursion.md` §6.4 item 5):
/// the same message and seal, and no op to move a value to the sponge. With
/// `load`, the lanes are returned as base values too, each word touched
/// once (`docs/spec/rx.md` §2.5); without, read as no value.
pub fn chain_at<B: Builder>(b: &mut B, at: At, n: usize, load: bool) -> (Vec<B::V>, Digest<B::V>) {
    let mut head = vec![
        Lane::Const(Fp::from_u64(tags::NODE_SEAL)),
        Lane::Const(Fp::from_u64((1 + RATE + n) as u64)),
        Lane::Const(Fp::from_u64(seal::LIST)),
    ];
    head.extend((0..RATE).map(|_| Lane::Const(Fp::ZERO)));
    let mut sp = b.fresh();
    b.absorb(&mut sp, &head);
    let lanes = match load {
        true => b.absorb_load(&mut sp, at, n),
        false => {
            b.absorb_ram(&mut sp, at, n);
            Vec::new()
        }
    };
    (lanes, b.digest(sp))
}

/// Blocks `[first, first + n)`'s challenges in `family`: `c_λ(α)` and, at
/// a packing level, `c_λ(α^stride)` (paper (114)); at a trace level — a
/// later fold's or the terminal's — the one value twice. A coordinate that
/// refuses the nonce refuses the call.
pub fn block_challenges<B: Builder>(
    b: &mut B,
    (family, method, stride): (pcs_verify::sample::Family, Method, usize),
    alpha: B::V,
    root: B::V,
    nonce: B::V,
    first: usize,
    n: usize,
) -> Vec<(B::V, B::V)> {
    let at_alpha = b.chal_powers(family, alpha);
    let ladder = match method {
        Method::Pack => {
            let x = pow(b, alpha, stride as u64);
            Some(b.chal_powers(family, x))
        }
        Method::Trace => None,
    };
    (first..first + n)
        .map(|i| {
            let i = u32::try_from(i).expect("a fold's blocks are below 2^32");
            let c = b.chal_eval(root, nonce, i, &at_alpha, REFUSES);
            let ch = match &ladder {
                Some(p) => b.chal_eval(root, nonce, i, p, REFUSES),
                None => c,
            };
            (c, ch)
        })
        .collect()
}

// -- a group's claims and link, the fused close ----------------------------------

/// The claims of group `g` at its point: `pack_claims`' segments of the
/// point and each column's weight `ζ^a` and value.
pub(crate) fn pack<B: Builder>(
    b: &mut B,
    plan: &Plan,
    g: usize,
    zeta: B::V,
    point: &[B::V],
    values: &[B::V],
) -> Open<B::V> {
    let l = plan.parts()[g].0.clone();
    let log_stride = log2(l.stride());
    let lo = log_stride + log2(l.family.dim);
    let log_m = log2(l.m);
    let mut w = pow(b, zeta, plan.first_claim[g] as u64);
    let mut claims = Vec::with_capacity(values.len());
    for (c, &v) in values.iter().enumerate() {
        claims.push((w, v));
        if c + 1 < values.len() {
            w = b.mul(w, zeta);
        }
    }
    Open::Pack {
        r_pack: point[..log_stride].to_vec(),
        r_tail: point[log_stride..lo].to_vec(),
        r_pos: point[lo..lo + log_m].to_vec(),
        r_blk: point[lo + log_m..].to_vec(),
        claims,
    }
}

/// The digest of a commitment of no column (`docs/spec/proof.md` §10.1):
/// an empty message under its tag.
fn empty_digest<B: Builder>(b: &mut B, kind: usize) -> Digest<B::V> {
    let d = verifier_core::commitment_digest(
        COMMITMENT_TAGS[kind],
        &pcs_verify::Commitment(Vec::new()),
    );
    d.map(|x| konst(b, x))
}

/// `acc` plus every part of `parts`.
pub(crate) fn sum_into<B: Builder, K>(b: &mut B, acc: B::V, parts: &[(K, B::V)]) -> B::V {
    parts.iter().fold(acc, |a, &(_, x)| b.add(a, x))
}

/// The claim chain's next link (`docs/spec/recursion.md` §4.3 item 2, §3.5,
/// §5.1 item 4): `χ′ = seal(LINK, χ ++ [s, κ, d_M, d_W, d_S, u, values])`,
/// `s` the shard's position, `κ` its kind's four lanes `[v, |M|, |W|, |S|]`,
/// constants of the program, the digests by group — a group of no column's
/// the empty commitment's — and `u` and the values two lanes each. `SHARD`
/// makes the producer's link of the same lanes, `κ` its `(f, h)`'s;
/// `GROUP(κ)` extends the consumer's with what it read and its `κ`
/// (`node::batch`). Without `κ`, two kinds alike in variables, column total
/// and every commitment's payload count could trade columns between
/// commitments.
pub fn claim_link<B: Builder>(
    b: &mut B,
    chi: &Digest<B::V>,
    s: B::V,
    kind: &Kind,
    read: &Read<B::V>,
) -> Digest<B::V> {
    let mut lanes: Vec<Lane<B::V>> = chi.iter().map(|&x| Lane::Base(x)).collect();
    lanes.push(Lane::Base(s));
    lanes.extend(kind.lanes().map(Lane::Const));
    for kind in 0..3 {
        let d = match read.digests.iter().find(|(k, _)| *k == kind) {
            Some((_, d)) => *d,
            None => empty_digest(b, kind),
        };
        lanes.extend(d.iter().map(|&x| Lane::Base(x)));
    }
    lanes.extend(read.point.iter().chain(&read.values).map(|&x| Lane::Ext(x)));
    seal_lanes(b, seal::LINK, &lanes)
}

/// The fused sumcheck's last check: `A + B·claim = v·(m_local + σ_S) +
/// κ̃·v·(v + 1)`.
pub(crate) fn close<B: Builder>(
    b: &mut B,
    fused: [B::V; 2],
    claim: B::V,
    v: B::V,
    local: B::V,
    sigma: B::V,
    kappa: B::V,
) {
    let fin = b.muladd(fused[1], claim, fused[0]);
    let m = b.add(local, sigma);
    let one = b.one();
    let v1 = b.add(v, one);
    let vv = b.mul(v, v1);
    let kv = b.mul(kappa, vv);
    let expect = b.muladd(v, m, kv);
    b.assert_eq(fin, expect, FUSED);
}

// -- FOLD -----------------------------------------------------------------------

/// `FOLD(h)`: level `h ≥ 1` of the tail, whole (`pcs_verify::verify`'s
/// `fold` of its one group). It reads its input payloads, the successor of
/// the fold before it, against `prev`'s chain; then its messages — at an
/// evaluation-trace level first the tensor reduction of `prev`'s claim —
/// and holds the range tree, the fused sumcheck and the scan to their last
/// values, with every block's challenge, evaluated at `α` once it is drawn
/// (a coordinate that refuses the nonce refuses the call, as natively).
/// Passes on its claim and its successor's chain, and returns its setup
/// claim.
///
/// Its data: the input payloads, then its messages in transcript order — at
/// a trace level the tensor reduction's partials and rounds; the opening
/// payloads; the nonce; the successor's payloads; each range stage's rounds
/// and claims, the norm before the last on the Euclidean route; the fused
/// rounds and `w̃(r₂)`; `σ_S`, the scan's rounds and `s`.
pub fn fold<B: Builder>(
    b: &mut B,
    plan: &Plan,
    sp: &mut B::Sponge,
    prev: &Passed<B::V>,
    cur: &mut Cursor,
) -> (Passed<B::V>, Claim<B::V>) {
    assert!(plan.h >= 1, "FOLD is a later level's");
    let l = plan.level().clone();
    // The input: the predecessor's successor, held to its chain.
    let (count, len) = plan.inputs(0)[0];
    let (input, carried) = chain_at(b, cur.take(count * len), count * len, true);
    b.assert_all_eq(&carried, prev.successor.chain(), CARRY);
    let slices: Vec<Vec<B::V>> = input.chunks(len).map(<[B::V]>::to_vec).collect();
    let h = head(b, plan, sp, cur, (&prev.point, prev.value));
    let t = tail(b, plan, sp, cur);
    let chal = block_challenges(
        b,
        (l.family, l.method, l.stride()),
        t.alpha,
        h.root,
        h.nonce,
        0,
        plan.layout.blocks,
    );
    // The one group's opening: a packing level's one claim, weight 1, at
    // the incoming point; a trace level's after its tensor reduction.
    let open = match &h.traced {
        None => pack(b, plan, 0, h.zeta, &prev.point, &[prev.value]),
        Some(tr) => Open::Trace {
            rho_pack: tr.rho_pack.clone(),
            rho_pos: tr.rho_pos.clone(),
            rho_blk: tr.rho_blk.clone(),
            theta: tr.theta,
            value: tr.value,
        },
    };
    let mut w = Weigh::new(b, plan, t.alpha, &t.r2, &t.tau1, &t.claim.rho);
    let mut parts = w.local_group(b, 0, &chal, &open);
    let norm = l.s_max.map(|_| (t.eta, t.range.point.as_slice()));
    let trace = h.traced.as_ref().map(|_| &open);
    parts.extend(w.local_shared(b, trace, norm));
    let zero = b.zero();
    let local = sum_into(b, zero, &parts);
    let mut target = w.targets_group(b, 0, &slices, &open);
    let opened = w.targets_opening(b, &h.openings);
    target = b.add(target, opened);
    target = b.muladd(t.gamma, t.range.s, target);
    if let Some(z) = t.range.z {
        target = b.muladd(t.eta, z, target);
    }
    let kappa = kappa(b, &plan.layout, &t.range.point, &t.r2, t.gamma, t.zeta_bin);
    close(b, t.fused, target, t.value, local, t.sigma, kappa);
    let mut uses = w.weights_group(b, 0);
    uses.extend(w.weights_shared(b));
    let omega = sum_into(b, zero, &uses);
    let expect = b.mul(t.claim.s, omega);
    b.assert_eq(t.scan, expect, SCAN);
    (
        Passed {
            point: t.r2,
            value: t.value,
            successor: t.successor,
        },
        t.claim,
    )
}
