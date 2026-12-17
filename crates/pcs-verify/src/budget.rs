//! A schedule's Fiat–Shamir budget (`docs/spec/pcs.md` §5.1; paper Def. 9.2):
//! its interactive knowledge error `ε_int` (218) and its extractor's tree
//! `Tree` (220), round by round as the verifier draws them, and the two
//! inequalities every schedule the planner returns meets, (219) and (172).
//!
//! Both checks are integer-only and rounded against the schedule: `ε_int` in
//! units of `2^−191`, each denominator's reciprocal rounded up, against a
//! threshold rounded down; `Tree` a 64-bit mantissa rounded up at every
//! factor, against a polynomial rounded down. A schedule that passes meets
//! the paper's inequalities exactly.

use alloc::vec::Vec;
use core::fmt;

use field::A64_C5;

use crate::params::{
    Method, Profile, Schedule, D_C, LAMBDA_FS, Q_MAX, SETUP_LEN, SETUP_VARS, TREE_DEGREE,
};
use crate::relation::Layout;
use crate::sample::{Family, U192};
use crate::verify::{levels, log2_ceil, tree};

/// `ε_int` is held in units of `2^−SCALE`, the largest power of two below
/// `2^192`: `2^SCALE/|E|` and `2^SCALE/|C_0|` are each about `2^63`.
const SCALE: u32 = 191;

/// A positive number `m·2^e`, `m` in `[2^63, 2^64)`: a product of many
/// integers kept to 64 bits, each step rounded up or down as the caller
/// asks. Two compare as `(e, m)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Approx {
    pub m: u64,
    pub e: i32,
}

impl Approx {
    pub const ONE: Approx = Approx { m: 1 << 63, e: -63 };

    /// `x ≥ 1`, rounded `up` or down to 64 bits.
    pub fn new(x: u128, up: bool) -> Approx {
        debug_assert!(x > 0, "a positive integer");
        let bits = 128 - x.leading_zeros() as i32;
        if bits <= 64 {
            let s = 64 - bits;
            return Approx {
                m: (x << s) as u64,
                e: -s,
            };
        }
        Approx::round(x, bits - 64, up)
    }

    /// `x/2^s` to 64 bits, `x` of `s + 64` bits, rounded `up` or down.
    fn round(x: u128, s: i32, up: bool) -> Approx {
        let low = x & ((1u128 << s) - 1);
        let m = (x >> s) + u128::from(up && low != 0);
        if m == 1 << 64 {
            return Approx {
                m: 1 << 63,
                e: s + 1,
            };
        }
        Approx { m: m as u64, e: s }
    }

    /// `self·o`, rounded `up` or down.
    pub fn mul(self, o: Approx, up: bool) -> Approx {
        let p = u128::from(self.m) * u128::from(o.m);
        let r = Approx::round(p, 64 - p.leading_zeros() as i32, up);
        Approx {
            m: r.m,
            e: r.e + self.e + o.e,
        }
    }

    /// `self^n`, every step rounded `up` or down.
    pub fn pow(self, n: u32, up: bool) -> Approx {
        (0..n).fold(Approx::ONE, |acc, _| acc.mul(self, up))
    }

    /// `self ≤ o`.
    pub fn le(self, o: Approx) -> bool {
        (self.e, self.m) <= (o.e, o.m)
    }

    /// `log₂` of the value, for reports.
    pub fn log2(self) -> f64 {
        f64::from(self.e) + log2(self.m as f64)
    }
}

/// `log₂ x` for a normal `x > 0`, to about `2^−40`, by squaring the
/// mantissa: `no_std` has no `f64::log2`. Reports read it; no check does.
pub fn log2(x: f64) -> f64 {
    let bits = x.to_bits();
    let mut out = ((bits >> 52) & 0x7ff) as f64 - 1023.0;
    let mut m = f64::from_bits((bits & ((1u64 << 52) - 1)) | (1023u64 << 52));
    let mut bit = 1.0;
    for _ in 0..40 {
        m *= m;
        bit /= 2.0;
        if m >= 2.0 {
            m /= 2.0;
            out += bit;
        }
    }
    out
}

/// One schedule's ledger: `ε_int` by denominator, `Tree`, and the explicit
/// length (172) measures `Tree` against.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ledger {
    /// Every term over `|E| = p²`, summed: each fold's claim batching, ring
    /// reduction, row batching, range tree, norm, binariness, relation and
    /// setup sumchecks, and each evaluation-trace receiver's tensor
    /// reduction ((213)–(217)); the terminal's tensor reduction, evaluated
    /// rows (R5) and scan, and the merge (R4, C4). Akita-G has no setup
    /// sumcheck, no merge and the exact terminal, which adds none (§9).
    pub over_e: u128,
    /// Under Akita-G, whose transcript is P2BN254's: each draw's probability
    /// is at most `1 + 2^−63.2` times uniform's ([`Ledger::error`]).
    pub biased: bool,
    /// The fold challenges ((212), (206)): per family, the coordinates drawn
    /// from it, each over its `|C_0|`.
    pub over_shell: Vec<(Family, u128)>,
    /// `Tree(sch)` (220), rounded up.
    pub tree: Approx,
    /// `N_exp(sch)`, in base-field coordinates: the setup prefix, the
    /// root's committed entries and every fold's successor witness, padding
    /// included — every witness the extractor recovers (Thm. 10.29), so at
    /// least `2^µ_max`. The instance's points, values and payloads are left
    /// out: a lower bound.
    pub explicit: u128,
}

/// Why the planner refuses a batch (`docs/spec/pcs.md` §5, §5.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// No shard, a shape out of range, or a rank no table row covers.
    Unplanned,
    /// `(Q_max + 1)·ε_int > 2^−λ_FS` (219).
    Budget(Ledger),
    /// `Tree > N_exp^TREE_DEGREE` (172).
    Tree(Ledger),
}

impl Refusal {
    /// The verifier's refusal (`docs/spec/pcs.md` §7.2).
    pub fn message(&self) -> &'static str {
        match self {
            Refusal::Unplanned => "no table plans the batch",
            Refusal::Budget(_) => "the batch's schedule exceeds the Fiat–Shamir budget",
            Refusal::Tree(_) => "the batch's schedule exceeds the extractor's tree bound",
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Refusal::Unplanned => write!(f, "{}", self.message()),
            Refusal::Budget(l) => write!(
                f,
                "{}: (Q_max + 1)·ε_int = 2^{:.2} > 2^-{LAMBDA_FS} (219), ε_int = 2^{:.2}",
                self.message(),
                -l.fs_bits(),
                -l.error_bits(),
            ),
            Refusal::Tree(l) => write!(
                f,
                "{}: Tree = 2^{:.1} > N_exp^{TREE_DEGREE} = 2^{:.1} (172)",
                self.message(),
                l.tree.log2(),
                l.tree_bound().log2(),
            ),
        }
    }
}

/// `⌈2^SCALE/d⌉`; `None` for a `d` of `2^63` or less, whose terms no
/// budget admits.
fn per_unit(d: U192) -> Option<u128> {
    let scale = U192::from(1u64)
        .checked_shl(SCALE)
        .expect("2^191 is below 2^192");
    let (q, r) = scale.div_rem(d);
    q.to_u128()?.checked_add(u128::from(r != U192::ZERO))
}

/// `|E| = p²`.
fn field_size() -> U192 {
    U192::from(A64_C5)
        .mul_add(A64_C5, 0)
        .expect("p² is below 2^192")
}

/// The rounds tallied so far: their numerators over `|E|`, their fold
/// coordinates by family, and their product of tree factors.
struct Tally {
    over_e: u128,
    over_shell: Vec<(Family, u128)>,
    tree: Approx,
}

impl Tally {
    /// One round charging `charge` over `|E|` and multiplying `Tree` by
    /// `factor`.
    fn round(&mut self, charge: usize, factor: usize) {
        self.over_e += charge as u128;
        self.tree = self.tree.mul(Approx::new(factor as u128, true), true);
    }

    /// `n` sumcheck rounds of degree `degree`: each `(degree + 1)`-special
    /// sound (Thm. 3.7).
    fn sumcheck(&mut self, n: usize, degree: usize) {
        self.over_e += (n * degree) as u128;
        let factor = Approx::new(degree as u128 + 1, true).pow(n as u32, true);
        self.tree = self.tree.mul(factor, true);
    }

    /// An `eq` point of `b` coordinates, multilinear in each: `b` over `|E|`,
    /// and `2^b` to `Tree`, each coordinate its own round — a zero test
    /// over `eq` is not coordinate-wise special sound.
    fn point(&mut self, b: usize) {
        self.sumcheck(b, 1);
    }

    /// The fold challenges, `n` coordinates of `family`'s shell, two values
    /// each: `n` over `|C_0|`, and `1 + n` to `Tree` (Cor. 3.17).
    fn fold(&mut self, family: Family, n: usize) {
        match self.over_shell.iter_mut().find(|(f, _)| *f == family) {
            Some((_, c)) => *c += n as u128,
            None => self.over_shell.push((family, n as u128)),
        }
        self.tree = self.tree.mul(Approx::new(1 + n as u128, true), true);
    }

    /// A tensor reduction of one claim on `2^vars` entries (Thm. 3.12,
    /// (215)): `η` of degree `κ = 1`, then `vars − 1` rounds of degree 2.
    fn tensor(&mut self, vars: usize) {
        self.round(1, 2);
        self.sumcheck(vars.saturating_sub(1), 2);
    }

    /// A scan (R4), or the merge's rounds (C4): `SETUP_VARS` rounds of
    /// degree 2.
    fn scan(&mut self) {
        self.sumcheck(SETUP_VARS, 2);
    }
}

impl Ledger {
    /// The ledger of `s`: every round of its folds and terminal in the
    /// verifier's order (`verify::fold`, `verify::terminal`). A round whose
    /// extraction needs `k` values of a coordinate charges `k − 1` over its
    /// set and multiplies `Tree` by `k`; the ring reduction charges the
    /// paper's `ξ_ring` (210), one more.
    pub fn of(s: &Schedule) -> Ledger {
        let mut t = Tally {
            over_e: 0,
            over_shell: Vec::new(),
            tree: Approx::ONE,
        };
        let mut class = 0;
        let mut explicit = SETUP_LEN as u128
            + s.groups
                .iter()
                .map(|g| g.level.input_len as u128)
                .sum::<u128>();
        for h in 0..s.folds() {
            let parts = s.parts(h);
            let l = parts[0].0;
            let lay = Layout::new(&parts);
            let mu = lay.vars();
            // 0. An evaluation-trace receiver's tensor reduction of its one
            // claim, on its input's entries (215); `N_clm = 1`, so no `ε_grp`.
            if l.method == Method::Trace {
                t.tensor(l.input_len.trailing_zeros() as usize);
            }
            // 1. The root's batching weights (217), `ζ` of degree `Λ − 1`
            // over its claims; level 1's one claim draws none.
            if h == 0 {
                let claims: usize = s
                    .groups
                    .iter()
                    .map(|g| {
                        s.shapes[g.shard].columns[g.commitments.clone()]
                            .iter()
                            .sum::<usize>()
                    })
                    .sum();
                if claims > 1 {
                    t.round(claims - 1, claims);
                }
            }
            // 2. The fold challenges, a coordinate a block (212).
            t.fold(l.family, lay.blocks);
            // 3. `α` over the quotient-lifted rows, `ξ_ring = 2·d_max` (210):
            // `d_A`, or the outer and opening maps' 64.
            let ring = 2 * l.d_a.max(D_C);
            t.round(ring, ring);
            // 4. `τ₀`, the range anchor, and `τ₁`, the row batching (213).
            t.point(mu);
            t.point(log2_ceil(lay.rows()));
            // 5. The range tree (211): from the second stage on a `λ` over
            // the frontier, then `μ` rounds of degree `fan + 1`.
            let counts = levels(l.log_b);
            for (i, &fan) in tree(l.log_b).iter().enumerate() {
                if i > 0 {
                    t.round(counts[i] - 1, counts[i]);
                }
                t.sumcheck(mu, (fan + 1).max(2));
            }
            // 6. `ν = 2` on the Euclidean route: the norm's merge into the
            // last stage and `η_norm`. `β` with compression: `ζ_bin`, and
            // the binary support's anchor `r_virt`, whose rounds the range
            // tree drew, `μ` over `|E|`. `γ`, the relation and range.
            if l.s_max.is_some() {
                t.round(1, 2);
                t.round(1, 2);
            }
            if l.compress {
                t.round(1 + mu, 2);
            }
            t.round(1, 2);
            // 7. The fused sumcheck, then Akita-R's scan.
            t.sumcheck(mu, 3);
            if s.profile == Profile::R {
                t.scan();
            }
            class = lay.class();
            explicit += class as u128;
        }

        // The terminal on the last fold's successor.
        let tm = &s.terminal;
        t.tensor(class.trailing_zeros() as usize);
        t.fold(tm.family, class.div_ceil(tm.d_a * tm.m));
        // Akita-R's `α_T` and `τ_T`: (159) and (160) at one point,
        // `2d + ⌈log₂ n_A⌉` (R5, packet (C5.1)), and its scan; then the merge
        // of the proof's `J = F + 1` claims (C4.1): `ζ` of degree `J − 1`,
        // then its rounds.
        if s.profile == Profile::R {
            t.round(2 * tm.d_a, 2 * tm.d_a);
            t.point(log2_ceil(tm.n_a));
            t.scan();
            let claims = s.folds() + 1;
            t.round(claims - 1, claims);
            t.scan();
        }

        Ledger {
            over_e: t.over_e,
            biased: s.profile == Profile::G,
            over_shell: t.over_shell,
            tree: t.tree,
            explicit,
        }
    }

    /// `ε_int` in units of `2^−191`, rounded up; `None` from `2^128` units,
    /// `2^−63`, past every budget. Biased, the terms over `|E|` are raised by
    /// `2^−63`, above P2BN254's `2^−63.2` (`docs/spec/transcript.md` §6.3);
    /// its coordinates are exactly uniform (§2).
    pub fn error(&self) -> Option<u128> {
        let mut e = self.over_e.checked_mul(per_unit(field_size())?)?;
        if self.biased {
            e += (e >> 63) + 1;
        }
        self.over_shell.iter().try_fold(e, |acc, (f, n)| {
            acc.checked_add(n.checked_mul(per_unit(f.size())?)?)
        })
    }

    /// `⌊2^(191 − λ_FS)/(Q_max + 1)⌋`: the most [`Ledger::error`] (219)
    /// admits.
    pub fn threshold() -> u128 {
        let top = U192::from(1u64)
            .checked_shl(SCALE - LAMBDA_FS)
            .expect("below 2^192");
        top.div_rem(U192::from(Q_MAX + 1))
            .0
            .to_u128()
            .unwrap_or(u128::MAX)
    }

    /// `N_exp^TREE_DEGREE`, rounded down: the most `Tree` (172) admits.
    pub fn tree_bound(&self) -> Approx {
        Approx::new(self.explicit, false).pow(TREE_DEGREE, false)
    }

    /// (219), then (172).
    pub fn check(self) -> Result<(), Refusal> {
        if self.error().is_none_or(|e| e > Ledger::threshold()) {
            return Err(Refusal::Budget(self));
        }
        if !self.tree.le(self.tree_bound()) {
            return Err(Refusal::Tree(self));
        }
        Ok(())
    }

    /// `ε_int` as a float, for reports; the checks read [`Ledger::error`].
    pub fn epsilon(&self) -> f64 {
        let float = |d: U192| {
            d.0.iter().rev().fold(0.0, |acc, &limb| {
                acc * 18_446_744_073_709_551_616.0 + limb as f64
            })
        };
        let bias = 1.0 + f64::from(u8::from(self.biased)) / 9_223_372_036_854_775_808.0;
        self.over_shell.iter().fold(
            bias * self.over_e as f64 / float(field_size()),
            |acc, (f, n)| acc + *n as f64 / float(f.size()),
        )
    }

    /// `−log₂ ε_int`, for reports.
    pub fn error_bits(&self) -> f64 {
        -log2(self.epsilon())
    }

    /// `−log₂((Q_max + 1)·ε_int)`, the paper's `λ_FS^eff` (225), for
    /// reports.
    pub fn fs_bits(&self) -> f64 {
        self.error_bits() - log2(Q_MAX as f64 + 1.0)
    }

    /// (219)'s margin in bits, `λ_FS^eff − λ_FS`.
    pub fn fs_margin(&self) -> f64 {
        self.fs_bits() - f64::from(LAMBDA_FS)
    }

    /// (172)'s margin in bits, `log₂(N_exp^TREE_DEGREE/Tree)`.
    pub fn tree_margin(&self) -> f64 {
        self.tree_bound().log2() - self.tree.log2()
    }
}
