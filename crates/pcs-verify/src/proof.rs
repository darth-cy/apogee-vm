//! An opening proof's messages, in transcript order. `docs/spec/pcs.md` §7.
//! Every length is fixed by the schedule, which the verifier checks before it
//! reads a message; the wire forms are `verifier_core::wire`'s.

use alloc::vec::Vec;

use field::{Fp, Fp2};

/// A commitment: per outer slice, its payload — the second compression map's
/// image, [`crate::params::D_F2`] field elements (paper (46)).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Commitment(pub Vec<Vec<Fp>>);

/// One sumcheck round: the round polynomial at `0, 2, 3, …, degree`; the
/// verifier recovers its value at 1 from the running claim.
pub type Round = Vec<Fp2>;

/// The tensor reduction of an evaluation-trace level (paper §3.7, §5.2): the
/// column partials `S₀, S₁`, then the degree-2 sumcheck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tensor {
    pub partials: [Fp2; 2],
    pub rounds: Vec<Round>,
}

/// One stage of the digit range tree (paper §6.1): its rounds, then the claims
/// it leaves — the next level's node values, or at the leaves `s̃(r_virt)`
/// and, on the Euclidean route, `z̃_int(r_virt)` (paper (91)).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage {
    pub rounds: Vec<Round>,
    pub claims: Vec<Fp2>,
}

/// One fold (paper Fig. 4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fold {
    /// Evaluation-trace levels only.
    pub tensor: Option<Tensor>,
    /// The opening payloads, one per opening slice `σ` in order: compressed,
    /// or the raw image `D·ê_σ`.
    pub opening: Vec<Vec<Fp>>,
    pub nonce: u32,
    /// The successor's payloads, one per slice; at the final fold, every
    /// terminal block's inner image `t_i = A_term·s_i` (paper §8.2, R6).
    pub successor: Vec<Vec<Fp>>,
    /// The squared response norm, on the Euclidean route (paper (83)).
    pub norm: Option<Fp>,
    pub range: Vec<Stage>,
    pub fused: Vec<Round>,
    /// `w̃(r₂)`, the claim passed on.
    pub value: Fp2,
    /// `σ_S`, the setup's part of the fused sumcheck's weight, and its scan.
    pub setup: Scan,
}

/// A scan (`docs/spec/pcs.md` §4.1), the wire's `Setup`: `σ`, a sum over the
/// setup prefix under a public weight, `Σ_p S[p]·ω(p)`; the setup sumcheck's
/// [`crate::params::SETUP_VARS`] rounds of degree 2, round `j` binding
/// variable `j` of `S̃`; and `s`, which claims `S̃(ρ) = s` at their point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scan {
    pub sigma: Fp2,
    pub rounds: Vec<Round>,
    pub s: Fp2,
}

/// The empty scan: zero `σ` and `s`, no round.
impl Default for Scan {
    fn default() -> Scan {
        Scan {
            sigma: Fp2::ZERO,
            rounds: Vec::new(),
            s: Fp2::ZERO,
        }
    }
}

/// The merge of a proof's setup claims (`docs/spec/pcs.md` §7.3), the wire's
/// `merge`: [`crate::params::SETUP_VARS`] rounds of degree 2 for
/// `T* = Σ_x S̃(x)·W̃_ζ(x)`, round `j` binding variable `j` of `S̃`; and `s*`,
/// which claims `S̃(ρ*) = s*` at their point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Merge {
    pub rounds: Vec<Round>,
    pub s: Fp2,
}

/// The empty merge: no round and a zero `s*`.
impl Default for Merge {
    fn default() -> Merge {
        Merge {
            rounds: Vec::new(),
            s: Fp2::ZERO,
        }
    }
}

/// The terminal's response `z` (`docs/spec/pcs.md` §7.2, R7) in one of its
/// two encodings. Either is the same proof: the transcript absorbs `z`'s
/// lanes whichever the wire carries, so one converts to the other
/// (`crate::verify::recode`) and both verify alike.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Response {
    /// v2.0.0's Rice code, the native profile's: each coefficient zigzagged,
    /// `⌊log₂ σ⌋` low bits and the rest in unary, `σ² = S_max/N_z`.
    Rice(Vec<u8>),
    /// The lanes themselves, the node profile's: a node absorbs what it reads.
    Lanes(Vec<Fp>),
}

/// Which of the response's encodings a proof carries (R7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    /// Rice-coded, the shorter: for a verifier that runs natively.
    Native,
    /// In lanes: for a recursion node.
    Node,
}

/// The evaluated terminal (paper §8.2; `docs/spec/pcs.md` §7.2, R5–R7), whose
/// inner images the final fold sent: every partial, the nonce, the response,
/// the quotients of (159) and (160), and the scan of (159)'s `A_term` part;
/// then the merge of the proof's setup claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terminal {
    pub tensor: Tensor,
    /// Every block's partial `e_i` (R6).
    pub partials: Vec<Vec<Fp>>,
    pub nonce: u32,
    pub response: Response,
    /// `r_k` for each row `k < n_A` of (159), then `r_e` for (160): each the
    /// `d − 1` coefficients of the row's exact quotient by `X^d + 1`.
    pub quotients: Vec<Vec<Fp>>,
    /// `σ_T`, (159)'s `A_term` part at `α_T` under the row weights, and its
    /// scan.
    pub setup: Scan,
    pub merge: Merge,
}

/// An opening proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub folds: Vec<Fold>,
    pub terminal: Terminal,
}

/// The empty opening: no fold and a zero terminal, which every schedule
/// refuses. What a proof refused before its opening may carry.
impl Default for Proof {
    fn default() -> Proof {
        Proof {
            folds: Vec::new(),
            terminal: Terminal {
                tensor: Tensor {
                    partials: [Fp2::ZERO; 2],
                    rounds: Vec::new(),
                },
                partials: Vec::new(),
                nonce: 0,
                response: Response::Rice(Vec::new()),
                quotients: Vec::new(),
                setup: Scan::default(),
                merge: Merge::default(),
            },
        }
    }
}
