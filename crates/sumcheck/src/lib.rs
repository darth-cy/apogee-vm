#![no_std]
//! The proof format of a sumcheck, and the digest tests bind a witness with.
//!
//! [`SumcheckProof`] is the proof of one layer transition in a
//! `gkr_verify::GkrProof`: one cubic per variable, always 4 coefficients, then
//! the values the rounds leave to be checked. GKR's layer sumcheck runs it, in
//! `gkr::prove_sumcheck` and `gkr_verify::verify_sumcheck` (`docs/spec/gkr.md`
//! §5; the round format is `docs/spec/primitives.md` §3).
//!
//! [`witness_digest`] and [`absorb_witness_digest`] bind a witness's columns to
//! a transcript before any challenge is drawn over them. Tests that run GKR
//! directly use them; no proof path does. The digest is a hash, not a
//! commitment.

extern crate alloc;

use alloc::vec::Vec;

use constants::transcript_tags;
use field::{Fp, Fp2};
use poly::MultilinearPoly;
use transcript::{Digest, Transcript};

// ---------------------------------------------------------------------------
// Proof shape
// ---------------------------------------------------------------------------

/// A sumcheck's proof. Its shape is fixed by the number of variables and of
/// inputs alone: one cubic per variable, always 4 coefficients, and one
/// claimed value per input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumcheckProof {
    /// Round `i`'s cubic in **ascending** coefficient order:
    /// `g(X) = c[0] + c[1] X + c[2] X^2 + c[3] X^3`.
    pub rounds: Vec<[Fp2; 4]>,
    /// Each input's claimed value at the fully bound point, in the order the
    /// caller fixes.
    pub final_evals: Vec<Fp2>,
}

// ---------------------------------------------------------------------------
// Witness binding
// ---------------------------------------------------------------------------

/// The binding digest of a witness's columns, from a sponge of its own so that
/// the protocol transcript never sees the columns.
///
/// The sponge absorbs the column count and the variable count as one framed
/// message, then one length-delimited message per column — columns in
/// the order given, cells in hypercube index order, each a base
/// value. The header pins both counts, so the absorbed stream determines the
/// witness. It ends in `digest()`, never a challenge: the framing tag names
/// scalar messages, and a challenge under it would be the same tag in two
/// kinds.
///
/// Panics unless there is at least one column, every column is a base table
/// and every column has the same number of variables.
pub fn witness_digest(columns: &[MultilinearPoly]) -> Digest {
    assert!(
        !columns.is_empty(),
        "witness_digest: a witness has at least one column"
    );
    let n_vars = columns[0].num_vars();
    for (k, c) in columns.iter().enumerate() {
        assert_eq!(
            c.num_vars(),
            n_vars,
            "witness_digest: column {k} has {} variables, column 0 has {n_vars}",
            c.num_vars()
        );
    }

    let mut sponge = Transcript::new();
    sponge.append_scalars(
        transcript_tags::WITNESS_DIGEST,
        &[
            Fp::from_u64(columns.len() as u64),
            Fp::from_u64(n_vars as u64),
        ],
    );
    for c in columns {
        let cells: Vec<Fp> = (0..c.len()).map(|i| c.get_base(i)).collect();
        sponge.append_scalars(transcript_tags::WITNESS_DIGEST, &cells);
    }
    sponge.digest()
}

/// Bind a witness digest to the protocol transcript. Both sides call this —
/// the prover with [`witness_digest`] of its columns, the verifier with the
/// digest it was handed — so the two cannot disagree about the tag or the
/// framing.
pub fn absorb_witness_digest(t: &mut Transcript, digest: &Digest) {
    t.append_scalars(transcript_tags::WITNESS_DIGEST, digest);
}
