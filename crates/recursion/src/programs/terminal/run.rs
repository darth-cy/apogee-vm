//! The terminal's and the merges' data for the node's native run
//! (`docs/spec/recursion.md` §6.2, §6.5): `TERMINAL`'s after an opening's
//! folds, its response's walk's and `MERGE`'s of two setup claims, each
//! call's laid out here from a `pcs_verify` proof after the state the calls
//! before it left, where the node's blobs hold it.
//!
//! As `opening::run`'s, the plan refuses, before the call and with
//! `pcs_verify::verify`'s class and message, a message whose count or length
//! is not its schedule's. The node reads the response's lanes: the Rice-coded
//! response is laid out as the lanes it encodes (`verify::response`), and
//! what that refuses is refused with `verify`'s message. Every value the proof
//! carries is the programs' to check.
//!
//! No native verifier merges two claims as a node does: [`merge_transcript`]
//! is the transcript a merge of two claims is proved in, and `setup::merge`
//! over it is `MERGE`'s counterpart.

use constants::transcript_tags::CLAIM_MERGE;
use field::Fp;
use pcs_verify::params::SETUP_VARS;
use pcs_verify::proof::{Merge, Terminal};
use pcs_verify::verify::response;
use pcs_verify::SetupClaim;
use transcript::Transcript;

use super::Term;
use crate::programs::open::run::Refusal;
use crate::programs::opening::run::{check, degrees, refused, Lay};
use crate::programs::response::{last_lanes, pieces, walk_lanes, SPLIT_BITS};

/// The response's lanes as the node reads them (R7): the `⌈N_z/k⌉` lanes its
/// Rice `code` encodes.
fn lanes_of(term: &Term, code: &[u8]) -> Result<Vec<Fp>, Refusal> {
    Ok(response(&term.tm, code).map_err(refused)?.1)
}

/// Each lane's `k` fields of `w` bits, lowest first: the hints the walk
/// holds a lane of fields below 16 bits to (`programs::response`). A lane
/// with a bit past its fields has no fields that recompose it, and is
/// refused there.
pub fn fields(term: &Term, packed: &[Fp]) -> Vec<Fp> {
    let (w, k, _) = term.lanes();
    let mask = (1u64 << w) - 1;
    packed
        .iter()
        .flat_map(|lane| {
            let v = lane.to_u64();
            (0..k).map(move |i| Fp::from_u64((v >> (w as usize * i)) & mask))
        })
        .collect()
}

/// The response's walk's data, a call's each: its lanes, then, for a field
/// below 16 bits, their fields, the bulk pieces' then the end's
/// (`programs::response`).
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
pub fn lay_walk(term: &Term, p: &Terminal) -> Result<Vec<Vec<Fp>>, Refusal> {
    let packed = lanes_of(term, &p.response)?;
    let (bits, k, _) = term.lanes();
    let (bulk, r) = pieces(term.tm.m, k);
    let mut out = Vec::with_capacity(bulk.len() + 1);
    let mut at = 0;
    for n in bulk.into_iter().chain([last_lanes(k, r)]) {
        let lanes = &packed[at..at + n];
        let mut data = lanes.to_vec();
        if bits < SPLIT_BITS {
            data.extend(fields(term, lanes));
        }
        debug_assert_eq!(data.len(), walk_lanes(bits, n));
        out.push(data);
        at += n;
    }
    assert_eq!(at, packed.len(), "the walk reads every lane");
    Ok(out)
}

/// The node's `TERMINAL`'s data in its program's order — the images, then
/// its messages — each count and length held to the terminal's as
/// `verify::terminal` holds them, in its order; the response's lanes, but not
/// their fields, which the walk reads ([`lay_walk`]).
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
pub fn lay_split(
    term: &Term,
    images: &[Vec<Fp>],
    p: &Terminal,
    w: &mut Lay,
) -> Result<(), Refusal> {
    let tm = &term.tm;
    let (d, blocks) = (tm.d_a, term.blocks());
    check(
        images.len() == blocks && images.iter().all(|i| i.len() == tm.n_a * d),
        "the terminal's inner images have the wrong shape",
    )?;
    for image in images {
        w.lanes(image);
    }
    check(
        p.tensor.rounds.len() + 1 == term.vars(),
        "the tensor reduction has the wrong rounds",
    )?;
    degrees(&p.tensor.rounds, 2)?;
    w.exts(&p.tensor.partials);
    w.rounds(&p.tensor.rounds);
    check(
        p.partials.len() == blocks,
        "the terminal has the wrong partials",
    )?;
    check(
        p.partials.iter().all(|e| e.len() == d),
        "a terminal partial has the wrong length",
    )?;
    for e in &p.partials {
        w.lanes(e);
    }
    w.lanes(&[Fp::from_u64(p.nonce.into())]);
    w.lanes(&lanes_of(term, &p.response)?);
    check(
        p.quotients.len() == tm.n_a + 1,
        "the terminal has the wrong quotients",
    )?;
    check(
        p.quotients.iter().all(|r| r.len() == d - 1),
        "a terminal quotient has the wrong length",
    )?;
    for r in &p.quotients {
        w.lanes(r);
    }
    w.exts(&[p.setup.sigma]);
    check(
        p.setup.rounds.len() == SETUP_VARS,
        "the setup sumcheck has the wrong rounds",
    )?;
    degrees(&p.setup.rounds, 2)?;
    w.rounds(&p.setup.rounds);
    w.exts(&[p.setup.s]);
    Ok(())
}

/// A merge's data, its `n` rounds and `s*`, held as `setup::merge` holds
/// them.
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
pub fn lay_merge(n: usize, p: &Merge, w: &mut Lay) -> Result<(), Refusal> {
    check(p.rounds.len() == n, "the merge has the wrong rounds")?;
    degrees(&p.rounds, 2)?;
    w.rounds(&p.rounds);
    w.exts(&[p.s]);
    Ok(())
}

/// The transcript a merge of `next` into `running` runs in
/// (`docs/spec/recursion.md` §4.5): fresh, after `CLAIM_MERGE`
/// `[ρ_a, s_a, ρ_b, s_b]`. A prover continues it with `pcs::setup::merge`
/// of `[running, next]`.
pub fn merge_transcript<const N: usize>(
    running: &SetupClaim<N>,
    next: &SetupClaim<N>,
) -> Transcript {
    let mut xs = Vec::with_capacity(2 * (N + 1));
    for c in [running, next] {
        xs.extend_from_slice(&c.rho);
        xs.push(c.s);
    }
    let mut t = Transcript::new();
    t.append_ext(CLAIM_MERGE, &xs);
    t
}
