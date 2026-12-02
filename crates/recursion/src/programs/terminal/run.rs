//! The terminal and the merges run natively (`docs/spec/recursion.md` §6.2,
//! §6.5): `TERMINAL` after `opening::run`'s folds, in the batch transcript
//! they leave, and `MERGE` of two setup claims, each a [`Native`] call whose
//! advice is the state the calls before it left — where the node's blobs
//! hold it — then the call's data, laid out here from a `pcs_verify` proof.
//!
//! As `opening::run`'s, the plan refuses, before the call and with
//! `pcs_verify::verify`'s class and message, a message whose count or length
//! is not its schedule's. The node reads the response's lanes: a Rice-coded
//! response is laid out as the lanes it encodes (`verify::recode`), and what
//! that refuses is refused with `verify`'s message. Every value the proof
//! carries is the programs' to check.
//!
//! [`run`], [`opening`] and [`terminal`] run `TERMINAL` as the node does,
//! its response a walk of calls of its own (`docs/spec/recursion.md` §6.4
//! item 2, `programs::response`); [`run_whole`] and [`terminal_whole`] run
//! the whole terminal in one body, the response with it, which the shared
//! walk is held to.
//!
//! No native verifier merges two claims as a node does: [`merge_transcript`]
//! and [`merge_pair_native`] are `MERGE`'s counterpart, the transcript a
//! merge of two claims is proved in and `setup::merge` over it.

use constants::transcript_tags::CLAIM_MERGE;
use field::{Fp, Fp2};
use pcs_verify::params::{Grouping, SETUP_VARS};
use pcs_verify::proof::{Merge, Profile, Proof, Response, Terminal};
use pcs_verify::verify::recode;
use pcs_verify::{Error, Schedule, SetupClaim, Shape, Shard};
use transcript::{Transcript, WIDTH};

use super::{
    merge, merge_pair as merge_pair_body, merge_split, split as split_body,
    terminal as terminal_body, Term,
};
use crate::builder::{Builder, Saved};
use crate::native::{Native, Tape};
use crate::programs::frame::{native_lanes, Cursor};
use crate::programs::open::run::Refusal;
use crate::programs::opening::run::{
    call, check, degrees, refused, run as folds, run_whole as folds_whole, setup_claim,
    sponge_lanes, Folded, Lay,
};
use crate::programs::opening::{Claim, Kind, Passed};
use crate::programs::response::{
    end, last_lanes, piece, pieces, walk_lanes, Deferred, Walk, SPLIT_BITS,
};
use crate::table::names;

/// What `TERMINAL` leaves: the terminal's setup claim `(ρ_T, s_T)`, and the
/// merge of the proof's claims `(ρ*, s*)`, `pcs_verify::verify`'s answer,
/// which `MERGE` takes into the node's running claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ended {
    pub terminal: SetupClaim,
    pub claim: SetupClaim,
}

/// A claim's lanes as a blob holds it: `ρ` then `s`, two lanes a value.
fn lay_claim<const N: usize>(c: &SetupClaim<N>, w: &mut Lay) {
    w.exts(&c.rho);
    w.exts(&[c.s]);
}

/// A claim of `n` variables whose lanes lie at the cursor.
fn load_claim(b: &mut Native, n: usize, cur: &mut Cursor) -> Claim<Fp2> {
    let xs = b.load_ext(cur.take(2 * (n + 1)), n + 1);
    Claim {
        rho: xs[..n].to_vec(),
        s: xs[n],
    }
}

/// The response's lanes as the node reads them (R7): its lanes, `⌈N_z/k⌉` of
/// them, or a Rice code's, recoded.
fn lanes_of(term: &Term, r: &Response) -> Result<Vec<Fp>, Refusal> {
    match r {
        Response::Lanes(packed) => {
            check(
                packed.len() == term.lanes().2,
                "the response has the wrong lanes",
            )?;
            Ok(packed.clone())
        }
        Response::Rice(_) => match recode(&term.tm, r, Profile::Node).map_err(refused)? {
            Response::Lanes(packed) => Ok(packed),
            Response::Rice(_) => unreachable!("a response in the node profile is lanes"),
        },
    }
}

/// Each lane's `k` fields of `w` bits, lowest first: the hints
/// [`super::response`] holds the lanes to. A lane with a bit past its fields
/// has no fields that recompose it, and is refused there.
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

/// The terminal's data in its program's order — the images, then its
/// messages — each count and length held to the terminal's as
/// `verify::terminal` holds them, in its order: the whole terminal's, the
/// response's fields after its lanes.
pub(crate) fn lay_terminal(
    term: &Term,
    images: &[Vec<Fp>],
    p: &Terminal,
    w: &mut Lay,
) -> Result<(), Refusal> {
    lay_terminal_with(term, images, p, w, true)
}

/// The node's `TERMINAL`'s data: [`lay_terminal`]'s but the response's
/// fields, which the walk reads ([`lay_walk`]).
pub(crate) fn lay_split(
    term: &Term,
    images: &[Vec<Fp>],
    p: &Terminal,
    w: &mut Lay,
) -> Result<(), Refusal> {
    lay_terminal_with(term, images, p, w, false)
}

/// The response's walk's data, a call's each: its lanes, then, for a field
/// below 16 bits, their fields, the bulk pieces' then the end's
/// (`programs::response`).
pub(crate) fn lay_walk(term: &Term, p: &Terminal) -> Result<Vec<Vec<Fp>>, Refusal> {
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

fn lay_terminal_with(
    term: &Term,
    images: &[Vec<Fp>],
    p: &Terminal,
    w: &mut Lay,
    with_fields: bool,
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
    let packed = lanes_of(term, &p.response)?;
    w.lanes(&packed);
    if with_fields {
        w.lanes(&fields(term, &packed));
    }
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
pub(crate) fn lay_merge(n: usize, p: &Merge, w: &mut Lay) -> Result<(), Refusal> {
    check(p.rounds.len() == n, "the merge has the wrong rounds")?;
    degrees(&p.rounds, 2)?;
    w.rounds(&p.rounds);
    w.exts(&[p.s]);
    Ok(())
}

/// `TERMINAL` natively as the node runs it, after `folded`, the folds of an
/// opening under `schedule`: in the batch transcript they leave, on the last
/// fold's claim, `images` read as the successor it passed on — the last
/// fold's — and with every fold's setup claim, which its merge takes before
/// the terminal's. The terminal and the merge are one call, the response's
/// walk a call a piece and its end one more, the walk's state and the
/// deferred checks carried through each call's advice. Returns what the
/// terminal leaves, or the first refusal, the plan's or a call's.
pub fn run(
    schedule: &Schedule,
    folded: &Folded,
    images: &[Vec<Fp>],
    p: &Terminal,
) -> Result<Ended, Refusal> {
    let term = Term::new(schedule);
    assert_eq!(folded.claims.len(), term.folds, "a setup claim a fold");
    let mut w = Lay(sponge_lanes(&folded.sponge));
    w.lanes(&native_lanes(&folded.last.lanes()));
    for c in &folded.claims {
        lay_claim(c, &mut w);
    }
    lay_split(&term, images, p, &mut w)?;
    lay_merge(SETUP_VARS, &p.merge, &mut w)?;
    let data = lay_walk(&term, p)?;
    let (pos_a, pos_s) = (folded.sponge.absorbed, folded.sponge.squeezed);
    let mut native = Native::new(Tape::default());
    let (t, walk, deferred) = call(&mut native, "TERMINAL".into(), &w.0, |b, cur| {
        let (sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let last = Passed::load(b, term.vars(), true, cur);
        let mut claims: Vec<Claim<Fp2>> = (0..term.folds).map(|_| Claim::load(b, cur)).collect();
        let (split, mut sp) = split_body(b, &term, sp, &last, cur);
        claims.push(split.claim.clone());
        let (merged, closes) = merge_split(b, &mut sp, &claims, cur);
        let mut d = split.deferred;
        d.merge = closes;
        d.claim = merged;
        let mut walk = split.walk;
        walk.deferred = d.seal(b);
        (split.claim, walk, d)
    })?;
    let m = walk_native(&mut native, &term, walk, &deferred, &data)?;
    Ok(Ended {
        terminal: setup_claim(&t),
        claim: setup_claim(&m),
    })
}

/// The response's walk natively: `RESPONSE(w, n)` a bulk piece, then
/// `RESPONSE_END(w, r)`, each a call over the walk's state, the end's over
/// the deferred checks too, then its data. The end's answer, or the first
/// refusal.
fn walk_native(
    native: &mut Native,
    term: &Term,
    start: Walk<Fp2>,
    deferred: &Deferred<Fp2>,
    data: &[Vec<Fp>],
) -> Result<Claim<Fp2>, Refusal> {
    let (bits, k, _) = term.lanes();
    let (bulk, r) = pieces(term.tm.m, k);
    let mut walk = start;
    for (&n, d) in bulk.iter().zip(data) {
        let mut w = Lay(native_lanes(&walk.lanes()));
        w.lanes(d);
        walk = call(native, names::response(bits, n), &w.0, |b, cur| {
            let mut next = Walk::load(b, cur);
            piece(b, bits, n, &mut next, cur);
            next
        })?;
    }
    let mut w = Lay(native_lanes(&walk.lanes()));
    w.lanes(&native_lanes(&deferred.lanes()));
    w.lanes(data.last().expect("the end's data"));
    call(native, names::response_end(bits, r), &w.0, |b, cur| {
        let mut last = Walk::load(b, cur);
        end(b, bits, r, &mut last, cur)
    })
}

/// `TERMINAL` natively as one body, the response with it, then the merge
/// ([`run`]'s reference): what the walk shares is held to it.
pub fn run_whole(
    schedule: &Schedule,
    folded: &Folded,
    images: &[Vec<Fp>],
    p: &Terminal,
) -> Result<Ended, Refusal> {
    let term = Term::new(schedule);
    assert_eq!(folded.claims.len(), term.folds, "a setup claim a fold");
    let mut w = Lay(sponge_lanes(&folded.sponge));
    w.lanes(&native_lanes(&folded.last.lanes()));
    for c in &folded.claims {
        lay_claim(c, &mut w);
    }
    lay_terminal(&term, images, p, &mut w)?;
    lay_merge(SETUP_VARS, &p.merge, &mut w)?;
    let (pos_a, pos_s) = (folded.sponge.absorbed, folded.sponge.squeezed);
    let mut native = Native::new(Tape::default());
    let (t, m) = call(&mut native, "TERMINAL".into(), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let last = Passed::load(b, term.vars(), true, cur);
        let mut claims: Vec<Claim<Fp2>> = (0..term.folds).map(|_| Claim::load(b, cur)).collect();
        let t = terminal_body(b, &term, &mut sp, &last, cur);
        claims.push(t.clone());
        let m = merge(b, &mut sp, &claims, cur);
        (t, m)
    })?;
    Ok(Ended {
        terminal: setup_claim(&t),
        claim: setup_claim(&m),
    })
}

/// The whole opening `proof` of `shards` natively, the node's
/// `pcs_verify::verify_grouped`: `opening::run`'s folds, from the batch
/// transcript `sponge`, then `TERMINAL`. `kinds` and `first` are as
/// `opening::run` takes them. Returns the folds and what the terminal
/// leaves, or the first refusal.
pub fn opening(
    kinds: &[Kind],
    shards: &[Shard],
    grouping: Grouping,
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
) -> Result<(Folded, Ended), Refusal> {
    let folded = folds(kinds, shards, grouping, proof, first, sponge)?;
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    let schedule = Schedule::new(&shapes, grouping).expect("the folds ran on its schedule");
    let last = proof.folds.last().expect("the folds ran");
    let ended = run(&schedule, &folded, &last.successor, &proof.terminal)?;
    Ok((folded, ended))
}

/// [`opening`] with every part whole: each `GROUP` its own `B` profile, the
/// terminal one body, its response with it ([`run_whole`]). The reference
/// the node's shared parts are held to.
pub fn opening_whole(
    kinds: &[Kind],
    shards: &[Shard],
    grouping: Grouping,
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
) -> Result<(Folded, Ended), Refusal> {
    let folded = folds_whole(kinds, shards, grouping, proof, first, sponge)?;
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    let schedule = Schedule::new(&shapes, grouping).expect("the folds ran on its schedule");
    let last = proof.folds.last().expect("the folds ran");
    let ended = run_whole(&schedule, &folded, &last.successor, &proof.terminal)?;
    Ok((folded, ended))
}

/// The terminal alone, natively as the node runs it: `TERMINAL`'s terminal
/// without its merge, then the response's walk, on the claim `last`, in the
/// transcript `sponge` after a final fold that absorbed `images` as its
/// successor. Returns its setup claim, as `pcs_verify::verify::terminal`
/// does, or the first refusal.
pub fn terminal(
    term: &Term,
    sponge: &Saved<Fp2>,
    last: &Passed<Fp2>,
    images: &[Vec<Fp>],
    p: &Terminal,
) -> Result<SetupClaim, Refusal> {
    let mut w = Lay(sponge_lanes(sponge));
    w.lanes(&native_lanes(&last.lanes()));
    lay_split(term, images, p, &mut w)?;
    let data = lay_walk(term, p)?;
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let mut native = Native::new(Tape::default());
    let (walk, deferred) = call(&mut native, "TERMINAL".into(), &w.0, |b, cur| {
        let (sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let last = Passed::load(b, term.vars(), true, cur);
        let (split, _) = split_body(b, term, sp, &last, cur);
        let mut walk = split.walk;
        walk.deferred = split.deferred.seal(b);
        (walk, split.deferred)
    })?;
    let t = walk_native(&mut native, term, walk, &deferred, &data)?;
    Ok(setup_claim(&t))
}

/// The terminal alone as one body, the response with it ([`terminal`]'s
/// reference).
pub fn terminal_whole(
    term: &Term,
    sponge: &Saved<Fp2>,
    last: &Passed<Fp2>,
    images: &[Vec<Fp>],
    p: &Terminal,
) -> Result<SetupClaim, Refusal> {
    let mut w = Lay(sponge_lanes(sponge));
    w.lanes(&native_lanes(&last.lanes()));
    lay_terminal(term, images, p, &mut w)?;
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let mut native = Native::new(Tape::default());
    let t = call(&mut native, "TERMINAL".into(), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let last = Passed::load(b, term.vars(), true, cur);
        terminal_body(b, term, &mut sp, &last, cur)
    })?;
    Ok(setup_claim(&t))
}

/// `MERGE` natively: `next` merged into the running claim `running` by `p`,
/// the claims laid out before the merge's rounds and `s*` as the node's
/// blobs hold them. Over `N` variables: [`SETUP_VARS`] in a node, fewer
/// under test, as `setup::merge` is.
pub fn merge_pair<const N: usize>(
    running: &SetupClaim<N>,
    next: &SetupClaim<N>,
    p: &Merge,
) -> Result<SetupClaim<N>, Refusal> {
    let mut w = Lay::default();
    lay_claim(running, &mut w);
    lay_claim(next, &mut w);
    lay_merge(N, p, &mut w)?;
    let mut native = Native::new(Tape::default());
    let m = call(&mut native, "MERGE".into(), &w.0, |b, cur| {
        let a = load_claim(b, N, cur);
        let c = load_claim(b, N, cur);
        merge_pair_body(b, &a, &c, cur)
    })?;
    Ok(SetupClaim {
        rho: core::array::from_fn(|j| m.rho[j]),
        s: m.s,
    })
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

/// `MERGE`'s native counterpart: `setup::merge` of `[running, next]` by
/// `p` in [`merge_transcript`].
pub fn merge_pair_native<const N: usize>(
    running: &SetupClaim<N>,
    next: &SetupClaim<N>,
    p: &Merge,
) -> Result<SetupClaim<N>, Error> {
    let mut t = merge_transcript(running, next);
    pcs_verify::setup::merge(&mut t, &[*running, *next], p)
}
