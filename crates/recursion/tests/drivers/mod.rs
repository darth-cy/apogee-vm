//! The test drivers: an opening batch's programs run natively one call at
//! a time over a `pcs_verify` proof, each call's data laid out as the plan
//! lays it (`programs::opening::run`, `programs::terminal::run`) — the
//! generic root and the folds ([`generic_run`]), the terminal with its
//! merge and its response's walk ([`terminal_run`], [`terminal`]), and
//! `MERGE` ([`merge_pair`]) — so that each is held to `pcs_verify` alone;
//! and `OPEN`'s steps ([`open`]) and a batch's shards ([`shard`]), each over
//! one ledger. The node runs the same programs as its calls (`node::run`).
#![allow(dead_code)]

pub mod open;
pub mod shard;

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use pcs_verify::params::SETUP_VARS;
use pcs_verify::proof::{Merge, Proof, Terminal};
use pcs_verify::{Error, Schedule, SetupClaim, Shard};
use recursion::programs::frame::{native_lanes, Cursor};
use recursion::programs::open::run::Refusal;
use recursion::programs::opening::generic::{
    group_kappa, open_slice, openings, root_end_mu, root_mu, Gen, KindAt, Running, OFFSET,
};
use recursion::programs::opening::run::{check, lay_fold, refused, shapes, Lay};
use recursion::programs::opening::terms::profile;
use recursion::programs::opening::{claim_link, fold, Claim, Kind, Passed, Plan};
use recursion::programs::response::{end, piece, pieces, Deferred, Walk};
use recursion::programs::terminal::run::{lay_merge, lay_split, lay_walk, merge_transcript};
use recursion::programs::terminal::{merge_pair as merge_pair_body, merge_split, split, Term};
use recursion::table::names;
use recursion::{Builder, Native, Saved, Tape};
use transcript::{Digest as LaneDigest, RATE, WIDTH};

/// The kinds of a batch of synthetic shards, which name no family: shard
/// `i`'s commitments are of the groups `groups[i]` names, `0` (`M`), `1`
/// (`W`) and `2` (`S`), ascending, as a circuit's committed layout orders
/// them (`verifier_core::committed_groups`). A kind comes from the circuit,
/// here the caller's, never from a shard's commitments counted in order:
/// `INIT_TEARDOWN`'s two are `M` and `S`, `[2, 0, 1]`
/// (`docs/spec/recursion.md` §5.1 item 4).
pub fn kinds_of(shards: &[Shard], groups: &[&[usize]]) -> Vec<Kind> {
    assert_eq!(shards.len(), groups.len(), "one group list a shard");
    shards
        .iter()
        .zip(groups)
        .map(|(sh, at)| {
            assert_eq!(sh.commitments.len(), at.len(), "a group a commitment");
            assert!(
                at.windows(2).all(|w| w[0] < w[1]) && at.iter().all(|&k| k < 3),
                "groups among M, W, S, ascending"
            );
            let mut columns = [0; 3];
            for (&k, c) in at.iter().zip(&sh.commitments) {
                columns[k] = c.1;
            }
            Kind {
                num_vars: sh.point.len() as u32,
                columns,
            }
        })
        .collect()
}

/// A fresh sponge's state, where a batch transcript starts.
pub fn fresh() -> Saved<Fp2> {
    let mut n = Native::new(Tape::default());
    let sp = n.fresh();
    n.save(sp)
}

/// What the folds leave the terminal and the merge (D5b).
#[derive(Clone, Debug)]
pub struct Folded {
    /// Every fold's setup claim, in transcript order.
    pub claims: Vec<SetupClaim>,
    /// The last fold's claim on its successor, and the successor's chain:
    /// the terminal's claim and its images'.
    pub last: Passed<Fp2>,
    /// The batch transcript after the last fold's last message.
    pub sponge: Saved<Fp2>,
    /// The consumer claim chain, a link a shard from 0.
    pub chain: LaneDigest,
    /// Each call's program, in order.
    pub calls: Vec<String>,
}

/// One call over the lanes `lanes`, `body` reading them from `dp`.
fn call<T>(
    native: &mut Native,
    name: String,
    lanes: &[Fp],
    body: impl FnOnce(&mut Native, &mut Cursor) -> T,
) -> Result<T, Refusal> {
    let tape = native.tape_mut();
    tape.advice = lanes
        .iter()
        .flat_map(|x| x.to_u64().to_le_bytes())
        .collect();
    native
        .call(name, ADVICE_ORIGIN, |b| body(b, &mut Cursor(0)))
        .map_err(Refusal::Call)
}

/// A claim of values as `pcs_verify` holds one.
fn setup_claim(c: &Claim<Fp2>) -> SetupClaim {
    SetupClaim {
        rho: core::array::from_fn(|j| c.rho[j]),
        s: c.s,
    }
}

/// A carried sponge's lanes.
fn sponge_lanes(s: &Saved<Fp2>) -> Vec<Fp> {
    s.lanes.iter().map(|x| x.c0).collect()
}

/// What a generic run's tables are fixed at: the table's longest `μ` and
/// `ρ`, the root's `ρ` band, the longest fold digits and `B` profile.
#[derive(Clone, Copy, Debug)]
pub struct Fixed {
    pub mu_max: usize,
    pub rho_max: usize,
    pub band: (usize, usize),
    pub fold_digits: usize,
    pub profile: usize,
}

/// The folds of the opening `proof` of `shards`, of kinds `kinds`, natively
/// through the generic programs: `SHARD`'s totals, `OPENINGS`, `ROOT(μ)`,
/// `PROFILE`, a `GROUP(κ)` a shard, an `OPENSLICE` an opening slice,
/// `ROOT_END(μ)`, then a `FOLD` a later level. `first` the first shard's
/// position.
pub fn generic_run(
    kinds: &[Kind],
    shards: &[Shard],
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
    fixed: Fixed,
) -> Result<Folded, Refusal> {
    let shapes = shapes(shards)?;
    let ats: Vec<KindAt> = kinds
        .iter()
        .map(|k| KindAt::of(k).ok_or(refused("no table plans the batch")))
        .collect::<Result<_, _>>()?;
    let schedule = Schedule::new(&shapes).ok_or(refused("no table plans the batch"))?;
    check(
        proof.folds.len() == schedule.folds(),
        "the proof has the wrong folds",
    )?;
    let plan = Plan::new(schedule.clone(), 0);
    let mu = plan.mu();
    let root_level = ats[0].level.clone();
    let mut native = Native::new(Tape::default());
    let mut calls = Vec::new();

    // The totals, as the batch's SHARDs advance them.
    let totals = call(&mut native, "SHARDS".into(), &[], |b, _| {
        let mut r = Running::zero(b);
        for k in &ats {
            r = r.place(b, k, OFFSET).1;
        }
        r
    })?;

    // OPENINGS, in the batch transcript.
    let f0 = &proof.folds[0];
    let mut w = Lay(sponge_lanes(&sponge));
    let mut all = Lay::default();
    lay_fold(&plan, f0, &mut all)?;
    let opened: usize = f0.opening.iter().map(Vec::len).sum();
    w.lanes(&all.0[..opened]);
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let (n, len) = (f0.opening.len(), plan.open_len());
    let (opens, sponge) = call(&mut native, "OPENINGS".into(), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let z = b.zero();
        let chi = openings(b, &mut sp, cur, [z; RATE], n, len);
        (chi, b.save(sp))
    })?;
    calls.push("OPENINGS".to_string());

    // ROOT(μ).
    let mut w = Lay(sponge_lanes(&sponge));
    w.lanes(&all.0[opened..]);
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let (mut p, sponge) = call(&mut native, format!("ROOT({mu})"), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let mut p = root_mu(
            b,
            &plan,
            &mut sp,
            cur,
            &totals,
            fixed.band,
            fixed.mu_max,
            fixed.rho_max,
        );
        p.opens = opens;
        (p, b.save(sp))
    })?;
    calls.push(format!("ROOT({mu})"));

    // PROFILE: the B profile and the D profile, which the groups and the
    // slices read.
    let (prof, fd) = call(&mut native, "PROFILE".into(), &[], |b, _| {
        let prof = profile(b, &plan, &p.claim.rho, &p.r2[..mu], fixed.profile);
        let mut gen = Gen::new(
            b,
            &root_level,
            fixed.mu_max,
            fixed.rho_max,
            fixed.fold_digits,
            p.alpha,
            &p.r2,
            &p.tau1,
            &p.claim.rho,
        );
        (prof, gen.profile_d(b))
    })?;
    calls.push("PROFILE".to_string());

    // A GROUP(κ) a shard, each extending the consumer claim chain.
    let mut chain = [Fp::ZERO; RATE];
    for (i, (k, sh)) in ats.iter().zip(shards).enumerate() {
        let mut w = Lay::default();
        w.exts(sh.point);
        w.exts(sh.values);
        for (c, _) in &sh.commitments {
            w.lanes(&c.0.concat());
        }
        let s = first + u32::try_from(i).expect("a batch's shards are below 2^32");
        let name = format!("GROUP({:?})", k.kind);
        let chi: [Fp2; RATE] = chain.map(Fp2::from);
        let (q, link) = call(&mut native, name.clone(), &w.0, |b, cur| {
            let mut q = p.clone();
            let mut gen = Gen::new(
                b,
                &root_level,
                fixed.mu_max,
                fixed.rho_max,
                fixed.fold_digits,
                q.alpha,
                &q.r2,
                &q.tau1,
                &q.claim.rho,
            );
            let read = group_kappa(b, k, &mut gen, &mut q, &prof, cur);
            let sv = b.base(s.into());
            let next = claim_link(b, &chi, sv, &k.kind, &read);
            (q, next)
        })?;
        p = q;
        chain = link.map(|x| x.c0);
        calls.push(name);
    }

    // An OPENSLICE an opening slice.
    for o in 0..n {
        let w = Lay(f0.opening[o].clone());
        let q = call(&mut native, "OPENSLICE".into(), &w.0, |b, cur| {
            let mut q = p.clone();
            let mut gen = Gen::new(
                b,
                &root_level,
                fixed.mu_max,
                fixed.rho_max,
                fixed.fold_digits,
                q.alpha,
                &q.r2,
                &q.tau1,
                &q.claim.rho,
            );
            open_slice(b, &mut gen, &mut q, &fd, len, cur);
            q
        })?;
        p = q;
        calls.push("OPENSLICE".to_string());
    }

    // ROOT_END(μ).
    let (mut passed, claim) = call(&mut native, format!("ROOT_END({mu})"), &[], |b, _| {
        root_end_mu(b, &p, mu, plan.terminal_next())
    })?;
    calls.push(format!("ROOT_END({mu})"));
    let mut claims = vec![setup_claim(&claim)];

    // A FOLD a later level.
    let mut sponge = sponge;
    let mut vars = mu;
    for h in 1..schedule.folds() {
        let plan = Plan::new(schedule.clone(), h);
        let mut w = Lay(sponge_lanes(&sponge));
        w.lanes(&native_lanes(&passed.lanes()));
        for q in &proof.folds[h - 1].successor {
            w.lanes(q);
        }
        lay_fold(&plan, &proof.folds[h], &mut w)?;
        let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
        let name = format!("FOLD({h})");
        let (out, saved) = call(&mut native, name.clone(), &w.0, |b, cur| {
            let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
            let prev = Passed::load(b, vars, false, cur);
            let out = fold(b, &plan, &mut sp, &prev, cur);
            (out, b.save(sp))
        })?;
        passed = out.0;
        claims.push(setup_claim(&out.1));
        sponge = saved;
        vars = plan.mu();
        calls.push(name);
    }
    Ok(Folded {
        claims,
        last: passed,
        sponge,
        chain,
        calls,
    })
}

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

/// `TERMINAL` natively as the node runs it, after `folded`, the folds of an
/// opening under `schedule`: in the batch transcript they leave, on the last
/// fold's claim, `images` read as the successor it passed on — the last
/// fold's — and with every fold's setup claim, which its merge takes before
/// the terminal's. The terminal and the merge are one call, the response's
/// walk a call a piece and its end one more, the walk's state and the
/// deferred checks carried through each call's advice. Returns what the
/// terminal leaves, or the first refusal, the plan's or a call's.
pub fn terminal_run(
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
        let (split, mut sp) = split(b, &term, sp, &last, cur);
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
        let (split, _) = split(b, term, sp, &last, cur);
        let mut walk = split.walk;
        walk.deferred = split.deferred.seal(b);
        (walk, split.deferred)
    })?;
    let t = walk_native(&mut native, term, walk, &deferred, &data)?;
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
