//! The generic root (`docs/spec/recursion.md` §5.1) against `pcs_verify`:
//!
//! - the layout `SHARD` and `GROUP` advance and `ROOT` computes from data
//!   totals is `Layout::new`'s, segment by segment, group by group, on
//!   single-family and mixed batches, orders that push the responses
//!   furthest, short batches and batches of 255, 256 and 257 root blocks;
//! - every group's, opening slice's and the end's terms at data offsets,
//!   at random public inputs with `r₂` and `τ₁` padded past their lengths,
//!   are `local::local`'s run family by run family, `contract`'s target and
//!   `setup::weights`' use by use, and `κ̃` is `contract::kappa`.

use field::{Fp, Fp2};
use pcs_verify::params::{Grouping, Level, D_C, D_F1, D_F2, Q_BITS};
use pcs_verify::relation::{Layout, Opening, Public, CHUNK};
use pcs_verify::sample::fold_challenges;
use pcs_verify::verify::{log2_ceil, pack_claims};
use pcs_verify::{Schedule, Shape};
use poly::eq_table;
use recursion::programs::opening::generic::{
    Gen, GroupIn, KindAt, Placed, Running, Starts, Tags, OFFSET,
};
use recursion::programs::opening::terms::{profile, profile_len, Open};
use recursion::programs::opening::{Kind, Plan};
use recursion::{Builder, Native, Tape};

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.u64() % n as u64) as usize
    }
    fn fp(&mut self) -> Fp {
        Fp::from_u64(self.u64())
    }
    fn fp2(&mut self) -> Fp2 {
        Fp2 {
            c0: self.fp(),
            c1: self.fp(),
        }
    }
    fn fp2s(&mut self, n: usize) -> Vec<Fp2> {
        (0..n).map(|_| self.fp2()).collect()
    }
}

fn u(x: Fp2) -> usize {
    assert_eq!(x.c1, Fp::ZERO, "a base value");
    x.c0.to_u64() as usize
}

fn pow(x: Fp2, n: usize) -> Fp2 {
    (0..n).fold(Fp2::ONE, |a, _| a * x)
}

/// Kinds at small heights, every group present or not.
fn palette() -> Vec<Kind> {
    let mut out = Vec::new();
    for v in [12u32, 13, 14] {
        for columns in [
            [3, 2, 0],
            [3, 1, 2],
            [5, 0, 1],
            [2, 2, 2],
            [7, 3, 1],
            [1, 4, 0],
            [24, 9, 3],
        ] {
            let k = Kind {
                num_vars: v,
                columns,
            };
            if KindAt::of(&k).is_some() {
                out.push(k);
            }
        }
    }
    out
}

/// The batches the tests run: each palette kind alone and repeated, random
/// mixes and their sorted orders (by plane, both ways), and batches of
/// exactly 255, 256 and 257 root blocks.
fn batches(rng: &mut Rng) -> Vec<Vec<Kind>> {
    let pal = palette();
    let mut out: Vec<Vec<Kind>> = Vec::new();
    for k in &pal {
        out.push(vec![*k]);
        out.push(vec![*k; 3]);
    }
    for _ in 0..6 {
        let n = 1 + rng.below(6);
        let mix: Vec<Kind> = (0..n).map(|_| pal[rng.below(pal.len())]).collect();
        let mut up = mix.clone();
        up.sort_by_key(|k| KindAt::of(k).map(|a| a.plane));
        let mut down = up.clone();
        down.reverse();
        out.extend([mix, up, down]);
    }
    // Exact totals of root blocks by a search over the palette.
    let blocks: Vec<usize> = pal
        .iter()
        .map(|k| KindAt::of(k).expect("a root").blocks)
        .collect();
    for target in [255usize, 256, 257] {
        let mut from: Vec<Option<(usize, usize)>> = vec![None; target + 1];
        let mut reach = vec![false; target + 1];
        reach[0] = true;
        for t in 0..target {
            if !reach[t] {
                continue;
            }
            for (i, &bk) in blocks.iter().enumerate() {
                if t + bk <= target && !reach[t + bk] {
                    reach[t + bk] = true;
                    from[t + bk] = Some((t, i));
                }
            }
        }
        if !reach[target] {
            continue;
        }
        let mut list = Vec::new();
        let mut t = target;
        while let Some((prev, i)) = from[t] {
            list.push(pal[i]);
            t = prev;
        }
        out.push(list);
    }
    out
}

fn schedule(kinds: &[Kind]) -> Option<Schedule> {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    Schedule::new(&shapes, Grouping::Shard)
}

/// Every group's kind and place.
type Places = Vec<(KindAt, Placed<Fp2>)>;

/// The batch's totals and every group's place, run natively.
fn lay_out(b: &mut Native, kinds: &[Kind]) -> (Places, Starts<Fp2>, Level) {
    let mut run = Running::zero(b);
    let mut placed = Vec::new();
    for k in kinds {
        let ka = KindAt::of(k).expect("a root");
        let (p, next) = run.place(b, &ka, OFFSET);
        placed.push((ka, p));
        run = next;
    }
    let root = placed[0].0.level.clone();
    let st = Starts::of(b, &run, &root, OFFSET);
    (placed, st, root)
}

fn check_layout(kinds: &[Kind]) -> bool {
    let Some(s) = schedule(kinds) else {
        return false;
    };
    let parts = s.parts(0);
    let lay = Layout::new(&parts);
    let l = parts[0].0;
    let mut b = Native::new(Tape::default());
    let ((placed, st), _) = b
        .call("layout", 0, |b| {
            let (p, st, _) = lay_out(b, kinds);
            (p, st)
        })
        .map(|x| (x, ()))
        .expect("an honest layout holds");
    let places = l.places();
    let (fold, image, row) = (l.d_op() * places, l.d_a * places, D_C * places);
    assert_eq!(u(st.matrix.slices), lay.opens.len(), "the opening slices");
    assert_eq!(
        u(st.matrix.width),
        l.open_blocks,
        "the opening matrix's width"
    );
    assert_eq!(u(st.matrix.rank), l.n_d, "the opening matrix's rank");
    assert_eq!(u(st.e) * fold, lay.e.start, "e");
    assert_eq!(u(st.t) * image, lay.t.start, "t");
    assert_eq!(u(st.q_fold) * fold, lay.q_fold.start, "q_fold");
    assert_eq!(u(st.q_inner) * image, lay.q_inner.start, "q_inner");
    assert_eq!(u(st.q_outer) * row, lay.q_outer.start, "q_outer");
    assert_eq!(u(st.q_open) * row, lay.q_open.start, "q_open");
    assert_eq!(u(st.c1) * CHUNK, lay.c1.start, "c1");
    assert_eq!(u(st.q1) * D_F1 * places, lay.q1.start, "q1");
    assert_eq!(u(st.c2) * D_F1 * Q_BITS, lay.c2.start, "c2");
    assert_eq!(u(st.q2) * D_F2 * places, lay.q2.start, "q2");
    assert_eq!(u(st.len), lay.len, "len");
    assert_eq!(u(st.rows), lay.rows(), "the rows");
    for (g, ((ka, p), ga)) in placed.iter().zip(&lay.groups).enumerate() {
        assert_eq!(u(p.first), ga.first, "group {g}'s first block");
        assert_eq!(u(p.group), g, "group {g}'s index");
        assert_eq!(u(p.z) * ka.plane, ga.z.start, "group {g}'s response");
        assert_eq!((u(st.t) + u(p.t)) * image, ga.t.start, "group {g}'s images");
        assert_eq!(
            (u(st.q_inner) + u(p.q_inner)) * image,
            ga.q_inner.start,
            "group {g}'s inner quotients"
        );
        assert_eq!(u(p.slices), ga.slices.start, "group {g}'s first slice");
        assert_eq!(ka.slices.len(), ga.slices.len(), "group {g}'s slices");
        if !ga.slices.is_empty() {
            let (before, rank) = lay.chain(ga.slices.start);
            assert_eq!(
                u(p.outer) * D_C * Q_BITS,
                before,
                "group {g}'s outer rows before"
            );
            assert_eq!(rank, ka.level.n_b, "group {g}'s rank");
        }
    }
    true
}

#[test]
fn the_data_layout_is_layout_new() {
    let mut rng = Rng(3);
    let mut checked = 0;
    let mut totals = std::collections::BTreeSet::new();
    for kinds in batches(&mut rng) {
        if check_layout(&kinds) {
            checked += 1;
            totals.insert(
                kinds
                    .iter()
                    .map(|k| KindAt::of(k).unwrap().blocks)
                    .sum::<usize>(),
            );
        }
    }
    assert!(checked >= 20, "{checked} batches planned");
    for t in [255, 256, 257] {
        assert!(totals.contains(&t), "a batch of {t} root blocks");
    }
}

/// The generic terms of the root of `kinds` at random inputs against the
/// natives.
fn check_terms(kinds: &[Kind], rng: &mut Rng) -> bool {
    let Some(s) = schedule(kinds) else {
        return false;
    };
    let plan = Plan::new(s.clone(), 0);
    let parts = s.parts(0);
    let lay = Layout::new(&parts);
    let l = parts[0].0;
    let (mu, t) = (lay.vars(), log2_ceil(lay.rows()));
    let alpha = rng.fp2();
    let r2 = rng.fp2s(mu);
    let tau1 = rng.fp2s(t);
    let rho = rng.fp2s(pcs_verify::SETUP_VARS);
    let eq_rows = eq_table(&tau1);
    let Some(chal) = fold_challenges(rng.fp2(), 0, l.family, lay.blocks) else {
        return false;
    };
    let payloads: Vec<Vec<Fp>> = (0..lay.chains())
        .map(|_| (0..D_F2).map(|_| rng.fp()).collect())
        .collect();
    let zeta = rng.fp2();
    let total = plan.claims();
    let mut groups = Vec::new();
    let mut opens = Vec::new();
    let mut a = 0;
    for (g, ((gl, _), ga)) in parts.iter().zip(&lay.groups).enumerate() {
        let vars = s.shapes[s.groups[g].shard].num_vars as usize;
        let point = rng.fp2s(vars);
        let columns = gl.blocks / ((1usize << vars) / gl.block_len());
        let values = rng.fp2s(columns);
        let weights: Vec<Fp2> = (0..columns)
            .map(|c| {
                if total > 1 {
                    pow(zeta, a + c)
                } else {
                    Fp2::ONE
                }
            })
            .collect();
        a += columns;
        let pg = pack_claims(gl, ga.first, &point, &values, &weights);
        opens.push(Open::Pack {
            r_pack: pg.r_pack.clone(),
            r_tail: pg.r_tail.clone(),
            r_pos: pg.r_pos.clone(),
            r_blk: pg.claims[0].r_blk.clone(),
            claims: pg.claims.iter().map(|c| (c.weight, c.value)).collect(),
        });
        groups.push(pg);
    }
    let opening = Opening::Pack(groups);
    let public = Public {
        parts: &parts,
        layout: &lay,
        setup: &[],
        challenges: &chal,
        alpha,
        opening: &opening,
        payloads: &payloads,
    };
    let local = pcs_verify::local::local(&public, &eq_rows, &r2, None);
    let (contracted, targets) = pcs_verify::contract::contract(&public, &eq_rows, &r2, None);
    assert_eq!(local.value(), contracted, "the references agree");
    let want_target = targets
        .iter()
        .zip(&eq_rows)
        .fold(Fp2::ZERO, |acc, (&y, &e)| acc + y * e);
    let mut native_uses = Vec::new();
    pcs_verify::setup::weights(&public, &eq_rows, &r2, &rho, &mut |u, v| {
        native_uses.push((u, v))
    });
    let (r_virt, gamma, zb) = (rng.fp2s(mu), rng.fp2(), rng.fp2());
    let want_kappa = pcs_verify::contract::kappa(&lay, &r_virt, &r2, gamma, zb);

    let mut b = Native::new(Tape::default());
    let fold_digits = parts.iter().map(|(g, _)| g.fold_digits).max().unwrap_or(0);
    let got = b
        .call("terms", 0, |b| {
            let (placed, st, root) = lay_out(b, kinds);
            let mut gen = Gen::new(
                b,
                &root,
                mu + 5,
                t + 3,
                fold_digits,
                alpha,
                &r2,
                &tau1,
                &rho,
            );
            let prof = profile(b, &plan, &rho, &r2, profile_len(&plan));
            let fd = gen.profile_d(b);
            let ladder = pcs_verify::ring::powers(pow(alpha, l.stride()), l.family.dim);
            let at_alpha = pcs_verify::ring::powers(alpha, l.family.dim);
            let mut runs = [Fp2::ZERO; pcs_verify::local::RUNS];
            let mut target = Fp2::ZERO;
            let mut uses = Vec::new();
            for (g, ((ka, p), ga)) in placed.iter().zip(&lay.groups).enumerate() {
                let c: Vec<(Fp2, Fp2)> = chal[ga.first..ga.first + ga.blocks]
                    .iter()
                    .map(|c| (c.eval(&at_alpha), c.eval(&ladder)))
                    .collect();
                let slices: Vec<Vec<Fp2>> = payloads[ga.slices.clone()]
                    .iter()
                    .map(|p| p.iter().map(|&x| Fp2::from(x)).collect())
                    .collect();
                let inp = GroupIn {
                    chal: &c,
                    open: &opens[g],
                    slices: &slices,
                    profile: &prof,
                };
                let tags = Tags {
                    group: g,
                    slice: ga.slices.start,
                    chain: ga.slices.start,
                };
                let (rs, tg, us) = gen.group(b, ka, &st, p, &inp, tags);
                for (run, v) in rs {
                    runs[run as usize] += v;
                }
                target += tg;
                uses.extend(us);
            }
            for o in 0..lay.opens.len() {
                let payload: Vec<Fp2> = payloads[lay.slices.len() + o]
                    .iter()
                    .map(|&x| Fp2::from(x))
                    .collect();
                let i = b.base(o as u64);
                let tags = Tags {
                    group: 0,
                    slice: o,
                    chain: lay.slices.len() + o,
                };
                let (rs, tg, us) = gen.opening_slice(b, &st, i, &payload, &fd, tags);
                for (run, v) in rs {
                    runs[run as usize] += v;
                }
                target += tg;
                uses.extend(us);
            }
            let k = gen.kappa(b, &st, &r_virt, gamma, zb);
            (runs, target, uses, k)
        })
        .expect("an honest root's terms hold");
    let (runs, target, uses, k) = got;
    assert_eq!(
        runs,
        local.runs,
        "m_local run family by run family, {} groups",
        kinds.len()
    );
    assert_eq!(target, want_target, "the target");
    assert_eq!(uses.len(), native_uses.len(), "ω̃(ρ)'s uses");
    for (u_, v) in &native_uses {
        let got = uses.iter().find(|(x, _)| x == u_).map(|&(_, y)| y);
        assert_eq!(got, Some(*v), "ω̃(ρ)'s use {u_:?}");
    }
    assert_eq!(k, want_kappa, "κ̃");
    true
}

#[test]
fn the_data_terms_are_local_contract_and_weights() {
    let mut rng = Rng(11);
    let mut checked = 0;
    for kinds in batches(&mut Rng(3)) {
        if check_terms(&kinds, &mut rng) {
            checked += 1;
        }
    }
    assert!(checked >= 20, "{checked} batches checked");
}

// -- the generic programs against the compiled ones on real proofs -------------------

#[path = "../../pcs/tests/common/mod.rs"]
mod batches;

use batches::{batch, open, shards, FIVE};
use recursion::programs::opening::generic::{run as generic_run, Fixed};
use recursion::programs::opening::run::{fresh, kinds_of, run as compiled_run};

const ONE: [(u32, &[usize]); 1] = [(12, &[3, 2])];
const THREE: [(u32, &[usize]); 3] = [(12, &[150, 100]), (13, &[3, 1, 2]), (13, &[3, 1, 2])];
const ONE_GROUPS: [&[usize]; 1] = [&[0, 1]];
const FIVE_GROUPS: [&[usize]; 5] = [&[0, 1, 2], &[0, 2], &[0, 1], &[0, 1, 2], &[0, 2]];
const THREE_GROUPS: [&[usize]; 3] = [&[0, 1], &[0, 1, 2], &[0, 1, 2]];

type Case = (
    u64,
    &'static [(u32, &'static [usize])],
    &'static [&'static [usize]],
    &'static [(usize, usize)],
);

fn cases() -> [Case; 3] {
    [
        (7, &ONE, &ONE_GROUPS, &[]),
        (13, &FIVE, &FIVE_GROUPS, &[(0, 3)]),
        (41, &THREE, &THREE_GROUPS, &[(1, 2)]),
    ]
}

/// The tables a batch's generic run is fixed at, `band` its `ρ` band.
fn fixed_of(kinds: &[Kind], band: Option<(usize, usize)>) -> Fixed {
    let s = schedule(kinds).expect("it plans");
    let plan = Plan::new(s.clone(), 0);
    let parts = s.parts(0);
    let lay = Layout::new(&parts);
    let rho = log2_ceil(lay.rows());
    Fixed {
        mu_max: lay.vars() + 4,
        rho_max: rho + 3,
        band: band.unwrap_or((rho, rho)),
        fold_digits: parts.iter().map(|(g, _)| g.fold_digits).max().unwrap_or(0),
        profile: profile_len(&plan),
    }
}

#[test]
fn the_generic_programs_fold_as_the_compiled_ones() {
    for (seed, shapes, groups, keys) in cases() {
        let b = batch(seed, shapes, keys);
        let proof = open(&b, Grouping::Shard);
        let sh = shards(&b);
        let kinds = kinds_of(&sh, groups);
        let old = compiled_run(&kinds, &sh, Grouping::Shard, &proof, 0, fresh())
            .unwrap_or_else(|r| panic!("seed {seed}: the compiled programs refuse: {r:?}"));
        let rho = fixed_of(&kinds, None).band.0;
        for band in [None, Some((rho.saturating_sub(2).max(1), rho + 2))] {
            let fixed = fixed_of(&kinds, band);
            let new = generic_run(&kinds, &sh, &proof, 0, fresh(), fixed).unwrap_or_else(|r| {
                panic!("seed {seed}, band {band:?}: the generic programs refuse: {r:?}")
            });
            assert_eq!(new.claims, old.claims, "seed {seed}: the setup claims");
            assert_eq!(new.last, old.last, "seed {seed}: the last fold's claim");
            assert_eq!(new.sponge, old.sponge, "seed {seed}: the batch transcript");
            assert_eq!(
                new.chain, old.chain,
                "seed {seed}: the consumer claim chain"
            );
        }
    }
}

#[test]
fn the_generic_programs_refuse_an_altered_proof() {
    let (seed, shapes, groups, keys) = cases()[1];
    let b = batch(seed, shapes, keys);
    let proof = open(&b, Grouping::Shard);
    let sh = shards(&b);
    let kinds = kinds_of(&sh, groups);
    let fixed = fixed_of(&kinds, None);
    let mut alts: Vec<(&str, pcs_verify::proof::Proof)> = Vec::new();
    let mut p = proof.clone();
    p.folds[0].opening[0][0] += Fp::ONE;
    alts.push(("an opening payload", p));
    let mut p = proof.clone();
    p.folds[0].fused[0][0] += Fp2::ONE;
    alts.push(("a fused round", p));
    let mut p = proof.clone();
    p.folds[0].value += Fp2::ONE;
    alts.push(("w̃(r₂)", p));
    let mut p = proof.clone();
    p.folds[0].setup.s += Fp2::ONE;
    alts.push(("the setup claim", p));
    for (what, p) in alts {
        assert!(
            generic_run(&kinds, &sh, &p, 0, fresh(), fixed).is_err(),
            "{what} altered is refused"
        );
    }
}

/// The data layout at the deployment's standard heights: every supported
/// pair alone and repeated to 32, random mixes up to 32 shards, and each
/// mix ordered by its responses' planes both ways.
#[test]
fn the_data_layout_is_layout_new_at_the_standard_heights() {
    use recursion::classes::{kind_of, standard_pairs};
    let kinds: Vec<Kind> = standard_pairs()
        .iter()
        .filter_map(|&(f, h)| kind_of(f, h))
        .collect();
    assert!(kinds.len() >= 20, "the supported pairs' kinds");
    let mut rng = Rng(29);
    let mut batches: Vec<Vec<Kind>> = Vec::new();
    for k in &kinds {
        batches.push(vec![*k]);
        batches.push(vec![*k; 32]);
    }
    for _ in 0..12 {
        let n = 1 + rng.below(32);
        let mix: Vec<Kind> = (0..n).map(|_| kinds[rng.below(kinds.len())]).collect();
        let mut up = mix.clone();
        up.sort_by_key(|k| KindAt::of(k).map(|a| a.plane));
        let mut down = up.clone();
        down.reverse();
        batches.extend([mix, up, down]);
    }
    let checked = batches.iter().filter(|b| check_layout(b)).count();
    assert!(
        checked >= batches.len() / 2,
        "{checked} of {} batches planned",
        batches.len()
    );
}

/// `ROOT(μ)` holds the rows' `ρ` within its band: a band wholly below or
/// wholly above the batch's `ρ` refuses it.
#[test]
fn a_band_without_the_batchs_rho_is_refused() {
    let (seed, shapes, groups, keys) = cases()[1];
    let b = batch(seed, shapes, keys);
    let proof = open(&b, Grouping::Shard);
    let sh = shards(&b);
    let kinds = kinds_of(&sh, groups);
    let rho = fixed_of(&kinds, None).band.0;
    for band in [(1, rho - 1), (rho + 1, rho + 2)] {
        let fixed = fixed_of(&kinds, Some(band));
        assert!(
            generic_run(&kinds, &sh, &proof, 0, fresh(), fixed).is_err(),
            "ρ {rho} outside the band {band:?} is refused"
        );
    }
}

// -- the generic phase programs, emitted ------------------------------------------------

/// Every generic phase program of the leaf, emitted as the table would under
/// `N22`'s limits: the RX back end refuses, as a compiler error, a program
/// that breaks rx.md §3.3 or the ledger's rules, or that is past a call.
#[test]
fn the_generic_phase_programs_emit() {
    use recursion::class::Class;
    use recursion::classes::{kind_of, standard_pairs};
    use recursion::emit::{self, Spec};
    use recursion::node::batch::{self as nb, Generic};
    use recursion::node::specs;
    use recursion::programs::opening::data::rank_steps;
    use recursion::programs::opening::Root;

    let class = Class::N22;
    let ledger = class.layout().ledger;
    let phase = Spec {
        limits: class.limits(),
        ..specs::phase(&ledger)
    };
    let kinds: Vec<Kind> = standard_pairs()
        .iter()
        .filter_map(|&(f, h)| kind_of(f, h))
        .collect();
    let root = KindAt::of(&kinds[0]).unwrap().level;
    let (first, steps) = rank_steps(&root);
    let longest = kinds
        .iter()
        .max_by_key(|k| {
            profile_len(
                &Root::new(std::slice::from_ref(*k), Grouping::Shard)
                    .unwrap()
                    .plan,
            )
        })
        .unwrap();
    let plan_longest = Root::new(std::slice::from_ref(longest), Grouping::Shard)
        .unwrap()
        .plan;
    let g = Generic {
        root: root.clone(),
        mu_max: 36,
        rho_max: 24,
        fold_digits: kinds
            .iter()
            .map(|k| KindAt::of(k).unwrap().level.fold_digits)
            .max()
            .unwrap(),
        profile: profile_len(&plan_longest),
        fd: (first + steps.iter().map(|s| s.1).sum::<usize>()) * 256,
        plan: plan_longest,
    };
    let emit_ok = |name: &str, body: &dyn Fn(&mut recursion::Emit)| {
        emit::program(name, &phase, |b| body(b)).unwrap_or_else(|e| panic!("{name}: {e}"));
    };
    for at in [2u8, 4, 6, 8] {
        for n in [1usize, 128] {
            for first in [true, false] {
                emit_ok("OPENINGS", &|b| {
                    nb::openings(b, &ledger, at, n, first);
                });
            }
        }
    }
    // A ROOT(μ) and ROOT_END(μ) for each successor size a batch of up to 8
    // supported shards reaches.
    let mut mus = std::collections::BTreeSet::new();
    for n in [1usize, 2, 8] {
        for k in &kinds {
            let batch = vec![*k; n];
            let Some(s) = schedule(&batch) else { continue };
            let plan = Plan::new(s.clone(), 0);
            if !mus.insert(plan.mu()) {
                continue;
            }
            let rho = log2_ceil(Layout::new(&s.parts(0)).rows());
            for at in [2u8, 4, 6, 8] {
                emit_ok("ROOT(μ)", &|b| {
                    nb::root_mu_phase(
                        b,
                        &ledger,
                        &g,
                        &plan,
                        at,
                        (rho.saturating_sub(3).max(1), rho + 3),
                    );
                });
            }
            emit_ok("ROOT_END(μ)", &|b| {
                nb::root_end_generic(b, &ledger, &g, plan.mu(), plan.terminal_next());
            });
        }
    }
    assert!(mus.len() >= 3, "several successor sizes");
    emit_ok("PROFILE", &|b| {
        nb::profile_generic(b, &ledger, &g);
    });
    for k in &kinds {
        let ka = KindAt::of(k).unwrap();
        emit_ok("GROUP(κ)", &|b| {
            nb::group_generic(b, &ledger, &g, &ka);
        });
    }
    for first in [true, false] {
        emit_ok("OPENSLICE", &|b| {
            nb::slice_generic(b, &ledger, &g, first);
        });
    }
}

/// `table::generic_leaf` at the supported pairs and `K = 8`: a root for each
/// successor size the sampled classes reach, every program named once, and
/// the opening's programs below `N22`'s `RX_ARITH` height together.
#[test]
fn the_generic_leaf_table_builds() {
    use recursion::class::Class;
    use recursion::classes::{kind_of, sampled, standard_pairs, Bounds};
    use recursion::node::batch::Generic;
    use recursion::programs::opening::data::rank_steps;
    use recursion::programs::opening::Root;
    use recursion::table::generic_leaf;

    let kinds: Vec<Kind> = standard_pairs()
        .iter()
        .filter_map(|&(f, h)| kind_of(f, h))
        .collect();
    let ats: Vec<KindAt> = kinds.iter().map(|k| KindAt::of(k).unwrap()).collect();
    let root = ats[0].level.clone();
    let (first, steps) = rank_steps(&root);
    let longest = kinds
        .iter()
        .max_by_key(|k| {
            profile_len(
                &Root::new(std::slice::from_ref(*k), Grouping::Shard)
                    .unwrap()
                    .plan,
            )
        })
        .unwrap();
    let plan_longest = Root::new(std::slice::from_ref(longest), Grouping::Shard)
        .unwrap()
        .plan;
    let g = Generic {
        root,
        mu_max: 36,
        rho_max: 24,
        fold_digits: ats.iter().map(|a| a.level.fold_digits).max().unwrap(),
        profile: profile_len(&plan_longest),
        fd: (first + steps.iter().map(|s| s.1).sum::<usize>()) * 256,
        plan: plan_longest,
    };
    let k = 8;
    let bounds = Bounds::new(&kinds, k);
    let all = sampled(&kinds, k, 60, 3);
    let mut roots = std::collections::BTreeMap::new();
    for (c, batch) in &all.classes {
        roots.entry(c.0).or_insert_with(|| {
            let ks: Vec<Kind> = batch.iter().map(|&i| kinds[i]).collect();
            let plan = Plan::new(schedule(&ks).expect("a sampled batch plans"), 0);
            (plan, bounds.band(c.0))
        });
    }
    let roots: Vec<_> = roots
        .into_values()
        .map(|(p, (lo, hi))| (p, (lo as usize, hi as usize)))
        .collect();
    let entries =
        generic_leaf(Class::N22, &g, &ats, &roots).expect("the generic leaf's programs emit");
    let names: std::collections::BTreeSet<&str> =
        entries.iter().map(|e| e.program.name.as_str()).collect();
    assert_eq!(names.len(), entries.len(), "every program named once");
    let arith: u64 = entries.iter().map(|e| e.rows().arith).sum();
    let height = Class::N22.heights().arith;
    println!(
        "the generic leaf's opening programs: {} programs, {arith} RX_ARITH of {height}",
        entries.len()
    );
    assert!(arith < height, "the opening's programs fit N22 together");
}
