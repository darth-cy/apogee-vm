//! The run-by-run contraction against its reference, the walk
//! (`docs/spec/pcs.md` §4): a fold's relation, each of its local terms
//! contracted chunk by chunk by `verify::Contraction`, against
//! `contract::contract`, and its setup terms, each weighed by its view entry
//! read from a random setup, against `Σ_p S[p]·ω(p)` over
//! `setup::weight_dense`'s `ω` (§4.1), at random public inputs of the fold's
//! real shape; the local terms' factors (§4.2, `local::local`) against the
//! walk's local terms run family by run family, and against the runs; `ω̃(ρ)`
//! from its factors (§4.2, `setup::weights`) against `ω`'s extension and,
//! use by use, against each use's terms; and the aligned layout (R10) it
//! walks: every local run a power of two at a multiple of itself, every
//! segment inside the class `2^μ`, and no term on a padding entry. Shared by
//! this crate's `tests/contract.rs`, `tests/local.rs`, `tests/plan.rs`,
//! `tests/scan.rs` and `tests/weight.rs`, on synthetic levels and shapes, and
//! `verifier-core`'s, on the menu.

#![allow(dead_code)]

use field::{Fp, Fp2};
use pcs_verify::contract::{contract, kappa};
use pcs_verify::local::{local, Local, Run, RUNS};
use pcs_verify::params::{Level, Method, D_C, D_F1, D_F2, Q_BITS};
use pcs_verify::relation::{
    norm_binding, terms, view, Entry, Kind, Layout, Opening, Pat, Public, Seg, CHUNK,
};
use pcs_verify::ring::{eval, powers};
use pcs_verify::sample::fold_challenges;
use pcs_verify::setup::{extension, weight_at, weight_dense, weights, Use};
use pcs_verify::verify::{kappa_at, log2_ceil, pack_claims, Contraction};
use pcs_verify::{setup_need, Schedule, SETUP_VARS};
use poly::eq_table;
use transcript::Suite::A64;

/// SplitMix64, for test randomness without a dependency.
pub struct Rng(pub u64);

impl Rng {
    pub fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn fp(&mut self) -> Fp {
        Fp::from_u64(self.u64())
    }

    pub fn fp2(&mut self) -> Fp2 {
        Fp2 {
            c0: self.fp(),
            c1: self.fp(),
        }
    }

    pub fn fp2s(&mut self, n: usize) -> Vec<Fp2> {
        (0..n).map(|_| self.fp2()).collect()
    }
}

/// The aligned layout of a fold over `parts` (`docs/spec/pcs.md` §4, R10):
/// the segments in order, disjoint, each from a chunk, the last ending at
/// `len`, inside the class `2^μ`; every local run — a block's partials, a
/// block's inner image under one row, a response's digit plane, a row's
/// quotient, a chain's first image and its two quotients — a power of two
/// long, at a multiple of its length, inside its segment; each group's runs
/// in order and disjoint, its response at a multiple of its plane.
pub fn check_aligned(parts: &[(&Level, Vec<usize>)], lay: &Layout) {
    let l = parts[0].0;
    let (delta, places) = (l.open_digits, l.places());
    assert!(places.is_power_of_two() && delta <= places && places < 2 * delta);
    let class = lay.class();
    assert!(class.is_power_of_two() && lay.len <= class && class < 2 * lay.len.max(1));
    assert_eq!(1 << lay.vars(), class);
    let segments = [
        lay.z,
        lay.e,
        lay.t,
        lay.q_fold,
        lay.q_inner,
        lay.q_outer,
        lay.q_open,
        lay.c1,
        lay.q1,
        lay.c2,
        lay.q2,
    ];
    let mut end = 0;
    for (i, s) in segments.iter().enumerate() {
        assert!(
            s.start >= end && s.start.is_multiple_of(CHUNK),
            "segment {i} in order"
        );
        end = s.start + s.len;
    }
    assert_eq!(end, lay.len, "the last segment ends the layout");
    let mut runs: Vec<(Seg, usize, usize)> = Vec::new();
    let fold = l.d_op() * places;
    for lam in 0..lay.blocks {
        runs.push((lay.e, lay.e.start + lam * fold, fold));
    }
    assert_eq!(lay.e.len, lay.blocks * fold);
    let (mut z_end, mut t_end) = (lay.z.start, lay.t.start);
    for ((g, _), at) in parts.iter().zip(&lay.groups) {
        let plane = g.m * g.src_digits * g.d_a;
        assert_eq!(
            at.z.start,
            z_end.next_multiple_of(plane),
            "a response at its plane"
        );
        assert_eq!(at.z.len, g.fold_digits * plane);
        z_end = at.z.start + at.z.len;
        for u in 0..g.fold_digits {
            runs.push((lay.z, at.z.start + u * plane, plane));
        }
        let image = g.d_a * places;
        assert_eq!((at.t.start, at.t.len), (t_end, at.blocks * g.n_a * image));
        t_end += at.t.len;
        for i in 0..at.blocks * g.n_a {
            runs.push((lay.t, at.t.start + i * image, image));
        }
        assert_eq!((at.q_fold.len, at.q_inner.len), (fold, g.n_a * image));
        runs.push((lay.q_fold, at.q_fold.start, fold));
        for a in 0..g.n_a {
            runs.push((lay.q_inner, at.q_inner.start + a * image, image));
        }
    }
    assert_eq!(
        (z_end, t_end),
        (lay.z.start + lay.z.len, lay.t.start + lay.t.len)
    );
    for q in [lay.q_outer, lay.q_open] {
        let row = D_C * places;
        assert!(q.len.is_multiple_of(row));
        for r in 0..q.len / row {
            runs.push((q, q.start + r * row, row));
        }
    }
    if l.compress {
        for ch in 0..lay.chains() {
            runs.push((lay.q1, lay.q1.start + ch * D_F1 * places, D_F1 * places));
            runs.push((lay.c2, lay.c2.start + ch * D_F1 * Q_BITS, D_F1 * Q_BITS));
            runs.push((lay.q2, lay.q2.start + ch * D_F2 * places, D_F2 * places));
        }
        assert_eq!(lay.c2.len, lay.chains() * D_F1 * Q_BITS);
    }
    for (s, start, len) in runs {
        assert!(
            len.is_power_of_two() && start.is_multiple_of(len),
            "a run of {len} at {start}"
        );
        assert!(
            s.start <= start && start + len <= s.start + s.len,
            "a run in its segment"
        );
    }
}

/// The entries of a fold's successor some row binds (`docs/spec/pcs.md` §4):
/// every group's response; in `e`, `t` and every quotient a value's first `δ`
/// places of its `δ̂`; the chains' binary digits. Everything else — a padding
/// place, a gap before an aligned segment or response, the entries from `len`
/// to `2^μ` — is padding, which no row reads.
pub struct Data {
    /// `(start, end, unit)`, sorted and disjoint: `unit` 0 for a span of
    /// digits only, else the entries of one place.
    spans: Vec<(usize, usize, usize)>,
    delta: usize,
    places: usize,
}

impl Data {
    pub fn new(parts: &[(&Level, Vec<usize>)], lay: &Layout) -> Data {
        let l = parts[0].0;
        let mut spans = Vec::new();
        let mut span = |s: Seg, unit: usize| spans.push((s.start, s.start + s.len, unit));
        for at in &lay.groups {
            span(at.z, 0);
            for s in [at.t, at.q_fold, at.q_inner] {
                span(s, CHUNK);
            }
        }
        for s in [lay.e, lay.q_outer, lay.q_open] {
            span(s, CHUNK);
        }
        span(lay.c1, 0);
        span(lay.c2, 0);
        span(lay.q1, D_F1);
        span(lay.q2, D_F2);
        spans.retain(|s| s.0 < s.1);
        spans.sort_unstable();
        for w in spans.windows(2) {
            assert!(w[0].1 <= w[1].0, "regions overlap");
        }
        assert!(spans.last().is_none_or(|s| s.1 <= lay.len));
        Data {
            spans,
            delta: l.open_digits,
            places: l.places(),
        }
    }

    /// Whether entry `x` holds a digit some row binds.
    pub fn at(&self, x: usize) -> bool {
        let i = self.spans.partition_point(|s| s.0 <= x);
        i > 0 && {
            let (start, end, unit) = self.spans[i - 1];
            x < end && (unit == 0 || ((x - start) / unit) % self.places < self.delta)
        }
    }

    /// Whether a term on chunk `c` under `p` weighs only such entries: every
    /// entry of the pattern's support, `R_32` or `R_16` elements a half or a
    /// quarter of the chunk.
    pub fn holds(&self, c: usize, p: Pat) -> bool {
        let support = match p {
            Pat::Half(i) => 32 * i..32 * i + 32,
            Pat::Quarter(i) => 16 * i..16 * i + 16,
            _ => 0..CHUNK,
        };
        support.step_by(D_F2).all(|k| self.at(c * CHUNK + k))
    }
}

/// What a fold's input claims look like: at the root one point a group, of
/// its shard's variables, and a value a column; after it the previous
/// successor's point, of `log2_ceil` of its length, and one value.
pub enum Claims {
    Root(Vec<(usize, usize)>),
    After(usize),
}

/// A setup's views at `α`, read directly: each distinct view's entries
/// evaluated from the setup once, the first time a term asks for one.
pub struct Views<'a> {
    setup: &'a [Fp],
    alpha: Vec<Fp2>,
    views: Vec<((usize, usize, usize), Vec<Fp2>)>,
}

impl<'a> Views<'a> {
    /// The views of fold `p` over `setup`: every ring up to `R_dA`.
    pub fn new(p: &Public, setup: &'a [Fp]) -> Views<'a> {
        let alpha = powers(p.alpha, p.parts[0].0.d_a.max(D_C));
        Views {
            setup,
            alpha,
            views: Vec::new(),
        }
    }

    /// Entry `e` of its view at `α`.
    pub fn entry(&mut self, e: Entry) -> Fp2 {
        let (rows, width, d) = e.view;
        let v = match self.views.iter().position(|(k, _)| *k == e.view) {
            Some(v) => v,
            None => {
                let entries = (0..rows * width)
                    .map(|x| {
                        eval(
                            view(self.setup, width, d, x / width, x % width),
                            &self.alpha,
                        )
                    })
                    .collect();
                self.views.push((e.view, entries));
                self.views.len() - 1
            }
        };
        self.views[v].1[e.index()]
    }
}

/// `Σ_p S[p]·ω(p)`, `S` zero past `setup`.
pub fn setup_sum(setup: &[Fp], omega: &[Fp2]) -> Fp2 {
    omega
        .iter()
        .zip(setup)
        .fold(Fp2::ZERO, |a, (&w, &s)| a + w * s)
}

/// What a row of a fold is (`docs/spec/pcs.md` §4): a group's fold row or
/// one of its inner rows, an outer or an opening row, a first-map or a
/// second-map row, the scalar row.
#[derive(Clone, Copy, Debug)]
enum Row {
    Fold(usize),
    Inner(usize),
    Outer,
    Open,
    First,
    Second,
    Scalar,
}

/// The walk's local terms by run family (`local::Run`): a local term's row
/// and its chunk's segment name its family — and only the segments a local
/// row reads (`docs/spec/pcs.md` §4, Alignment) name one, so a local term on
/// a setup view's window, `A`'s, `B`'s, `D`'s, `F₁`'s or `F₂`'s, has none.
pub struct Families<'a> {
    rows: Vec<Row>,
    lay: &'a Layout,
}

impl<'a> Families<'a> {
    pub fn new(parts: &[(&Level, Vec<usize>)], lay: &'a Layout) -> Families<'a> {
        let l = parts[0].0;
        let mut rows = Vec::with_capacity(lay.rows());
        for (g, (gl, _)) in parts.iter().enumerate() {
            rows.push(Row::Fold(g));
            rows.extend((0..gl.n_a).map(|_| Row::Inner(g)));
        }
        let outer: usize = (0..lay.slices.len()).map(|sl| lay.chain(sl).1).sum();
        rows.extend((0..outer).map(|_| Row::Outer));
        rows.extend((0..lay.opens.len() * l.n_d).map(|_| Row::Open));
        if l.compress {
            rows.extend((0..lay.chains()).map(|_| Row::First));
            rows.extend((0..lay.chains()).map(|_| Row::Second));
        }
        rows.push(Row::Scalar);
        assert_eq!(rows.len(), lay.rows(), "every row named");
        Families { rows, lay }
    }

    /// The family of row `row`'s local term on chunk `c`. Panics on one
    /// outside every segment its row's local runs lie in.
    pub fn of(&self, row: usize, c: usize) -> Run {
        let lay = self.lay;
        let none = (Seg::default(), Run::Norm);
        let reads: [(Seg, Run); 3] = match self.rows[row] {
            Row::Fold(g) => {
                let ga = &lay.groups[g];
                [
                    (lay.e, Run::Partials),
                    (ga.z, Run::Response),
                    (ga.q_fold, Run::FoldQuotient),
                ]
            }
            Row::Inner(g) => {
                let ga = &lay.groups[g];
                [(ga.t, Run::Images), (ga.q_inner, Run::InnerQuotients), none]
            }
            Row::Outer => [
                (lay.c1, Run::Recomposed),
                (lay.q_outer, Run::ImageQuotients),
                none,
            ],
            Row::Open => [
                (lay.c1, Run::Recomposed),
                (lay.q_open, Run::ImageQuotients),
                none,
            ],
            Row::First => [(lay.c2, Run::Gadgets), (lay.q1, Run::ChainQuotients), none],
            Row::Second => [(lay.q2, Run::ChainQuotients), none, none],
            Row::Scalar => [(lay.e, Run::Scalar), none, none],
        };
        let x = c * CHUNK;
        reads
            .iter()
            .find(|(s, _)| s.start <= x && x < s.start + s.len)
            .map(|&(_, run)| run)
            .unwrap_or_else(|| {
                panic!(
                    "row {row} ({:?}): a local term on chunk {c}",
                    self.rows[row]
                )
            })
    }
}

/// The local terms' factors (`local::local`, `docs/spec/pcs.md` §4.2) at the
/// public inputs `public`: run family by run family the walk's local terms,
/// `walked` as [`Families`] sorts them; together, and with every row's
/// target, the runs' `(m_local, targets)`; and the same over no setup, which
/// they never read. Returns them.
pub fn check_local(
    public: &Public,
    eq_rows: &[Fp2],
    r2: &[Fp2],
    norm: Option<(Fp2, &[Fp2])>,
    walked: &[Fp2; RUNS],
    runs: (Fp2, &[Fp2]),
) -> Local {
    let m = local(public, eq_rows, r2, norm);
    for run in Run::ALL {
        assert_eq!(
            m.get(run),
            walked[run as usize],
            "{run:?}: the factors give the walk's terms"
        );
    }
    assert_eq!(
        (m.value(), m.targets.as_slice()),
        runs,
        "the factors give the runs"
    );
    let bare = Public {
        setup: &[],
        ..*public
    };
    assert_eq!(
        local(&bare, eq_rows, r2, norm),
        m,
        "the factors read no setup coefficient"
    );
    m
}

/// `ω̃(ρ)` from its factors (`setup::weight_at`, `docs/spec/pcs.md` §4.2) at
/// the public inputs `public` and `ρ`: `ω`'s extension at `ρ`, `ω`
/// `setup::weight_dense`'s table; and use by use (`setup::weights`) — every
/// group's `A`, every outer slice's `B`, every opening slice's `D` and, with
/// compression, every chain's `F₁` and `F₂`, in row order and each once —
/// the use's own setup terms of the walk, each its chunk under its pattern at
/// `r₂` times its entry's coefficients under `α^ℓ` at `ρ`. No use weighs
/// zero, so a weight that leaves one out — a `B` slice, a `D` slice, a
/// compression map — is another weight (the review packet's §3d, item 2).
/// The same over no setup, which it never reads. Returns the uses' parts.
pub fn check_weight(
    public: &Public,
    eq_rows: &[Fp2],
    r2: &[Fp2],
    omega: Vec<Fp2>,
    rho: &[Fp2],
) -> Vec<(Use, Fp2)> {
    let (l, lay) = (public.parts[0].0, public.layout);
    // Every use in row order, and the use whose view a row's setup terms
    // read: per group its fold row (none) and its n_A inner rows, per outer
    // slice its rows, per opening slice its n_D, with compression a
    // first-map row a chain and then a second-map row a chain, and last the
    // scalar row (none).
    let mut uses = Vec::new();
    let mut of_row: Vec<Option<usize>> = Vec::with_capacity(lay.rows());
    let mut add = |u: Use, rows: usize, of_row: &mut Vec<Option<usize>>| {
        of_row.extend(std::iter::repeat_n(Some(uses.len()), rows));
        uses.push(u);
    };
    for (g, (gl, _)) in public.parts.iter().enumerate() {
        of_row.push(None);
        add(Use::A(g), gl.n_a, &mut of_row);
    }
    for sl in 0..lay.slices.len() {
        add(Use::B(sl), lay.chain(sl).1, &mut of_row);
    }
    for o in 0..lay.opens.len() {
        add(Use::D(o), l.n_d, &mut of_row);
    }
    if l.compress {
        for ch in 0..lay.chains() {
            add(Use::F1(ch), 1, &mut of_row);
        }
        for ch in 0..lay.chains() {
            add(Use::F2(ch), 1, &mut of_row);
        }
    }
    of_row.push(None);
    assert_eq!(of_row.len(), lay.rows(), "every row named");

    // Each use's terms at ρ. An entry's d coefficients from d·index under
    // α^ℓ weigh Σ_ℓ α^ℓ·eq(ρ, d·index + ℓ) =
    // (Σ_ℓ α^ℓ·eq(ρ_{<log d}, ℓ))·eq(ρ_{≥log d}, index): per ring, the first
    // factor and a table of the second.
    let chunks = Contraction::new(public, None, r2);
    let mut rings: Vec<(usize, Fp2, Vec<Fp2>)> = Vec::new();
    let mut direct = vec![Fp2::ZERO; uses.len()];
    terms(public, &mut |row, c, p, w, kind| {
        if let Kind::Setup(e) = kind {
            let u =
                of_row[row].unwrap_or_else(|| panic!("row {row}: a setup term outside every use"));
            let d = e.view.2;
            let k = match rings.iter().position(|r| r.0 == d) {
                Some(k) => k,
                None => {
                    let ld = d.trailing_zeros() as usize;
                    let low = eq_table(&rho[..ld]);
                    let coefficients = powers(public.alpha, d)
                        .iter()
                        .zip(&low)
                        .fold(Fp2::ZERO, |a, (&x, &y)| a + x * y);
                    rings.push((d, coefficients, eq_table(&rho[ld..])));
                    rings.len() - 1
                }
            };
            let (_, coefficients, high) = &rings[k];
            let entry = high
                .get(e.index())
                .copied()
                .expect("every view inside the setup");
            direct[u] += eq_rows[row] * w * chunks.at(c, p) * *coefficients * entry;
        }
    });

    // The factors, use by use, and together.
    let mut parts = Vec::with_capacity(uses.len());
    weights(public, eq_rows, r2, rho, &mut |u, w| parts.push((u, w)));
    let named: Vec<Use> = parts.iter().map(|&(u, _)| u).collect();
    assert_eq!(named, uses, "every use of every view, in row order, once");
    for (&(u, part), &want) in parts.iter().zip(&direct) {
        assert_eq!(part, want, "{u:?}: the factors give its terms at ρ");
        assert_ne!(
            part,
            Fp2::ZERO,
            "{u:?} weighs nothing: a weight without it would be the same weight"
        );
    }
    let total = direct.iter().fold(Fp2::ZERO, |a, &x| a + x);
    assert_eq!(
        extension(omega, rho),
        total,
        "the uses' terms are ω's extension at ρ"
    );
    assert_eq!(
        weight_at(public, eq_rows, r2, rho),
        total,
        "ω̃(ρ) from its factors is ω's extension"
    );
    let bare = Public {
        setup: &[],
        ..*public
    };
    assert_eq!(
        weight_at(&bare, eq_rows, r2, rho),
        total,
        "ω̃ reads no setup coefficient"
    );
    parts
}

/// [`check_fold_weights`]' checks of fold `parts`, returning its local
/// factors.
pub fn check_fold(
    parts: &[(&Level, Vec<usize>)],
    claims: &Claims,
    setup: &[Fp],
    seed: u64,
) -> Local {
    check_fold_weights(parts, claims, setup, seed).0
}

/// Check fold `parts`, `claims` its input's, at one random draw of its public
/// inputs from `seed`: its layout is aligned, the walk puts no term on a
/// padding entry, the walk's local terms and the runs give one contraction,
/// one set of row targets and one `κ̃`, the factors give the walk's local
/// terms family by family ([`check_local`]), its setup terms over `setup` are
/// `Σ_p S[p]·ω(p)`, `ω` within the setup, and `ω̃` at a random `ρ` is its
/// factors, use by use ([`check_weight`]). Returns the local factors and the
/// uses' parts.
pub fn check_fold_weights(
    parts: &[(&Level, Vec<usize>)],
    claims: &Claims,
    setup: &[Fp],
    seed: u64,
) -> (Local, Vec<(Use, Fp2)>) {
    let mut rng = Rng(seed);
    let lay = Layout::new(parts);
    check_aligned(parts, &lay);
    let data = Data::new(parts, &lay);
    let l = parts[0].0;
    let challenges = fold_challenges(A64, rng.fp2(), rng.u64() as u32 % 256, l.family, lay.blocks)
        .expect("a coordinate refuses below 2^-62");
    let opening = match (l.method, claims) {
        (Method::Pack, Claims::Root(groups)) => {
            let n: usize = groups.iter().map(|g| g.1).sum();
            let weights = rng.fp2s(n);
            let mut seen = 0;
            let packs = parts.iter().zip(&lay.groups).zip(groups);
            Opening::Pack(
                packs
                    .map(|(((g, _), at), &(vars, columns))| {
                        let (point, values) = (rng.fp2s(vars), rng.fp2s(columns));
                        seen += columns;
                        let w = &weights[seen - columns..seen];
                        pack_claims(g, at.first, &point, &values, w)
                    })
                    .collect(),
            )
        }
        (Method::Pack, Claims::After(vars)) => {
            let (point, value) = (rng.fp2s(*vars), rng.fp2());
            Opening::Pack(vec![pack_claims(l, 0, &point, &[value], &[Fp2::ONE])])
        }
        (Method::Trace, Claims::After(vars)) => {
            // The tensor reduction leaves a point one shorter than its claim's.
            let lp = (l.d_a / 2).trailing_zeros() as usize;
            let log_m = l.m.trailing_zeros() as usize;
            let rho = rng.fp2s(vars - 1);
            Opening::Trace {
                rho_pack: rho[..lp].to_vec(),
                rho_pos: rho[lp..lp + log_m].to_vec(),
                rho_blk: rho[lp + log_m..].to_vec(),
                theta: rng.fp2(),
                value: rng.fp2(),
            }
        }
        (Method::Trace, Claims::Root(_)) => unreachable!("the root packs"),
    };
    let payloads: Vec<Vec<Fp>> = (0..lay.chains())
        .map(|ch| {
            let len = if l.compress {
                D_F2
            } else {
                lay.chain(ch).1 * D_C
            };
            (0..len).map(|_| rng.fp()).collect()
        })
        .collect();
    let public = Public {
        parts,
        layout: &lay,
        setup,
        challenges: &challenges,
        alpha: rng.fp2(),
        opening: &opening,
        payloads: &payloads,
    };
    let mu = lay.vars();
    let eq_rows = eq_table(&rng.fp2s(log2_ceil(lay.rows())));
    let (r2, r_virt, eta) = (rng.fp2s(mu), rng.fp2s(mu), rng.fp2());
    let norm = l.s_max.map(|_| (eta, r_virt.as_slice()));

    // The walk: every term, chunk by chunk, each on entries a row binds; the
    // local terms contracted, each also into its run family's part, and the
    // setup terms each weighed by its view entry, read from the setup — the
    // views' direct scan.
    let mut walk = Contraction::new(&public, norm.map(|(_, r)| r), &r2);
    let mut direct = Contraction::new(&public, None, &r2);
    let mut views = Views::new(&public, setup);
    let families = Families::new(parts, &lay);
    let mut by_family = [Fp2::ZERO; RUNS];
    let walked = terms(&public, &mut |row, c, p, w, kind| {
        assert!(
            data.holds(c, p),
            "row {row}: a term on padding, chunk {c}, {p:?}"
        );
        match kind {
            Kind::Local => {
                let w = eq_rows[row] * w;
                by_family[families.of(row, c) as usize] += w * walk.at(c, p);
                walk.add(w, c, p)
            }
            Kind::Setup(e) => direct.add(eq_rows[row] * w * views.entry(e), c, p),
        }
    });
    if let Some((eta, r)) = norm {
        norm_binding(l, &lay, eta, r, &mut |c, p, w| {
            assert!(data.holds(c, p), "the norm binding on padding, chunk {c}");
            by_family[Run::Norm as usize] += w * walk.at(c, p);
            walk.add(w, c, p)
        });
    }
    // The runs, and the factors.
    let (value, targets) = contract(&public, &eq_rows, &r2, norm);
    assert_eq!(targets, walked, "one relation, one set of targets");
    assert_eq!(value, walk.value(), "the runs give the walk's contraction");
    let m = check_local(&public, &eq_rows, &r2, norm, &by_family, (value, &targets));
    // The setup's part: its weight, within the setup, against the views.
    let omega = weight_dense(&public, &eq_rows, &r2);
    assert!(omega.len() <= setup.len(), "ω lies in the setup");
    assert_eq!(
        setup_sum(setup, &omega),
        direct.value(),
        "Σ S·ω is the views' direct scan"
    );
    let uses = check_weight(&public, &eq_rows, &r2, omega, &rng.fp2s(SETUP_VARS));
    let (gamma, zeta) = (rng.fp2(), rng.fp2());
    assert_eq!(
        kappa(&lay, &r_virt, &r2, gamma, zeta),
        kappa_at(&lay, &r_virt, &r2, gamma, zeta),
        "κ̃ in closed form is the chunks' sum"
    );
    (m, uses)
}

/// Every fold of `s`, each at `draws` random draws of its public inputs, over
/// a random setup as long as the schedule reads: at the root a group's point
/// has its shard's variables. Returns every draw's factors, folds in order.
pub fn check_schedule(s: &Schedule, draws: u64, seed: u64) -> Vec<Local> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    let setup: Vec<Fp> = (0..setup_need(s)).map(|_| rng.fp()).collect();
    let root: Vec<(usize, usize)> = s
        .groups
        .iter()
        .map(|g| {
            let shape = &s.shapes[g.shard];
            let columns = shape.columns[g.commitments.clone()].iter().sum();
            (shape.num_vars as usize, columns)
        })
        .collect();
    let mut claims = Claims::Root(root);
    for h in 0..s.folds() {
        let parts = s.parts(h);
        for d in 0..draws {
            out.push(check_fold(
                &parts,
                &claims,
                &setup,
                seed ^ ((h as u64) << 32) ^ d,
            ));
        }
        // The next fold opens this one's whole witness, its class.
        claims = Claims::After(Layout::new(&parts).vars());
    }
    out
}
