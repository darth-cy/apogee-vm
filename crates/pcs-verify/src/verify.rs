//! The verifier of an opening batch, and the pieces of the transcript program
//! both sides run. `docs/spec/pcs.md` §3, §4, §7.

use alloc::vec;
use alloc::vec::Vec;

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use poly::{eq_eval, eq_table};
use transcript::Transcript;

use crate::contract::kappa;
use crate::params::{lanes, Level, Method, Profile, Schedule, Shape, Terminal, D_C, D_F2};
use crate::proof::{Commitment, Fold, Merge, Proof, Round, Scan, Tensor};
use crate::relation::{view, Claim, Layout, Opening, PackGroup, Pat, Patterns, Public, CHUNK};
use crate::ring::{embed_eval, eval, fp, mul_acc, powers, psi, trace_weights};
use crate::sample::fold_challenges;
use crate::setup::{merge, scan, sigma, sigma_direct, weight_at, SetupClaim};

/// Why an opening was refused: the check that failed.
pub type Error = &'static str;

pub(crate) fn check(ok: bool, why: Error) -> Result<(), Error> {
    if ok {
        Ok(())
    } else {
        Err(why)
    }
}

// ---------------------------------------------------------------------------
// Sumcheck rounds
// ---------------------------------------------------------------------------

/// `g(r)` for the polynomial through `(0, g₀), (1, g₁), …, (n, gₙ)`.
pub fn interpolate(values: &[Fp2], r: Fp2) -> Fp2 {
    let n = values.len();
    let mut acc = Fp2::ZERO;
    for (i, &v) in values.iter().enumerate() {
        let (mut num, mut den) = (Fp2::ONE, Fp::ONE);
        for j in 0..n {
            if j != i {
                num *= r - Fp::from_u64(j as u64);
                den *= fp(i as i64 - j as i64);
            }
        }
        acc += v * num * den.inverse().expect("distinct nodes");
    }
    acc
}

/// One round's full evaluations from its message and the running claim:
/// `g(1) = claim − g(0)`.
pub fn round_values(round: &Round, claim: Fp2) -> Vec<Fp2> {
    let mut v = Vec::with_capacity(round.len() + 1);
    v.push(round[0]);
    v.push(claim - round[0]);
    v.extend_from_slice(&round[1..]);
    v
}

/// Absorb a round message and draw its challenge.
pub fn absorb_round(t: &mut Transcript, round: &Round) -> Fp2 {
    t.append_ext(PCS_MESSAGE, round);
    t.challenge(PCS_CHALLENGE)
}

/// Absorb `rounds` of degree `degree`, drawing the point. A round's
/// challenge reads its message alone, so the claims can be replayed after.
pub(crate) fn absorb_rounds(
    t: &mut Transcript,
    rounds: &[Round],
    degree: usize,
) -> Result<Vec<Fp2>, Error> {
    check(
        rounds.iter().all(|r| r.len() == degree),
        "a sumcheck round has the wrong degree",
    )?;
    Ok(rounds.iter().map(|r| absorb_round(t, r)).collect())
}

/// The final claim of `rounds` from `claim` at `point`.
pub(crate) fn replay(rounds: &[Round], point: &[Fp2], mut claim: Fp2) -> Fp2 {
    for (r, &x) in rounds.iter().zip(point) {
        claim = interpolate(&round_values(r, claim), x);
    }
    claim
}

/// Verify `rounds` of degree `degree` from `claim`: the point and final claim.
fn rounds(
    t: &mut Transcript,
    rounds: &[Round],
    degree: usize,
    claim: Fp2,
) -> Result<(Vec<Fp2>, Fp2), Error> {
    let point = absorb_rounds(t, rounds, degree)?;
    let fin = replay(rounds, &point, claim);
    Ok((point, fin))
}

/// `eq(r, i)` at the integer `i`.
pub fn eq_at(r: &[Fp2], i: usize) -> Fp2 {
    r.iter().enumerate().fold(Fp2::ONE, |acc, (j, &x)| {
        acc * if (i >> j) & 1 == 1 { x } else { Fp2::ONE - x }
    })
}

/// `n` field challenges.
pub fn challenges(t: &mut Transcript, n: usize) -> Vec<Fp2> {
    (0..n).map(|_| t.challenge(PCS_CHALLENGE)).collect()
}

/// `⌈log2 n⌉`.
pub fn log2_ceil(n: usize) -> usize {
    (usize::BITS - (n.max(1) - 1).leading_zeros()) as usize
}

// ---------------------------------------------------------------------------
// The tensor reduction (paper §3.7, §5.2)
// ---------------------------------------------------------------------------

/// `A + B·y` in `E ⊗ E = E[y]/(y² − 2)`, `y = 1 ⊗ x`.
#[derive(Clone, Copy)]
struct Tensor2(Fp2, Fp2);

impl Tensor2 {
    fn mul(self, o: Tensor2) -> Tensor2 {
        let two = Fp::from_u64(2);
        Tensor2(
            self.0 * o.0 + self.1 * o.1 * two,
            self.0 * o.1 + self.1 * o.0,
        )
    }
    fn sub_from_one(self) -> Tensor2 {
        Tensor2(Fp2::ONE - self.0, -self.1)
    }
    fn add(self, o: Tensor2) -> Tensor2 {
        Tensor2(self.0 + o.0, self.1 + o.1)
    }
}

/// `A_η(ρ)`: from `e = Π_j eq(φ₀(r_j), φ₁(ρ_j)) = Σ_u β_u ⊗ e_u`,
/// `Σ_u η_u e_u` with `η₀ = 1 − η`, `η₁ = η`.
pub fn tensor_factor(r_tail: &[Fp2], rho: &[Fp2], eta: Fp2) -> Fp2 {
    let mut e = Tensor2(Fp2::ONE, Fp2::ZERO);
    for (&a, &b) in r_tail.iter().zip(rho) {
        let x = Tensor2(a, Fp2::ZERO);
        let y = Tensor2(Fp2::from(b.c0), Fp2::from(b.c1));
        e = e.mul(x.mul(y).add(x.sub_from_one().mul(y.sub_from_one())));
    }
    let x = Fp2 {
        c0: Fp::ZERO,
        c1: Fp::ONE,
    };
    let e0 = x * e.1.c0 + e.0.c0;
    let e1 = x * e.1.c1 + e.0.c1;
    (Fp2::ONE - eta) * e0 + eta * e1
}

/// The row partials `row_u = S_{u,0} + x·S_{u,1}`, batched by `η`.
pub fn tensor_claim(s: &[Fp2; 2], eta: Fp2) -> Fp2 {
    let x = Fp2 {
        c0: Fp::ZERO,
        c1: Fp::ONE,
    };
    let row0 = x * s[1].c0 + s[0].c0;
    let row1 = x * s[1].c1 + s[0].c1;
    (Fp2::ONE - eta) * row0 + eta * row1
}

/// Reduce the claim `w̃(r) = v` to `θ·f̄(ρ) = value`: `(ρ, θ, value)`.
fn tensor(
    t: &mut Transcript,
    p: &Tensor,
    r: &[Fp2],
    v: Fp2,
) -> Result<(Vec<Fp2>, Fp2, Fp2), Error> {
    check(
        p.rounds.len() + 1 == r.len(),
        "the tensor reduction has the wrong rounds",
    )?;
    check(
        (Fp2::ONE - r[0]) * p.partials[0] + r[0] * p.partials[1] == v,
        "the column partials do not give the claimed value",
    )?;
    t.append_ext(PCS_MESSAGE, &p.partials);
    let eta = t.challenge(PCS_CHALLENGE);
    let (rho, value) = rounds(t, &p.rounds, 2, tensor_claim(&p.partials, eta))?;
    let theta = tensor_factor(&r[1..], &rho, eta);
    check(theta != Fp2::ZERO, "the tensor factor vanishes")?;
    Ok((rho, theta, value))
}

// ---------------------------------------------------------------------------
// The digit range tree (paper §6.1) and the norm (§6.2)
// ---------------------------------------------------------------------------

/// The range tree's fan-ins, root first, for `b⋆ = 2^log_b`: the leaves are
/// `s − j(j+1)` for `j < b⋆/2`, four to a bottom node.
pub fn tree(log_b: u32) -> Vec<usize> {
    match log_b {
        3 => vec![4],
        4 => vec![2, 4],
        5 => vec![4, 4],
        6 => vec![2, 4, 4],
        _ => panic!("no range tree for b⋆ = 2^{log_b}"),
    }
}

/// Node counts per tree level, root first, leaves last.
pub fn levels(log_b: u32) -> Vec<usize> {
    let mut out = vec![1];
    for f in tree(log_b) {
        out.push(out.last().expect("root") * f);
    }
    out
}

/// The leaves `s − j(j+1)` at `s`.
pub fn leaves(log_b: u32, s: Fp2) -> Vec<Fp2> {
    (0..1u64 << (log_b - 1))
        .map(|j| s - Fp::from_u64(j * (j + 1)))
        .collect()
}

/// `Σ_c λ^c Π_{g ∈ children(c)} child_g`, children in order, `fan` each.
pub fn node_sum(children: &[Fp2], fan: usize, lambda: Fp2) -> Fp2 {
    let mut acc = Fp2::ZERO;
    let mut w = Fp2::ONE;
    for group in children.chunks(fan) {
        acc += w * group.iter().fold(Fp2::ONE, |a, &x| a * x);
        w *= lambda;
    }
    acc
}

/// What the range tree leaves: `r_virt`, `s̃(r_virt)` and on the Euclidean
/// route `z̃_int(r_virt)`.
pub struct RangeOut {
    pub point: Vec<Fp2>,
    pub s: Fp2,
    pub z: Option<Fp2>,
}

fn range(t: &mut Transcript, l: &Level, f: &Fold, tau0: &[Fp2]) -> Result<RangeOut, Error> {
    let fans = tree(l.log_b);
    check(
        f.range.len() == fans.len(),
        "the range tree has the wrong stages",
    )?;
    check(
        f.norm.is_some() == l.s_max.is_some(),
        "the norm claim does not match the route",
    )?;
    let counts = levels(l.log_b);
    let mut point = tau0.to_vec();
    let mut claims = vec![Fp2::ZERO];
    let mut out = None;
    for (i, (st, &fan)) in f.range.iter().zip(&fans).enumerate() {
        let last = i + 1 == fans.len();
        let lambda = if i == 0 {
            Fp2::ONE
        } else {
            t.challenge(PCS_CHALLENGE)
        };
        let mut claim = node_sum(&claims, 1, lambda);
        let mut zeta = Fp2::ZERO;
        if last {
            if let (Some(s_max), Some(norm)) = (l.s_max, f.norm) {
                check(
                    norm.to_u64() as u128 <= s_max,
                    "the response norm exceeds its bound",
                )?;
                t.append_scalar(PCS_MESSAGE, norm);
                zeta = t.challenge(PCS_CHALLENGE);
                claim += zeta * norm;
            }
        }
        // Every stage sums over the witness's cube, `τ₀`'s variables.
        check(
            st.rounds.len() == tau0.len(),
            "a range stage has the wrong rounds",
        )?;
        let degree = (fan + 1).max(2);
        let (next, fin) = rounds(t, &st.rounds, degree, claim)?;
        let want = if last {
            1 + l.s_max.is_some() as usize
        } else {
            counts[i + 1]
        };
        check(
            st.claims.len() == want,
            "a range stage leaves the wrong claims",
        )?;
        t.append_ext(PCS_MESSAGE, &st.claims);
        let children = if last {
            leaves(l.log_b, st.claims[0])
        } else {
            st.claims.clone()
        };
        let mut expect = eq_eval(&point, &next) * node_sum(&children, fan, lambda);
        if last && l.s_max.is_some() {
            expect += zeta * st.claims[1] * st.claims[1];
        }
        check(fin == expect, "a range stage does not close")?;
        if last {
            out = Some(RangeOut {
                point: next.clone(),
                s: st.claims[0],
                z: l.s_max.map(|_| st.claims[1]),
            });
        }
        point = next;
        claims = st.claims.clone();
    }
    out.ok_or("the range tree is empty")
}

// ---------------------------------------------------------------------------
// One fold
// ---------------------------------------------------------------------------

/// One group's claims entering a fold: its point and values, and its
/// commitments' payloads, every slice in order.
pub struct Incoming<'a> {
    pub point: Vec<Fp2>,
    /// Root: one value per column, the group's columns in order, every column
    /// `2^point.len()` entries. Later: the one value of the whole witness.
    pub values: Vec<Fp2>,
    pub payloads: Vec<&'a [Fp]>,
}

/// A packing group's claims (paper (59), (71)): its `point`'s segments under
/// its level `l`, and a claim per value — per column at the root, one
/// otherwise — on the column's blocks, the group's from block `first` of the
/// fold, each weighed by its entry of `weights`.
pub fn pack_claims(
    l: &Level,
    first: usize,
    point: &[Fp2],
    values: &[Fp2],
    weights: &[Fp2],
) -> PackGroup {
    let log_stride = l.stride().trailing_zeros() as usize;
    let log_dc = l.family.dim.trailing_zeros() as usize;
    let log_m = l.m.trailing_zeros() as usize;
    let r = point;
    let r_pack = r[..log_stride].to_vec();
    let r_tail = r[log_stride..log_stride + log_dc].to_vec();
    let lo = log_stride + log_dc;
    let r_pos = r[lo..lo + log_m].to_vec();
    let r_blk = r[lo + log_m..].to_vec();
    let columns = values.len();
    let per_column = l.blocks / columns;
    let claims = (0..columns)
        .map(|c| Claim {
            first: first + c * per_column,
            blocks: per_column,
            r_blk: r_blk.clone(),
            weight: weights[c],
            value: values[c],
        })
        .collect();
    PackGroup {
        r_pack,
        r_tail,
        r_pos,
        claims,
    }
}

/// The batching weights: `1` for one claim, else `ζ^c` (paper (71)).
pub fn batch_weights(t: &mut Transcript, n: usize) -> Vec<Fp2> {
    if n == 1 {
        return vec![Fp2::ONE];
    }
    let zeta = t.challenge(PCS_CHALLENGE);
    let mut w = Fp2::ONE;
    (0..n)
        .map(|_| {
            let x = w;
            w *= zeta;
            x
        })
        .collect()
}

/// The successor's payload lengths: per slice of level `next`, or the
/// terminal's inner images, one a block (R6), over `input_len`, fold `h`'s
/// successor's class ([`Layout::class`]).
pub fn successor_shape(s: &Schedule, h: usize, input_len: usize) -> (usize, usize) {
    match s.next(h) {
        Some(n) => {
            let lay = Layout::new(&[(n, vec![n.blocks])]);
            let each = if n.compress { D_F2 } else { n.n_b * D_C };
            (lay.slices.len(), each)
        }
        None => {
            let tm = &s.terminal;
            (input_len.div_ceil(tm.d_a * tm.m), tm.n_a * tm.d_a)
        }
    }
}

/// The fused sumcheck's `κ̃(r₂) = γ·eq(r_virt, r₂) + ζ_bin·eq_Ibin(r_virt, r₂)`,
/// chunk by chunk: the reference of [`kappa`], which the verifier runs.
pub fn kappa_at(lay: &Layout, r_virt: &[Fp2], r2: &[Fp2], gamma: Fp2, zeta: Fp2) -> Fp2 {
    let mut bin = Fp2::ZERO;
    let low = eq_eval(&r_virt[..6], &r2[..6]);
    for s in lay.binary() {
        for c in s.start / CHUNK..(s.start + s.len) / CHUNK {
            bin += eq_at(&r_virt[6..], c) * eq_at(&r2[6..], c);
        }
    }
    gamma * eq_eval(r_virt, r2) + zeta * bin * low
}

/// Verify fold `h`, whose groups' claims are `inc`, one a part of
/// [`Schedule::parts`]`(h)`; returns the claim it passes on, `(r₂, w̃(r₂))`,
/// and Akita-R's setup claim, unchecked (`docs/spec/pcs.md` §4.1). Akita-R
/// reads no setup, and `setup` is empty; Akita-G reads `setup` (§9).
fn fold(
    t: &mut Transcript,
    s: &Schedule,
    h: usize,
    inc: &[Incoming],
    f: &Fold,
    setup: &[Fp],
) -> Result<(Vec<Fp2>, Fp2, Option<SetupClaim>), Error> {
    let parts = s.parts(h);
    // Every field the fold's groups share is the first's.
    let l = parts[0].0;
    let lay = Layout::new(&parts);
    debug_assert_eq!(inc.len(), parts.len());
    // Each group's commitments: one payload a slice, of its level's length.
    for (((g, _), at), gi) in parts.iter().zip(&lay.groups).zip(inc) {
        check(
            gi.payloads.len() == at.slices.len(),
            "the input commitment has the wrong slices",
        )?;
        let payload_len = if g.compress { D_F2 } else { g.n_b * D_C };
        check(
            gi.payloads.iter().all(|p| p.len() == payload_len),
            "a commitment payload has the wrong length",
        )?;
    }
    check(
        f.tensor.is_some() == (l.method == Method::Trace),
        "the tensor reduction does not match the level",
    )?;
    // 0. The tensor reduction of an evaluation-trace level, whose input is
    // one group.
    let traced = match &f.tensor {
        Some(tp) => Some(tensor(t, tp, &inc[0].point, inc[0].values[0])?),
        None => None,
    };
    // 1. The opening payloads, one per opening slice, their count and lengths
    // the schedule's; every one is absorbed before any challenge of the fold.
    check(
        f.opening.len() == lay.opens.len(),
        "the opening has the wrong slices",
    )?;
    let open_len = if l.compress { D_F2 } else { l.n_d * D_C };
    check(
        f.opening.iter().all(|p| p.len() == open_len),
        "an opening payload has the wrong length",
    )?;
    for p in &f.opening {
        t.append_scalars(PCS_MESSAGE, p);
    }
    // 2. The scalar weights, over every claim of every group in order, then
    // the fold challenges under the nonce, one a block of the fold.
    let opening = match traced {
        None => {
            let weights = batch_weights(t, inc.iter().map(|g| g.values.len()).sum());
            let mut claims = 0;
            let groups = parts
                .iter()
                .zip(&lay.groups)
                .zip(inc)
                .map(|(((g, _), at), gi)| {
                    let n = gi.values.len();
                    claims += n;
                    let weights = &weights[claims - n..claims];
                    pack_claims(g, at.first, &gi.point, &gi.values, weights)
                });
            Opening::Pack(groups.collect())
        }
        Some((rho, theta, value)) => {
            let log_m = l.m.trailing_zeros() as usize;
            let lp = (l.d_a / 2).trailing_zeros() as usize;
            Opening::Trace {
                rho_pack: rho[..lp].to_vec(),
                rho_pos: rho[lp..lp + log_m].to_vec(),
                rho_blk: rho[lp + log_m..].to_vec(),
                theta,
                value,
            }
        }
    };
    check(f.nonce < crate::params::NONCES, "the nonce is out of range")?;
    t.append_scalar(PCS_MESSAGE, Fp::from_u64(f.nonce as u64));
    let root = t.challenge(PCS_CHALLENGE);
    let chal = fold_challenges(t.suite(), root, f.nonce, l.family, lay.blocks)
        .ok_or("a challenge coordinate refuses the nonce")?;
    // 3. The successor: its class, padding included, is the next input.
    let (count, each) = successor_shape(s, h, lay.class());
    check(
        f.successor.len() == count,
        "the successor has the wrong slices",
    )?;
    check(
        f.successor.iter().all(|p| p.len() == each),
        "a successor payload has the wrong length",
    )?;
    for p in &f.successor {
        t.append_scalars(PCS_MESSAGE, p);
    }
    // 4. Ring reduction, range, norm, relation (paper Fig. 6), over the
    // witness's `2^μ` entries.
    let mu = lay.vars();
    let rows = lay.rows();
    let alpha = t.challenge(PCS_CHALLENGE);
    let tau0 = challenges(t, mu);
    let tau1 = challenges(t, log2_ceil(rows));
    let rg = range(t, l, f, &tau0)?;
    let eta_norm = if l.s_max.is_some() {
        t.challenge(PCS_CHALLENGE)
    } else {
        Fp2::ZERO
    };
    let zeta_bin = if l.compress {
        t.challenge(PCS_CHALLENGE)
    } else {
        Fp2::ZERO
    };
    let gamma = t.challenge(PCS_CHALLENGE);
    let mut payloads: Vec<Vec<Fp>> = inc
        .iter()
        .flat_map(|g| g.payloads.iter().map(|p| p.to_vec()))
        .collect();
    payloads.extend(f.opening.iter().cloned());
    // Akita-R's verifier reads no setup: the rows' setup part is the
    // prover's `σ_S`, proved by the scan (`docs/spec/pcs.md` §4.1).
    let public = Public {
        parts: &parts,
        layout: &lay,
        setup,
        challenges: &chal,
        alpha,
        opening: &opening,
        payloads: &payloads,
    };
    // The fused sumcheck (paper (125), (93)): its challenges first, then the
    // relation's target and its local weight at r₂, from its run families'
    // factors (R9).
    check(
        f.fused.len() == mu,
        "the fused sumcheck has the wrong rounds",
    )?;
    let r2 = absorb_rounds(t, &f.fused, 3)?;
    t.append_ext(PCS_MESSAGE, &[f.value]);
    // 5. `σ_S`: Akita-R's the prover's, absorbed before the check that reads
    // it and before the scan's first challenge (§4.1); Akita-G's read from
    // the setup, the fold sending no scan (§9).
    let eq_rows = eq_table(&tau1);
    let sigma_s = match s.profile {
        Profile::R => sigma(t, &f.setup),
        Profile::G => {
            check(f.setup == Scan::default(), "an Akita-G fold carries a scan")?;
            sigma_direct(&public, &eq_rows, &r2)
        }
    };
    let norm = l.s_max.map(|_| (eta_norm, rg.point.as_slice()));
    let m_local = crate::local::local(&public, &eq_rows, &r2, norm);
    let (local, targets) = (m_local.value(), m_local.targets);
    let kappa = kappa(&lay, &rg.point, &r2, gamma, zeta_bin);
    // A debug build holds the factors to the runs and to the walk's local
    // terms, their references, and κ̃ to the chunks.
    #[cfg(debug_assertions)]
    {
        let runs = crate::contract::contract(&public, &eq_rows, &r2, norm);
        assert_eq!(
            (local, &targets),
            (runs.0, &runs.1),
            "the factors give the runs"
        );
        let mut walk = Contraction::new(&public, norm.map(|(_, r)| r), &r2);
        let walked = crate::relation::terms(&public, &mut |row, c, p, w, kind| {
            if kind == crate::relation::Kind::Local {
                walk.add(eq_rows[row] * w, c, p)
            }
        });
        if let Some((eta, r)) = norm {
            crate::relation::norm_binding(l, &lay, eta, r, &mut |c, p, w| walk.add(w, c, p));
        }
        assert_eq!(
            (walk.value(), &walked),
            (local, &targets),
            "the factors walk"
        );
        assert_eq!(kappa_at(&lay, &rg.point, &r2, gamma, zeta_bin), kappa);
    }
    let target = targets
        .iter()
        .zip(&eq_rows)
        .fold(Fp2::ZERO, |a, (&y, &e)| a + y * e);
    let claim = target + gamma * rg.s + eta_norm * rg.z.unwrap_or(Fp2::ZERO);
    let fin = replay(&f.fused, &r2, claim);
    let v = f.value;
    check(
        fin == v * (local + sigma_s) + kappa * v * (v + Fp2::ONE),
        "the fused sumcheck does not close",
    )?;
    // 6. Akita-R's scan: `σ_S = Σ_p S[p]·ω(p)` to the setup claim
    // `S̃(ρ) = s`, `ω̃` at `ρ` from the rows' public inputs alone.
    let setup_claim = match s.profile {
        Profile::R => Some(scan(t, &f.setup, |rho| {
            weight_at(&public, &eq_rows, &r2, rho)
        })?),
        Profile::G => None,
    };
    Ok((r2, v, setup_claim))
}

/// The walk's sink, the reference of [`local`], which the verifier runs, and
/// of [`contract`]: `Σ weight·eq(r₂, chunk·64 + k)·pattern(k)`, as
/// `Σ weight·eq(r₂[6..], chunk)·G(pattern)` with `G(p) = Σ_k p(k)·eq(r₂[..6], k)`.
/// `eq(r₂[6..], ·)` is two half tables, as the sumcheck prover keeps `eq`:
/// a chunk's is the product of its low bits' and its high bits', so the
/// tables hold about twice the square root of the witness's chunks, never one
/// entry a chunk.
///
/// [`contract`]: crate::contract::contract
/// [`local`]: crate::local::local
pub struct Contraction {
    lo: Vec<Fp2>,
    hi: Vec<Fp2>,
    bits: usize,
    g: Vec<Fp2>,
    acc: Fp2,
}

impl Contraction {
    /// The contraction at `r₂` of fold `p`'s relation, `r_virt` the range
    /// tree's point on the Euclidean route.
    pub fn new(p: &Public, r_virt: Option<&[Fp2]>, r2: &[Fp2]) -> Contraction {
        let pats = Patterns::new(p, r_virt);
        let low = eq_table(&r2[..6]);
        let mut g = vec![Fp2::ZERO; pats.count()];
        for pat in pats.all() {
            g[pat.index()] = (0..CHUNK).fold(Fp2::ZERO, |a, k| a + pats.get(pat, k) * low[k]);
        }
        let rest = &r2[6..];
        let bits = rest.len() / 2;
        Contraction {
            lo: eq_table(&rest[..bits]),
            hi: eq_table(&rest[bits..]),
            bits,
            g,
            acc: Fp2::ZERO,
        }
    }

    /// Add `w` times chunk `chunk` weighed by `p`.
    pub fn add(&mut self, w: Fp2, chunk: usize, p: Pat) {
        self.acc += w * self.at(chunk, p);
    }

    /// Chunk `chunk` weighed by `p` at `r₂`: `Σ_k p(k)·eq(r₂, chunk·64 + k)`.
    pub fn at(&self, chunk: usize, p: Pat) -> Fp2 {
        let eq = self.lo[chunk & ((1 << self.bits) - 1)] * self.hi[chunk >> self.bits];
        eq * self.g[p.index()]
    }

    /// Everything added so far.
    pub fn value(&self) -> Fp2 {
        self.acc
    }
}

// ---------------------------------------------------------------------------
// The terminal (paper §8.2)
// ---------------------------------------------------------------------------

/// The Rice parameter of the terminal's response: `⌊log2 σ⌋` for the
/// per-coefficient scale `σ² = S_max / N_z`.
pub fn rice_k(tm: &Terminal) -> u32 {
    let per = (tm.s_max / (tm.m * tm.d_a) as u128).max(1);
    (127 - per.leading_zeros()) / 2
}

/// Signed Rice coding with parameter `k`: zigzag, then the quotient in unary
/// and `k` low bits, least significant first, the last byte's padding zero —
/// the one code [`rice_decode`] accepts.
pub fn rice_encode(z: &[i64], k: u32) -> Vec<u8> {
    let mut bits: Vec<bool> = Vec::new();
    for &v in z {
        let zz = ((v << 1) ^ (v >> 63)) as u64;
        bits.extend(core::iter::repeat_n(true, (zz >> k) as usize));
        bits.push(false);
        for i in 0..k {
            bits.push((zz >> i) & 1 == 1);
        }
    }
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (i, b) in bits.into_iter().enumerate() {
        if b {
            out[i / 8] |= 1 << (i % 8);
        }
    }
    out
}

/// Decode `n` signed Rice-coded coefficients with parameter `k`: zigzag, `k`
/// low bits, the rest in unary. Refuses an unterminated or overlong code and
/// nonzero padding.
pub fn rice_decode(bytes: &[u8], n: usize, k: u32, max_unary: usize) -> Result<Vec<i64>, Error> {
    let total = bytes.len() * 8;
    let mut at = 0;
    let bit = |i: usize| (bytes[i / 8] >> (i % 8)) & 1;
    let mut out = Vec::with_capacity(n);
    let mut unary = 0;
    for _ in 0..n {
        let mut q = 0u64;
        loop {
            check(at < total, "the response code ends early")?;
            let b = bit(at);
            at += 1;
            if b == 0 {
                break;
            }
            q += 1;
            unary += 1;
            check(unary <= max_unary, "the response code is too long")?;
        }
        let mut r = 0u64;
        for i in 0..k {
            check(at < total, "the response code ends early")?;
            r |= (bit(at) as u64) << i;
            at += 1;
        }
        let zz = (q << k) | r;
        out.push(((zz >> 1) as i64) ^ -((zz & 1) as i64));
    }
    check(
        at.div_ceil(8) == bytes.len(),
        "the response code has trailing bytes",
    )?;
    check(
        (at..total).all(|i| bit(i) == 0),
        "the response code has nonzero padding",
    )?;
    Ok(out)
}

/// The response's lanes (`docs/spec/pcs.md` §7.2, R7): each coefficient as
/// the field `z + Z ∈ [0, 2Z]`, `Z = ⌊√S_max⌋`, and `k` fields a lane,
/// `Σ_{i<k} f_i·2^{w·i}` for `(w, k)` = [`lanes`]`(S_max)`, coefficients in
/// order and the last lane's tail zero. Every coefficient lies in `[−Z, Z]`,
/// as each of a response within its bound does. A planned terminal's `S_max`
/// has a rank row, which keeps `w` far below 63: a lane holds a field.
pub fn pack_lanes(z: &[i64], s_max: u128) -> Vec<Fp> {
    let top = isqrt(s_max) as i64;
    let (w, k) = lanes(s_max);
    z.chunks(k)
        .map(|fields| {
            let lane = fields.iter().enumerate().fold(0u64, |acc, (i, &x)| {
                debug_assert!(x.unsigned_abs() <= top as u64, "a coefficient in [−Z, Z]");
                acc | ((x + top) as u64) << (w as usize * i)
            });
            Fp::from_u64(lane)
        })
        .collect()
}

/// The terminal's response from its Rice `code` (R7), decoded under its
/// unary cap: `z`, held to `‖z‖² ≤ S_max` on the integers (paper Lemma 10.34,
/// terminal), and the lanes the transcript absorbs, packed from `z`, which
/// the bound keeps in `[−Z, Z]`.
pub fn response(tm: &Terminal, code: &[u8]) -> Result<(Vec<i64>, Vec<Fp>), Error> {
    let n = tm.m * tm.d_a;
    let k = rice_k(tm);
    let max_unary = ((2 * isqrt(n as u128 * tm.s_max)) >> k) as usize + n;
    let z = rice_decode(code, n, k, max_unary)?;
    let norm = z.iter().fold(0u128, |a, &x| {
        a.saturating_add((x as i128 * x as i128) as u128)
    });
    check(norm <= tm.s_max, "the terminal response exceeds its bound")?;
    let packed = pack_lanes(&z, tm.s_max);
    Ok((z, packed))
}

/// The terminal scan's weight (`docs/spec/pcs.md` §7.2): `ω_T((k·m + j)·d +
/// ℓ) = w_k·α_T^ℓ·z̃_j(α_T)` on the `A_term` view of shape `(n_A, m, d)`,
/// given the row weights `w` and `za[j] = z̃_j(α_T)`, so that
/// `Σ_p S[p]·ω_T(p) = Σ_k w_k·Σ_j Ã_{k,j}(α_T)·z̃_j(α_T)`, (159)'s `A_term`
/// part. The table the prover's scan runs over, and the reference
/// [`terminal_weight_at`] is held to.
pub fn terminal_weight(tm: &Terminal, alpha: Fp2, w: &[Fp2], za: &[Fp2]) -> Vec<Fp2> {
    let pows = powers(alpha, tm.d_a);
    let mut omega = Vec::with_capacity(tm.n_a * tm.m * tm.d_a);
    for &wk in w {
        for &zj in za {
            let c = wk * zj;
            omega.extend(pows.iter().map(|&a| c * a));
        }
    }
    omega
}

/// `ω̃_T(ρ)`, [`terminal_weight`]'s extension at `ρ` (`docs/spec/pcs.md`
/// §4.2): the product of its three axes' sums — `ℓ` the low `log₂ d` bits,
/// `j` the next `log₂ m`, `k` the rest, at zero past the view —
/// `Π_b (1 − ρ_b + ρ_b·α_T^{2^b})` over `ℓ`, `Σ_j z̃_j(α_T)·eq(ρ, j)` over the
/// `m` columns and `Σ_k w_k·eq(ρ, k)` over the rows. About `m + n_A·log₂|ρ|`
/// products, and no setup coefficient.
pub fn terminal_weight_at(tm: &Terminal, alpha: Fp2, w: &[Fp2], za: &[Fp2], rho: &[Fp2]) -> Fp2 {
    let lo = tm.d_a.trailing_zeros() as usize;
    let mid = lo + tm.m.trailing_zeros() as usize;
    let (mut coef, mut a) = (Fp2::ONE, alpha);
    for &r in &rho[..lo] {
        coef *= Fp2::ONE - r + r * a;
        a = a * a;
    }
    let cols = eq_table(&rho[lo..mid])
        .iter()
        .zip(za)
        .fold(Fp2::ZERO, |acc, (&e, &z)| acc + e * z);
    let rows = w
        .iter()
        .enumerate()
        .fold(Fp2::ZERO, |acc, (k, &wk)| acc + wk * eq_at(&rho[mid..], k));
    coef * cols * rows
}

/// Verify the terminal (`docs/spec/pcs.md` §7.2; paper §8.2) of the claim
/// `w̃(point) = value` on the final fold's successor, `len` entries whose
/// blocks' inner images `images` the final fold sent and the transcript has
/// absorbed (R6): (159) and (160) as identities at `α_T`, drawn after every
/// input of every row (R5), then (161); the response read from its Rice
/// encoding (form byte 0) and absorbed as its lanes (R7). Reads no setup and forms no ring
/// product: (159)'s `A_term` part is the prover's `σ_T`, proved by its scan.
/// Returns the scan's setup claim, unchecked.
pub fn terminal(
    t: &mut Transcript,
    tm: &Terminal,
    point: &[Fp2],
    value: Fp2,
    len: usize,
    images: &[Vec<Fp>],
    p: &crate::proof::Terminal,
) -> Result<SetupClaim, Error> {
    let claim = terminal_at(t, tm, point, value, len, images, p, None)?;
    Ok(claim.expect("Akita-R's terminal leaves its scan's claim"))
}

/// [`terminal`], or with `setup` Akita-G's exact terminal (§9): no quotient,
/// no `α_T` and no scan; (159) and (160) checked in `R_d`, `A_term` read from
/// `setup`; no claim.
#[allow(clippy::too_many_arguments)]
fn terminal_at(
    t: &mut Transcript,
    tm: &Terminal,
    point: &[Fp2],
    value: Fp2,
    len: usize,
    images: &[Vec<Fp>],
    p: &crate::proof::Terminal,
    setup: Option<&[Fp]>,
) -> Result<Option<SetupClaim>, Error> {
    let d = tm.d_a;
    let blocks = len.div_ceil(d * tm.m);
    check(
        images.len() == blocks && images.iter().all(|i| i.len() == tm.n_a * d),
        "the terminal's inner images have the wrong shape",
    )?;
    // 1. The tensor reduction, to `θ·f̄(ρ)` at `ρ = (ρ_pack, ρ_pos, ρ_blk)`.
    let (rho, theta, fin) = tensor(t, &p.tensor, point, value)?;
    // 2. Every block's partial (R6), before the nonce.
    check(
        p.partials.len() == blocks,
        "the terminal has the wrong partials",
    )?;
    check(
        p.partials.iter().all(|e| e.len() == d),
        "a terminal partial has the wrong length",
    )?;
    for e in &p.partials {
        t.append_scalars(PCS_MESSAGE, e);
    }
    // 3. The nonce, then a challenge a block.
    check(p.nonce < crate::params::NONCES, "the nonce is out of range")?;
    t.append_scalar(PCS_MESSAGE, Fp::from_u64(p.nonce as u64));
    let root = t.challenge(PCS_CHALLENGE);
    let chal = fold_challenges(t.suite(), root, p.nonce, tm.family, blocks)
        .ok_or("a challenge coordinate refuses the nonce")?;
    // 4. The response within its bound, absorbed as its lanes (R7).
    let (z, packed) = response(tm, &p.response)?;
    t.append_scalars(PCS_MESSAGE, &packed);
    let lp = (d / 2).trailing_zeros() as usize;
    let log_m = tm.m.trailing_zeros() as usize;
    let eq_pos = eq_table(&rho[lp..lp + log_m]);
    let zf: Vec<Fp> = z.iter().map(|&x| fp(x)).collect();
    let scanned = match setup {
        Some(setup) => {
            check(
                p.quotients.is_empty() && p.setup == Scan::default(),
                "an Akita-G terminal carries a quotient or a scan",
            )?;
            exact(setup, tm, images, &p.partials, &chal, &zf, &eq_pos)?;
            None
        }
        None => Some(evaluated(t, tm, images, p, &chal, &zf, &eq_pos)?),
    };
    // (161): `θ·Σ_i eq(ρ_blk, i)·T(e_i)` is the tensor reduction's value.
    let weights = trace_weights(&eq_table(&rho[..lp]));
    let eq_blk = eq_table(&rho[lp + log_m..]);
    let sum = p
        .partials
        .iter()
        .zip(&eq_blk)
        .fold(Fp2::ZERO, |acc, (e, &b)| {
            acc + b * e
                .iter()
                .zip(&weights)
                .fold(Fp2::ZERO, |a, (&x, &wt)| a + wt * x)
        });
    check(theta * sum == fin, "the terminal evaluation does not match")?;
    // 8. Akita-R's scan: `σ_T = Σ_p S[p]·ω_T(p)` to the setup claim
    // `S̃(ρ_T) = s_T`, `ω̃_T(ρ_T)` from its three axes.
    match scanned {
        Some((alpha, w, za)) => {
            scan(t, &p.setup, |r| terminal_weight_at(tm, alpha, &w, &za, r)).map(Some)
        }
        None => Ok(None),
    }
}

/// Akita-G's (159) and (160) in `R_d` (§9): `A_term·z = Σ_i c_i·t_i` row by
/// row, `A_term` read from `setup`, and `Σ_i c_i·e_i = Σ_x ψ(a_x)·z_x`.
fn exact(
    setup: &[Fp],
    tm: &Terminal,
    images: &[Vec<Fp>],
    partials: &[Vec<Fp>],
    chal: &[crate::ring::Sparse],
    z: &[Fp],
    eq_pos: &[Fp2],
) -> Result<(), Error> {
    let d = tm.d_a;
    let zero = || alloc::vec![Fp::ZERO; d];
    let c: Vec<Vec<Fp>> = chal.iter().map(|c| c.dense(d)).collect();
    for k in 0..tm.n_a {
        let (mut az, mut ct) = (zero(), zero());
        for (j, zj) in z.chunks(d).enumerate() {
            mul_acc(&mut az, zj, view(setup, tm.m, d, k, j));
        }
        for (ci, image) in c.iter().zip(images) {
            mul_acc(&mut ct, ci, &image[k * d..(k + 1) * d]);
        }
        check(az == ct, "the terminal's inner images do not hold")?;
    }
    let (mut ce, mut az) = (zero(), zero());
    for (ci, e) in c.iter().zip(partials) {
        mul_acc(&mut ce, ci, e);
    }
    for (zx, &a) in z.chunks(d).zip(eq_pos) {
        mul_acc(&mut az, &psi(a, d), zx);
    }
    check(ce == az, "the terminal's partials do not hold")
}

/// Akita-R's (159) and (160) at `α_T` (R5): the quotients absorbed, `α_T`
/// and the row weights drawn, `σ_T` absorbed, both rows checked. Returns
/// `α_T`, the row weights and `z̃_j(α_T)`, which the scan's weight reads.
#[allow(clippy::type_complexity)]
fn evaluated(
    t: &mut Transcript,
    tm: &Terminal,
    images: &[Vec<Fp>],
    p: &crate::proof::Terminal,
    chal: &[crate::ring::Sparse],
    zf: &[Fp],
    eq_pos: &[Fp2],
) -> Result<(Fp2, Vec<Fp2>, Vec<Fp2>), Error> {
    let d = tm.d_a;
    // 5. The quotients, `r_k` for each row of (159) then `r_e`, each of
    // `d − 1` coefficients: every one is absorbed before `α_T`.
    check(
        p.quotients.len() == tm.n_a + 1,
        "the terminal has the wrong quotients",
    )?;
    check(
        p.quotients.iter().all(|r| r.len() == d - 1),
        "a terminal quotient has the wrong length",
    )?;
    for r in &p.quotients {
        t.append_scalars(PCS_MESSAGE, r);
    }
    // 6. `α_T`, fresh after the last quotient coefficient and not the final
    // fold's `α`, then the row weights `w_k = eq(τ_T, k)` (R5).
    let alpha = t.challenge(PCS_CHALLENGE);
    let tau = challenges(t, log2_ceil(tm.n_a));
    let w: Vec<Fp2> = (0..tm.n_a).map(|k| eq_at(&tau, k)).collect();
    // 7. `σ_T`, absorbed before (159) reads it and before its scan's first
    // challenge.
    let sigma_t = sigma(t, &p.setup);
    // The rows' inputs at `α_T`, each lift's value: `c̃_i(α_T)` from its
    // positions, and `z̃_j(α_T)` once for (160) and (159)'s weight.
    let pows = powers(alpha, d + 1);
    let wrap = pows[d] + Fp2::ONE;
    let c: Vec<Fp2> = chal.iter().map(|c| c.eval(&pows)).collect();
    let za: Vec<Fp2> = zf.chunks(d).map(|zj| eval(zj, &pows)).collect();
    // (159) at `α_T`: `σ_T = Σ_k w_k·(Σ_i c̃_i·t̃_{i,k} + (α_T^d + 1)·r_k)`.
    let rows = w
        .iter()
        .zip(&p.quotients)
        .enumerate()
        .fold(Fp2::ZERO, |acc, (k, (&wk, r))| {
            let images_k = images.iter().zip(&c).fold(Fp2::ZERO, |a, (image, &ci)| {
                a + ci * eval(&image[k * d..(k + 1) * d], &pows)
            });
            acc + wk * (images_k + wrap * eval(r, &pows))
        });
    check(
        sigma_t == rows,
        "the terminal's inner images do not hold at α_T",
    )?;
    // (160) at `α_T`: `Σ_i c̃_i·ẽ_i = Σ_x ψ̃(a_x)·z̃_x + (α_T^d + 1)·r_e`, each
    // `a_x = eq(ρ_pos, x) ∈ E` the ring element `ψ(a_x)`, never the scalar.
    let partials = p
        .partials
        .iter()
        .zip(&c)
        .fold(Fp2::ZERO, |a, (e, &ci)| a + ci * eval(e, &pows));
    let (quarter, three) = (pows[d / 4], pows[3 * d / 4]);
    let embedded = eq_pos.iter().zip(&za).fold(Fp2::ZERO, |a, (&ax, &zx)| {
        a + embed_eval(ax, quarter, three) * zx
    });
    check(
        partials == embedded + wrap * eval(&p.quotients[tm.n_a], &pows),
        "the terminal's partials do not hold at α_T",
    )?;
    Ok((alpha, w, za))
}

/// `⌊√n⌋`.
pub fn isqrt(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut x = 1u128 << (128 - n.leading_zeros()).div_ceil(2);
    loop {
        let y = (x + n / x) / 2;
        if y >= x {
            return x;
        }
        x = y;
    }
}

// ---------------------------------------------------------------------------
// The opening batch
// ---------------------------------------------------------------------------

/// One shard of an opening batch (`docs/spec/pcs.md` §7): its nonempty column
/// groups' commitments in layout order, each with its column count; its
/// point, whose length is every column's variable count; and one value per
/// column, group-major.
#[derive(Clone, Debug)]
pub struct Shard<'a> {
    pub commitments: Vec<(&'a Commitment, usize)>,
    pub point: &'a [Fp2],
    pub values: &'a [Fp2],
}

/// Verify that every shard of an opening batch, in order, takes its values
/// at its point given the setup claim this returns, a group a shard
/// (`docs/spec/pcs.md` §7.1). `t` is the caller's live transcript, which has
/// absorbed everything that fixes the batch: every shard's commitments,
/// point and claims.
///
/// It takes no setup: every setup read is a scan's, reduced to a claim. The
/// claim `(ρ*, s*)`, the merge of every scan's (`docs/spec/pcs.md` §7.3), is
/// returned unchecked: the opening is accepted only once
/// [`check_claim`](crate::setup::check_claim) holds it to the prefix.
pub fn verify(t: &mut Transcript, shards: &[Shard], proof: &Proof) -> Result<SetupClaim, Error> {
    check(
        proof.prefix.is_empty(),
        "an Akita-R opening has prefix values",
    )?;
    let claim = batch(t, shards, proof, None)?;
    Ok(claim.expect("Akita-R leaves its merged claim"))
}

/// The setup prefix's two fixed columns an Akita-G batch opens (W5;
/// `docs/spec/pcs.md` §9.1): their commitment, its columns the prefix's
/// first and second `2^(N−1)` coefficients, and the setup claim
/// `S̃(ρ*) = s*` they discharge.
#[derive(Clone, Copy, Debug)]
pub struct Prefix<'a, const N: usize = { crate::params::SETUP_VARS }> {
    pub commitment: &'a Commitment,
    pub claim: &'a SetupClaim<N>,
}

/// Verify an Akita-G opening batch (`docs/spec/pcs.md` §9): [`verify`]'s
/// batch in direct mode, reading `setup`, at least the schedule's
/// [`setup_need`], with the exact terminal, leaving no claim. With `prefix`,
/// the proof's two prefix values `v₀, v₁` are absorbed first and held to
/// `(1 − ρ*_{N−1})·v₀ + ρ*_{N−1}·v₁ = s*`, and the batch opens the prefix
/// columns at `ρ*`'s first `N − 1` coordinates to them, its last group: so
/// it checks `S̃(ρ*) = s*`. `t` has absorbed every shard's commitments,
/// point and claims, and the claim `(ρ*, s*)`.
pub fn verify_g<const N: usize>(
    t: &mut Transcript,
    setup: &[Fp],
    shards: &[Shard],
    prefix: Option<Prefix<N>>,
    proof: &Proof,
) -> Result<(), Error> {
    let mut all = shards.to_vec();
    match prefix {
        Some(Prefix { commitment, claim }) => {
            check(
                proof.prefix.len() == 2,
                "the opening has not two prefix values",
            )?;
            t.append_ext(PCS_MESSAGE, &proof.prefix);
            let top = claim.rho[N - 1];
            check(
                (Fp2::ONE - top) * proof.prefix[0] + top * proof.prefix[1] == claim.s,
                "the prefix values do not give the setup claim",
            )?;
            all.push(Shard {
                commitments: vec![(commitment, 2)],
                point: &claim.rho[..N - 1],
                values: &proof.prefix,
            });
        }
        None => check(proof.prefix.is_empty(), "the opening has prefix values")?,
    }
    batch(t, &all, proof, Some(setup)).map(|_| ())
}

/// The batch's verifier under Akita-R, or with `setup` under Akita-G: its
/// merged setup claim, or none.
fn batch(
    t: &mut Transcript,
    shards: &[Shard],
    proof: &Proof,
    setup: Option<&[Fp]>,
) -> Result<Option<SetupClaim>, Error> {
    // The refusals of `docs/spec/pcs.md` §7.2, in its order, each over every
    // shard, and every one before any message is read.
    check(!shards.is_empty(), "an opening batch has no shard")?;
    check(
        shards.iter().all(|sh| sh.point.len() >= 12),
        "a shard's point has fewer than 12 variables",
    )?;
    check(
        shards
            .iter()
            .all(|sh| sh.commitments.iter().all(|&(_, columns)| columns > 0)),
        "a column group has no column",
    )?;
    check(
        shards.iter().all(|sh| {
            let columns = sh
                .commitments
                .iter()
                .try_fold(0usize, |a, c| a.checked_add(c.1));
            columns == Some(sh.values.len())
        }),
        "a shard has not one value per column",
    )?;
    let shapes: Vec<Shape> = shards
        .iter()
        .map(|sh| Shape {
            num_vars: u32::try_from(sh.point.len()).unwrap_or(u32::MAX),
            columns: sh.commitments.iter().map(|c| c.1).collect(),
        })
        .collect();
    // Every commitment of its shard's root level's shape (§3), the root level
    // found once a distinct shape; a shape with none fits no commitment.
    let mut roots: Vec<(&Shape, Option<Level>)> = Vec::new();
    for (sh, shape) in shards.iter().zip(&shapes) {
        let at = match roots.iter().position(|(s, _)| *s == shape) {
            Some(at) => at,
            None => {
                roots.push((shape, shape.root()));
                roots.len() - 1
            }
        };
        let root = roots[at].1.as_ref();
        check(
            sh.commitments
                .iter()
                .all(|&(c, columns)| root.is_some_and(|r| shape.fits_root(r, c, columns))),
            "a commitment is not of its root level's shape",
        )?;
    }
    let profile = setup.map_or(Profile::R, |_| Profile::G);
    let s = Schedule::plan_in(profile, &shapes).map_err(|r| r.message())?;
    check(
        setup.is_none_or(|x| x.len() >= setup_need(&s)),
        "the setup is shorter than the schedule's views",
    )?;
    check(
        proof.folds.len() == s.folds(),
        "the proof has the wrong folds",
    )?;
    // The root's claims, one entry a group: its shard's point, and its column
    // groups' values and payloads.
    let mut inc: Vec<Incoming> = s
        .groups
        .iter()
        .map(|g| {
            let sh = &shards[g.shard];
            let columns = |c: &[(&Commitment, usize)]| c.iter().map(|c| c.1).sum::<usize>();
            let from = columns(&sh.commitments[..g.commitments.start]);
            let to = from + columns(&sh.commitments[g.commitments.clone()]);
            Incoming {
                point: sh.point.to_vec(),
                values: sh.values[from..to].to_vec(),
                payloads: sh.commitments[g.commitments.clone()]
                    .iter()
                    .flat_map(|c| c.0 .0.iter().map(|p| p.as_slice()))
                    .collect(),
            }
        })
        .collect();
    // Every scan's setup claim, in transcript order: each fold's, then the
    // terminal's (`docs/spec/pcs.md` §7.3); none under Akita-G.
    let mut claims = Vec::with_capacity(proof.folds.len() + 1);
    let mut len = 0;
    for (h, f) in proof.folds.iter().enumerate() {
        let (r2, v, claim) = fold(t, &s, h, &inc, f, setup.unwrap_or(&[]))?;
        claims.extend(claim);
        len = Layout::new(&s.parts(h)).class();
        inc = vec![Incoming {
            point: r2,
            values: vec![v],
            payloads: f.successor.iter().map(|p| p.as_slice()).collect(),
        }];
    }
    let last = proof
        .folds
        .last()
        .ok_or("an opening has at least one fold")?;
    claims.extend(terminal_at(
        t,
        &s.terminal,
        &inc[0].point,
        inc[0].values[0],
        len,
        &last.successor,
        &proof.terminal,
        setup,
    )?);
    // The merge (§7.3): every claim, in transcript order — each fold's, then
    // the terminal's — into the one the caller's acceptance checks.
    if setup.is_some() {
        check(
            proof.terminal.merge == Merge::default(),
            "an Akita-G opening carries a merge",
        )?;
        return Ok(None);
    }
    merge(t, &claims, &proof.terminal.merge).map(Some)
}

/// The setup prefix every view of a schedule reads: its root groups', with
/// the batch's opening matrix, every later level's, and the terminal's — what
/// the prover's products with the setup read. The scans and the claims they
/// leave range over the whole setup, [`crate::params::SETUP_LEN`]
/// coefficients (`docs/spec/pcs.md` §4.1); the verifier reads none of it.
pub fn setup_need(s: &Schedule) -> usize {
    let tm = &s.terminal;
    s.groups
        .iter()
        .map(|g| &g.level)
        .chain(&s.levels)
        .map(crate::relation::setup_len)
        .fold(tm.n_a * tm.m * tm.d_a, usize::max)
}
