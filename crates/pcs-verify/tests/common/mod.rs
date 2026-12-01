//! The run-by-run contraction against its reference, the walk
//! (`docs/spec/pcs.md` §4): a fold's relation, each of its terms contracted
//! chunk by chunk by `verify::Contraction`, against `contract::contract`, at
//! random public inputs of the fold's real shape. Shared by this crate's
//! `tests/contract.rs`, on synthetic levels and shapes, and `verifier-core`'s,
//! on the menu.

#![allow(dead_code)]

use field::{Fp, Fp2};
use pcs_verify::contract::{contract, kappa};
use pcs_verify::params::{Level, Method, D_C, D_F2};
use pcs_verify::relation::{norm_binding, relation, Layout, Opening, Public};
use pcs_verify::sample::fold_challenges;
use pcs_verify::verify::{kappa_at, log2_ceil, pack_claims, Contraction};
use pcs_verify::{setup_need, Schedule};
use poly::eq_table;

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

/// What a fold's input claims look like: at the root one point a group, of
/// its shard's variables, and a value a column; after it the previous
/// successor's point, of `log2_ceil` of its length, and one value.
pub enum Claims {
    Root(Vec<(usize, usize)>),
    After(usize),
}

/// Check fold `parts`, `claims` its input's, at one random draw of its public
/// inputs from `seed`: the walk and the runs give one contraction, one set of
/// row targets and one `κ̃`.
pub fn check_fold(parts: &[(&Level, Vec<usize>)], claims: &Claims, setup: &[Fp], seed: u64) {
    let mut rng = Rng(seed);
    let lay = Layout::new(parts);
    let l = parts[0].0;
    let challenges = fold_challenges(rng.fp2(), rng.u64() as u32 % 256, l.family, lay.blocks)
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
    let mu = log2_ceil(lay.len);
    let eq_rows = eq_table(&rng.fp2s(log2_ceil(lay.rows())));
    let (r2, r_virt, eta) = (rng.fp2s(mu), rng.fp2s(mu), rng.fp2());
    let norm = l.s_max.map(|_| (eta, r_virt.as_slice()));

    // The walk: every term, chunk by chunk.
    let mut walk = Contraction::new(&public, norm.map(|(_, r)| r), &r2);
    let walked = relation(&public, &mut |row, c, p, w| {
        walk.add(eq_rows[row] * w, c, p)
    });
    if let Some((eta, r)) = norm {
        norm_binding(l, &lay, eta, r, &mut |c, p, w| walk.add(w, c, p));
    }
    // The runs.
    let (value, targets) = contract(&public, &eq_rows, &r2, norm);
    assert_eq!(targets, walked, "one relation, one set of targets");
    assert_eq!(value, walk.value(), "the runs give the walk's contraction");
    let (gamma, zeta) = (rng.fp2(), rng.fp2());
    assert_eq!(
        kappa(&lay, &r_virt, &r2, gamma, zeta),
        kappa_at(&lay, &r_virt, &r2, gamma, zeta),
        "κ̃ in closed form is the chunks' sum"
    );
}

/// Every fold of `s`, each at `draws` random draws of its public inputs, over
/// a random setup as long as the schedule reads: at the root a group's point
/// has its shard's variables.
pub fn check_schedule(s: &Schedule, draws: u64, seed: u64) {
    let mut rng = Rng(seed);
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
            check_fold(&parts, &claims, &setup, seed ^ ((h as u64) << 32) ^ d);
        }
        claims = Claims::After(log2_ceil(Layout::new(&parts).len));
    }
}
