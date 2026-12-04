//! `ω̃(ρ)` from its factors (R9, `docs/spec/pcs.md` §4.2) against its
//! reference, `setup::weight_dense`'s table extended at `ρ`, use by use
//! (`common::check_weight`): every group's `A`, every outer slice's `B`,
//! every opening slice's `D` and, with compression, every chain's `F₁` and
//! `F₂`, each its own terms at `ρ`. `common::check_fold` holds every fold the
//! other tests walk to the same — the planner's batches and synthetic levels
//! here, the menu and the standard heights' batches in `verifier-core`. These
//! levels
//! reach what a planner does not make: `B` and `D` rows that start between two
//! multiples of `δ̂`, at every `b⋆`; images of up to three rows; up to three
//! outer and opening rows; groups whose `A` and `B` views differ; slices cut
//! at commitment boundaries. And the evaluator's twins (the review packet's
//! §3d, item 2): a weight that leaves out one `B` slice, one `D` slice or one
//! compression map, or reads one's window for another's, is another weight.

mod common;

use common::{check_fold_weights, Claims, Rng};
use field::{Fp, Fp2};
use pcs_verify::params::{Level, Method, FAMILY_128, FAMILY_64, OPEN_SLICE};
use pcs_verify::relation::{setup_len, Layout};
use pcs_verify::setup::Use;
use pcs_verify::verify::log2_ceil;

/// An evaluation-trace level after the root, on the Euclidean route: `n_A`
/// inner, `n_B` outer and `n_D` opening rows, `b⋆ = 2^log_b`, its slices as
/// a planner cuts them.
fn trace(blocks: usize, n_a: usize, n_b: usize, n_d: usize, log_b: u32, compress: bool) -> Level {
    Level {
        method: Method::Trace,
        d_a: 64,
        family: FAMILY_64,
        m: 4,
        input_len: blocks * 4 * 64,
        blocks,
        src_log: 0,
        src_digits: 1,
        n_a,
        n_b,
        n_d,
        log_b,
        open_digits: 64usize.div_ceil(log_b as usize),
        fold_digits: 4,
        slice_blocks: blocks.min(32),
        open_blocks: blocks.min(OPEN_SLICE),
        compress,
        s_max: Some(1 << 40),
    }
}

/// A packing level of `blocks` blocks at `d_A = 256`: root-like (`2^16`
/// sources in four digits, `b⋆ = 2^3`), `open_blocks` its batch's, or after
/// the root (identity sources, `b⋆ = 2^4`).
#[allow(clippy::too_many_arguments)]
fn pack(
    root: bool,
    m: usize,
    n_a: usize,
    n_b: usize,
    fold_digits: usize,
    blocks: usize,
    open_blocks: usize,
    compress: bool,
) -> Level {
    let (src_log, src_digits, log_b, open_digits) =
        if root { (16, 4, 3, 22) } else { (0, 1, 4, 16) };
    Level {
        method: Method::Pack,
        d_a: 256,
        family: FAMILY_128,
        m,
        input_len: blocks * m * 256,
        blocks,
        src_log,
        src_digits,
        n_a,
        n_b,
        n_d: 2,
        log_b,
        open_digits,
        fold_digits,
        slice_blocks: blocks.min(32),
        open_blocks,
        compress,
        s_max: None,
    }
}

/// A root's claims: per group a point of its packing, tail, position and
/// block variables, and a value a column, `columns` dividing its blocks.
fn root_claims(parts: &[(&Level, Vec<usize>)], columns: &[usize]) -> Claims {
    Claims::Root(
        parts
            .iter()
            .zip(columns)
            .map(|((g, _), &c)| {
                let vars = g.stride().trailing_zeros() as usize
                    + g.family.dim.trailing_zeros() as usize
                    + g.m.trailing_zeros() as usize
                    + log2_ceil(g.blocks / c);
                (vars, c)
            })
            .collect(),
    )
}

/// Every use's part at one draw of fold `parts`' public inputs, `claims` its
/// input's, over a random setup as long as it reads: each held to its own
/// terms at `ρ`, and together to `ω`'s extension, by `common::check_weight`.
/// The uses are every group's `A`, every outer slice's `B`, every opening
/// slice's `D` and, exactly with compression, every chain's `F₁` and `F₂`.
fn uses(parts: &[(&Level, Vec<usize>)], claims: &Claims, seed: u64) -> Vec<(Use, Fp2)> {
    let mut rng = Rng(seed);
    let need = parts.iter().map(|(l, _)| setup_len(l)).max();
    let setup: Vec<Fp> = (0..need.expect("a group")).map(|_| rng.fp()).collect();
    let got = check_fold_weights(parts, claims, &setup, seed).1;
    let lay = Layout::new(parts);
    let count = |kind: fn(&Use) -> bool| got.iter().filter(|(u, _)| kind(u)).count();
    let chains = if parts[0].0.compress { lay.chains() } else { 0 };
    assert_eq!(
        [
            count(|u| matches!(u, Use::A(_))),
            count(|u| matches!(u, Use::B(_))),
            count(|u| matches!(u, Use::D(_))),
            count(|u| matches!(u, Use::F1(_))),
            count(|u| matches!(u, Use::F2(_))),
        ],
        [
            lay.groups.len(),
            lay.slices.len(),
            lay.opens.len(),
            chains,
            chains
        ],
        "every use of every view"
    );
    got
}

/// Trace levels at every `b⋆` — `δ` 22 in 32 places, 16 in 16, 13 in 16 and
/// 11 in 16 — whose `B` and `D` rows start between two multiples of `δ̂` (a
/// view `W` wide puts row `i` at `i·W`, and `W` is `δ` times the slice's
/// pieces), with images of one to three rows, one to three outer and
/// opening rows, and one to 300 blocks — a slice or ten, the last short; one
/// opening slice or two, the last short — compressed or not.
#[test]
fn every_use_is_its_terms_at_every_carry() {
    // (log₂ b⋆, blocks, n_A, n_B, n_D, compression)
    let cases = [
        (3, 7, 3, 2, 2, true),
        (3, 300, 1, 3, 2, false),
        (3, 1, 1, 2, 3, true),
        (4, 7, 2, 2, 3, true),
        (4, 33, 3, 1, 1, false),
        (5, 37, 1, 2, 2, true),
        (5, 7, 3, 3, 1, false),
        (6, 37, 2, 2, 2, true),
        (6, 257, 1, 1, 3, true),
        (6, 5, 3, 2, 2, false),
    ];
    for (i, &(log_b, blocks, n_a, n_b, n_d, compress)) in cases.iter().enumerate() {
        let l = trace(blocks, n_a, n_b, n_d, log_b, compress);
        let parts = [(&l, vec![blocks])];
        let claims = Claims::After(log2_ceil(l.input_len));
        for d in 0..2 {
            uses(&parts, &claims, 100 * i as u64 + d);
        }
    }
}

/// A root of three groups whose `A` views differ (`m` 1 or 2, `n_A` 1 or 2)
/// and whose `B` views differ (`n_B` 1, 2 or 3; slices of 32 blocks or of
/// 20), its commitments' slices cut at their boundaries, its opening slices
/// across its groups, compressed or not; and packing levels after it, of
/// `n_A` and `n_B` up to 3.
#[test]
fn groups_of_other_views_each_weigh_their_own() {
    for (i, compress) in [true, false].into_iter().enumerate() {
        let open = (130 + 100 + 20).min(OPEN_SLICE);
        let groups = [
            (pack(true, 1, 1, 2, 7, 130, open, compress), vec![130]),
            (pack(true, 2, 2, 1, 8, 100, open, compress), vec![70, 30]),
            (pack(true, 1, 1, 3, 7, 20, open, compress), vec![13, 7]),
        ];
        let parts: Vec<(&Level, Vec<usize>)> = groups.iter().map(|(l, c)| (l, c.clone())).collect();
        let claims = root_claims(&parts, &[13, 10, 4]);
        for d in 0..2 {
            uses(&parts, &claims, 1000 + 10 * i as u64 + d);
        }
        for (j, (n_a, n_b, blocks)) in [(1, 3, 300), (2, 2, 33), (3, 3, 1)].into_iter().enumerate()
        {
            let l = pack(
                false,
                2,
                n_a,
                n_b,
                3,
                blocks,
                blocks.min(OPEN_SLICE),
                compress,
            );
            let parts = [(&l, vec![blocks])];
            let claims = Claims::After(log2_ceil(l.input_len));
            uses(&parts, &claims, 2000 + 10 * i as u64 + j as u64);
        }
    }
}

/// The evaluator's twins (the review packet's §3d, item 2), on a compressed
/// root of two groups — eleven outer slices and three, two opening slices,
/// sixteen chains: a weight that leaves out any one `A`, `B` slice, `D` slice,
/// first map or second map is another weight; so is one that reads a use's
/// window for another's of its kind, every two of a kind weighing apart.
#[test]
fn leaving_out_or_swapping_a_slice_or_a_map_moves_the_weight() {
    let groups = [
        (
            pack(true, 1, 1, 2, 7, 300, OPEN_SLICE, true),
            vec![200, 100],
        ),
        (pack(true, 2, 2, 1, 8, 70, OPEN_SLICE, true), vec![70]),
    ];
    let parts: Vec<(&Level, Vec<usize>)> = groups.iter().map(|(l, c)| (l, c.clone())).collect();
    let got = uses(&parts, &root_claims(&parts, &[10, 7]), 7);
    let total = got.iter().fold(Fp2::ZERO, |a, &(_, w)| a + w);
    let kind = |u: &Use| core::mem::discriminant(u);
    for (k, &(u, w)) in got.iter().enumerate() {
        assert_ne!(
            total - w,
            total,
            "a weight without {u:?} is the same weight"
        );
        for &(v, x) in &got[k + 1..] {
            if kind(&u) == kind(&v) {
                assert_ne!(
                    total - w + x,
                    total,
                    "reading {v:?}'s window for {u:?}'s leaves the weight as it is"
                );
            }
        }
    }
}
