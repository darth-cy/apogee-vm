//! The verifier's sink against the prover's (`docs/spec/pcs.md` §4): a fold's
//! relation, its terms expanded entry by entry into the fused sumcheck's dense
//! weights as `pcs::prove` expands them, has at a random `r₂` the value the
//! verifier's contraction gives, and the value of its local terms' contraction
//! plus the setup's part, `Σ_p S[p]·ω(p)` (§4.1) — on a batched root of three
//! groups under two root levels whose opening slices cross a group boundary,
//! on a packing level and on a trace level, each over more than `OPEN_SLICE`
//! blocks. And every row
//! reads exactly its own group's, slice's or opening slice's runs, and of them
//! only a value's `δ` digit places, never its `δ̂ − δ` padding (R10): the
//! groups' runs tile their regions, each response at a multiple of its plane,
//! and every partial digit is in one opening slice.
//!
//! The levels are synthetic: a root's at `d_A = 256`, not 2048, keeps the dense
//! table at a few million entries while every per-group field differs.

use std::collections::BTreeSet;
use std::ops::Range;

use field::{Fp, Fp2};
use pcs_verify::params::{Level, Method, D_C, D_F2, FAMILY_128, FAMILY_64, OPEN_SLICE};
use pcs_verify::relation::{
    norm_binding, relation, setup_len, terms, Kind, Layout, Opening, Pat, Patterns, Public, Seg,
    CHUNK,
};
use pcs_verify::sample::fold_challenges;
use pcs_verify::setup::weight_dense;
use pcs_verify::verify::{log2_ceil, pack_claims, Contraction};
use poly::eq_table;

/// SplitMix64, for test randomness without a dependency.
struct Rng(u64);

impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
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

/// The multilinear extension of `v` at `r`, variable `j` bit `j`: folded one
/// variable at a time, lowest first, with no `eq` table.
fn mle(mut v: Vec<Fp2>, r: &[Fp2]) -> Fp2 {
    v.resize(1 << r.len(), Fp2::ZERO);
    for &rj in r {
        let half = v.len() / 2;
        for i in 0..half {
            v[i] = v[2 * i] + rj * (v[2 * i + 1] - v[2 * i]);
        }
        v.truncate(half);
    }
    v[0]
}

/// A packing level over `blocks` blocks of the batch's `OPEN_SLICE`-block
/// opening slices, compressed: root-like (`2^16` sources, four digits, `b⋆ =
/// 2^3`) for `src_digits` 4, else level-1-like (identity sources, `b⋆ = 2^4`).
fn pack(
    d_a: usize,
    src_digits: usize,
    m: usize,
    n_a: usize,
    n_b: usize,
    fold_digits: usize,
    blocks: usize,
) -> Level {
    let (src_log, log_b, open_digits) = match src_digits {
        4 => (16, 3, 22),
        _ => (0, 4, 16),
    };
    Level {
        method: Method::Pack,
        d_a,
        family: FAMILY_128,
        m,
        input_len: blocks * m * d_a,
        blocks,
        src_log,
        src_digits,
        n_a,
        n_b,
        n_d: 2,
        log_b,
        open_digits,
        fold_digits,
        slice_blocks: 32,
        open_blocks: OPEN_SLICE,
        compress: true,
        s_max: None,
    }
}

/// An evaluation-trace level of `blocks` blocks on the Euclidean route,
/// uncompressed, its outer and opening ranks differing.
fn trace(blocks: usize) -> Level {
    Level {
        method: Method::Trace,
        d_a: 64,
        family: FAMILY_64,
        m: 4,
        input_len: blocks * 4 * 64,
        blocks,
        src_log: 0,
        src_digits: 1,
        n_a: 2,
        n_b: 1,
        n_d: 2,
        log_b: 5,
        open_digits: 13,
        fold_digits: 4,
        slice_blocks: 32,
        open_blocks: OPEN_SLICE,
        compress: false,
        s_max: Some(1 << 40),
    }
}

/// Check one fold over `groups`, each its level and its commitments' blocks,
/// the `g`th a packing group of `columns[g]` claims, each on as many blocks.
fn check(groups: &[(Level, Vec<usize>)], columns: &[usize], seed: u64) {
    let mut rng = Rng(seed);
    let parts: Vec<(&Level, Vec<usize>)> = groups.iter().map(|(l, c)| (l, c.clone())).collect();
    let lay = Layout::new(&parts);
    let l = parts[0].0;
    let need = groups.iter().map(|(l, _)| setup_len(l)).max().unwrap();
    let setup: Vec<Fp> = (0..need).map(|_| rng.fp()).collect();
    let challenges = fold_challenges(transcript::Suite::A64, rng.fp2(), 0, l.family, lay.blocks)
        .expect("a coordinate refuses below 2^-62");
    let opening = match l.method {
        Method::Pack => {
            let weights = rng.fp2s(columns.iter().sum());
            let mut claims = 0;
            let groups = parts.iter().zip(&lay.groups).zip(columns);
            let groups = groups.map(|(((g, _), at), &n)| {
                let per_column = g.blocks / n;
                assert_eq!(per_column * n, g.blocks, "claims cover every block");
                let vars = g.stride().trailing_zeros() as usize
                    + g.family.dim.trailing_zeros() as usize
                    + g.m.trailing_zeros() as usize
                    + log2_ceil(per_column);
                let (point, values) = (rng.fp2s(vars), rng.fp2s(n));
                claims += n;
                pack_claims(g, at.first, &point, &values, &weights[claims - n..claims])
            });
            Opening::Pack(groups.collect())
        }
        Method::Trace => Opening::Trace {
            rho_pack: rng.fp2s((l.d_a / 2).trailing_zeros() as usize),
            rho_pos: rng.fp2s(l.m.trailing_zeros() as usize),
            rho_blk: rng.fp2s(log2_ceil(lay.blocks)),
            theta: rng.fp2(),
            value: rng.fp2(),
        },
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
        parts: &parts,
        layout: &lay,
        setup: &setup,
        challenges: &challenges,
        alpha: rng.fp2(),
        opening: &opening,
        payloads: &payloads,
    };
    let mu = log2_ceil(lay.len);
    let eq_rows = eq_table(&rng.fp2s(log2_ceil(lay.rows())));
    let (r2, r_virt, eta) = (rng.fp2s(mu), rng.fp2s(mu), rng.fp2());
    let r_virt = l.s_max.map(|_| r_virt.as_slice());

    // The prover's sink: every term into the dense weights, entry by entry.
    let pats = Patterns::new(&public, r_virt);
    // Each group's patterns are at its own point: both sinks read them from
    // one table, so only this holds a group to its own.
    if let Opening::Pack(groups) = &opening {
        let stride = l.stride();
        for (g, pg) in groups.iter().enumerate() {
            let (pack, tail) = (eq_table(&pg.r_pack), eq_table(&pg.r_tail[..6]));
            let mut alpha = Fp2::ONE;
            for k in 0..CHUNK {
                assert_eq!(pats.get(Pat::Pack(g), k), pack[k % stride] * alpha);
                assert_eq!(pats.get(Pat::Tail(g), k), tail[k]);
                if k % stride == stride - 1 {
                    alpha *= public.alpha;
                }
            }
        }
    }
    let mut m = vec![Fp2::ZERO; lay.len];
    let mut add = |c: usize, p, w: Fp2| {
        for (k, slot) in m[c * CHUNK..(c + 1) * CHUNK].iter_mut().enumerate() {
            *slot += w * pats.get(p, k);
        }
    };
    let expanded = relation(&public, &mut |row, c, p, w| add(c, p, eq_rows[row] * w));
    if let Some(r) = r_virt {
        norm_binding(l, &lay, eta, r, &mut |c, p, w| add(c, p, w));
    }
    // The verifier's.
    let mut sink = Contraction::new(&public, r_virt, &r2);
    let targets = relation(&public, &mut |row, c, p, w| {
        sink.add(eq_rows[row] * w, c, p)
    });
    if let Some(r) = r_virt {
        norm_binding(l, &lay, eta, r, &mut |c, p, w| sink.add(w, c, p));
    }
    assert_eq!(targets, expanded, "one relation, one set of targets");
    let dense = mle(m, &r2);
    assert_eq!(
        dense,
        sink.value(),
        "the contraction is the dense weights at r₂"
    );
    // The weight as the verifier splits it: the local terms, contracted, and
    // the setup's part, `σ_S = Σ_p S[p]·ω(p)` over the setup's weight.
    let mut local = Contraction::new(&public, r_virt, &r2);
    terms(&public, &mut |row, c, p, w, kind| {
        if kind == Kind::Local {
            local.add(eq_rows[row] * w, c, p)
        }
    });
    if let Some(r) = r_virt {
        norm_binding(l, &lay, eta, r, &mut |c, p, w| local.add(w, c, p));
    }
    let omega = weight_dense(&public, &eq_rows, &r2);
    assert!(omega.len() <= setup.len(), "ω lies in the setup");
    let sigma = omega
        .iter()
        .zip(&setup)
        .fold(Fp2::ZERO, |a, (&w, &s)| a + w * s);
    assert_eq!(
        local.value() + sigma,
        dense,
        "m_local + σ_S is the dense weights at r₂"
    );
    reads_own_runs(&public);
}

fn chunks(s: Seg) -> Range<usize> {
    s.start / CHUNK..(s.start + s.len) / CHUNK
}

/// The digit chunks of `pieces` values' digits from chunk `from`, each
/// value's `δ` digits in its `δ̂` places: `from + p·δ̂ + u`, `u < δ`.
fn placed(from: usize, pieces: usize, delta: usize, places: usize) -> Vec<usize> {
    (0..pieces)
        .flat_map(|p| (0..delta).map(move |u| from + p * places + u))
        .collect()
}

/// Every row reads its own group's runs, its own slice's inner images or its
/// own opening slice's partials, at their digit places only, and the groups'
/// runs tile their regions.
fn reads_own_runs(p: &Public) {
    let lay = p.layout;
    let l = p.parts[0].0;
    let (s_op, s_a) = (l.d_op() / CHUNK, l.d_a / CHUNK);
    let (delta, places) = (l.open_digits, l.places());
    // The groups tile the blocks, the slices and every per-group region but
    // the responses, each of which starts at the first multiple of its plane.
    let mut next = (0, 0, [lay.t, lay.q_fold, lay.q_inner].map(|s| s.start));
    let mut z_end = lay.z.start;
    for ((g, commitments), at) in p.parts.iter().zip(&lay.groups) {
        assert_eq!((at.first, at.blocks), (next.0, g.blocks));
        assert_eq!(at.slices.start, next.1);
        let runs = [at.t, at.q_fold, at.q_inner];
        assert_eq!(runs.map(|s| s.start), next.2);
        let plane = g.m * g.src_digits * g.d_a;
        assert_eq!(at.z.start, z_end.next_multiple_of(plane));
        assert_eq!(at.z.len, g.fold_digits * plane);
        z_end = at.z.start + at.z.len;
        // Its commitments' slices, in order, none across a commitment.
        let (mut block, mut sl) = (at.first, at.slices.start);
        for &c in commitments {
            let end = block + c;
            while block < end {
                let (first, blocks) = lay.slices[sl];
                assert!(first == block && blocks <= g.slice_blocks && first + blocks <= end);
                (block, sl) = (block + blocks, sl + 1);
            }
        }
        assert_eq!((block, sl), (at.first + at.blocks, at.slices.end));
        next = (block, sl, runs.map(|s| s.start + s.len));
    }
    assert_eq!((next.0, next.1), (lay.blocks, lay.slices.len()));
    assert_eq!(z_end, lay.z.start + lay.z.len);
    for (end, region) in next.2.iter().zip([lay.t, lay.q_fold, lay.q_inner]) {
        assert_eq!(*end, region.start + region.len);
    }

    let mut reads: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); lay.rows()];
    relation(p, &mut |row, c, _, _| {
        assert!(c < lay.len / CHUNK, "a term past the layout");
        reads[row].insert(c);
    });
    let read =
        |row: usize, s: Seg| -> Vec<usize> { reads[row].range(chunks(s)).copied().collect() };
    let partials = |first: usize, blocks: usize| -> Vec<usize> {
        let e = lay.e.start / CHUNK;
        placed(e + first * s_op * places, blocks * s_op, delta, places)
    };
    let (mut row, mut image_rows) = (0, Vec::new());
    for ((g, _), at) in p.parts.iter().zip(&lay.groups) {
        // Its fold row: its blocks' partials, its response, every plane, and
        // its quotient's digits.
        let z: Vec<usize> = chunks(at.z).collect();
        let q = placed(chunks(at.q_fold).start, s_op, delta, places);
        assert_eq!(read(row, lay.e), partials(at.first, at.blocks));
        assert_eq!(
            (read(row, lay.z), read(row, lay.q_fold)),
            (z.clone(), q.clone())
        );
        assert_eq!(
            reads[row].len(),
            at.blocks * s_op * delta + z.len() + q.len()
        );
        row += 1;
        // Its inner rows: its inner images, its response, its quotients.
        let mut t = BTreeSet::new();
        for a in 0..g.n_a {
            let own = read(row, lay.t);
            assert!(own.iter().all(|c| chunks(at.t).contains(c)));
            let q = chunks(at.q_inner).start + a * s_a * places;
            assert_eq!(read(row, lay.z), z);
            assert_eq!(read(row, lay.q_inner), placed(q, s_a, delta, places));
            assert_eq!(reads[row].len(), own.len() + z.len() + s_a * delta);
            t.extend(own);
            row += 1;
        }
        let images = placed(chunks(at.t).start, at.blocks * g.n_a * s_a, delta, places);
        assert_eq!(
            t,
            images.into_iter().collect(),
            "its inner rows read its blocks' images, at their digit places"
        );
    }
    for ((g, _), at) in p.parts.iter().zip(&lay.groups) {
        // Every outer row: its slice's blocks' images, under its group's level.
        let pieces = g.n_a * s_a;
        for sl in at.slices.clone() {
            let (first, blocks) = lay.slices[sl];
            let from = chunks(at.t).start + (first - at.first) * pieces * places;
            for _ in 0..g.n_b {
                let own = placed(from, blocks * pieces, delta, places);
                assert_eq!(read(row, lay.t), own);
                assert!(read(row, lay.e).is_empty() && read(row, lay.z).is_empty());
                image_rows.push(row);
                row += 1;
            }
        }
    }
    // Every opening row: its slice's partials only, and each partial digit in
    // exactly one slice, so in `n_D` rows; a padding place in none.
    let mut times = vec![0; lay.e.len / CHUNK];
    for &(first, blocks) in &lay.opens {
        for _ in 0..l.n_d {
            let own = read(row, lay.e);
            assert_eq!(own, partials(first, blocks));
            assert!(read(row, lay.t).is_empty() && read(row, lay.z).is_empty());
            for c in own {
                times[c - lay.e.start / CHUNK] += 1;
            }
            image_rows.push(row);
            row += 1;
        }
    }
    for (c, &n) in times.iter().enumerate() {
        let want = if c % places < delta { l.n_d } else { 0 };
        assert_eq!(n, want, "the opening slices partition ê's digits");
    }
    // Every image row's quotients next after the last's, outer rows' in
    // `q_outer` and opening rows' in `q_open`, ranks mixed; and with
    // compression its image's binary digits, every one in exactly one row.
    let (outer, open) = image_rows.split_at(image_rows.len() - lay.opens.len() * l.n_d);
    for (rows, region) in [(outer, lay.q_outer), (open, lay.q_open)] {
        let mut next = chunks(region).start;
        for &r in rows {
            assert_eq!(read(r, region), (next..next + delta).collect::<Vec<_>>());
            next += places;
        }
        assert_eq!(next, chunks(region).end);
    }
    let c1 = chunks(lay.c1);
    let mut bits = vec![0; c1.len()];
    for &r in &image_rows {
        for c in read(r, lay.c1) {
            bits[c - c1.start] += 1;
        }
    }
    assert!(bits.iter().all(|&n| n == 1), "every image digit in one row");
    // With compression, each chain's first-map row reads its own image's
    // digits, at the prefix sum of the ranks before it.
    if l.compress {
        for ch in 0..lay.chains() {
            let (first, rank) = lay.chain(ch);
            let from = c1.start + first / CHUNK;
            let own: Vec<usize> = (from..from + rank * D_C).collect();
            assert_eq!(read(row, lay.c1), own, "chain {ch}");
            row += 1;
        }
    }
    // The scalar row: every block's partials.
    assert_eq!(read(lay.rows() - 1, lay.e), partials(0, lay.blocks));
}

/// Three groups, two root levels of different `m` (and `n_A`, `n_B`, response
/// digits), 300 blocks: the second opening slice starts inside the third
/// group, and the second group's two commitments are sliced apart.
#[test]
fn a_batched_root_contracts_as_it_expands() {
    let (one, two) = (
        |b| pack(256, 4, 1, 1, 2, 7, b),
        |b| pack(256, 4, 2, 2, 1, 8, b),
    );
    let groups = [
        (one(130), vec![130]),
        (two(100), vec![70, 30]),
        (one(70), vec![50, 20]),
    ];
    let parts: Vec<(&Level, Vec<usize>)> = groups.iter().map(|(l, c)| (l, c.clone())).collect();
    let lay = Layout::new(&parts);
    assert_eq!(lay.opens, [(0, 256), (256, 44)]);
    let third = &lay.groups[2];
    assert!(
        third.first < 256 && third.first + third.blocks > 256,
        "a run crosses a group"
    );
    assert_eq!(lay.slices.len(), 5 + 4 + 3);
    check(&groups, &[13, 10, 7], 1);
}

/// A packing level after the root: one group, 300 blocks, two opening slices.
#[test]
fn a_packing_level_contracts_as_it_expands() {
    check(&[(pack(256, 1, 2, 1, 2, 3, 300), vec![300])], &[1], 2);
}

/// An evaluation-trace level on the Euclidean route, uncompressed: 300
/// blocks, two opening slices, the norm binding included.
#[test]
fn a_trace_level_contracts_as_it_expands() {
    check(&[(trace(300), vec![300])], &[1], 3);
}
