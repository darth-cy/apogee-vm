//! The leaf's class set (`docs/spec/recursion.md` §6.4): the superset holds
//! every class the native planner gives a sampled batch, at every `K`.

use std::collections::{BTreeMap, BTreeSet};

use pcs_verify::params::Schedule;
use pcs_verify::relation::Layout;
use recursion::classes::{class_of, kind_of, standard_pairs, Bounds, Parts};
use recursion::table::Leaf;
use verifier_core::Kind;

/// The class set's superset: for every `μ` of the bounds, every `ρ` of its
/// band.
fn superset(bounds: &Bounds) -> BTreeSet<(u32, u32)> {
    let mut out = BTreeSet::new();
    for mu in bounds.mu.0..=bounds.mu.1 {
        let (lo, hi) = bounds.band(mu);
        for rho in lo..=hi {
            out.insert((mu, rho));
        }
    }
    out
}

/// What [`sampled`] found: the classes, each with a batch that reaches it,
/// and the batches the planner refused.
#[derive(Clone, Debug, Default)]
struct Sampled {
    classes: BTreeMap<(u32, u32), Vec<usize>>,
    refused: Vec<(Vec<usize>, String)>,
    planned: usize,
}

/// Classes batches of at most `k` shards of `kinds` reach: every
/// single-family batch of each length from 1 to `k` (the probe of
/// `docs/spec/recursion.md` §6.4), and `random` mixes of random lengths in
/// random orders from `seed`. A lower bound on the class set.
fn sampled(kinds: &[Kind], k: usize, random: usize, seed: u64) -> Sampled {
    let mut out = Sampled::default();
    let try_batch = |batch: Vec<usize>, out: &mut Sampled| {
        let ks: Vec<Kind> = batch.iter().map(|&i| kinds[i]).collect();
        match class_of(&ks) {
            Ok(c) => {
                out.planned += 1;
                // The shortest batch found for each class.
                let e = out.classes.entry(c).or_insert_with(|| batch.clone());
                if batch.len() < e.len() {
                    *e = batch;
                }
            }
            Err(e) => out.refused.push((batch, e.to_string())),
        }
    };
    for i in 0..kinds.len() {
        for n in 1..=k {
            try_batch(vec![i; n], &mut out);
        }
    }
    let mut state = seed | 1;
    let mut next = || {
        // xorshift64*
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    for _ in 0..random {
        let n = 1 + (next() as usize) % k;
        let batch: Vec<usize> = (0..n).map(|_| (next() as usize) % kinds.len()).collect();
        try_batch(batch, &mut out);
    }
    out
}

fn kinds() -> Vec<Kind> {
    standard_pairs()
        .into_iter()
        .map(|(f, h)| kind_of(f, h).unwrap_or_else(|| panic!("({f}, {h}) has a circuit")))
        .collect()
}

/// A legal batch's root layout, as the native planner gives it: its length,
/// its rows and its class.
fn layout_of(batch: &[Kind]) -> (usize, usize, (u32, u32)) {
    let shapes: Vec<_> = batch.iter().map(Kind::shape).collect();
    let s = Schedule::plan(&shapes).unwrap_or_else(|e| panic!("a legal batch plans: {e}"));
    let l = Layout::new(&s.parts(0));
    let class = class_of(batch).expect("it plans");
    (l.len, l.rows(), class)
}

/// **Every legal batch finds its programs in the leaf.** At `K` = 8 and 32
/// over the standard pairs, the leaf's successor sizes come from templates,
/// never a sample; and every batch tried — each kind alone and `K` of it,
/// adversarial orders of the kinds by their response plane and their parts,
/// and random mixes of random lengths in random orders — plans within the
/// layout bound, its `μ` among the leaf's and its `ρ` in that `μ`'s band.
#[test]
fn every_legal_batch_finds_its_class_in_the_leaf() {
    let kinds = kinds();
    let parts: Vec<Parts> = kinds
        .iter()
        .map(|kd| Parts::of(kd).expect("a root"))
        .collect();
    for (k, random) in [(8usize, 1500usize), (32, 300)] {
        let leaf =
            Leaf::new(&standard_pairs(), k).unwrap_or_else(|e| panic!("K {k}: the leaf: {e}"));
        let bounds = Bounds::new(&kinds, k);
        let check = |batch: &[Kind], what: &str| {
            assert!(
                !batch.is_empty() && batch.len() <= k,
                "{what}: a legal batch"
            );
            let (len, rows, (mu, rho)) = layout_of(batch);
            assert!(
                len <= bounds.len,
                "K {k}, {what}: length {len} past the bound {}",
                bounds.len
            );
            assert!(
                rows <= bounds.rows,
                "K {k}, {what}: rows {rows} past the bound {}",
                bounds.rows
            );
            let (_, band) = leaf
                .roots
                .get(&(mu as usize))
                .unwrap_or_else(|| panic!("K {k}, {what}: μ {mu} has no programs"));
            assert!(
                band.0 <= rho as usize && rho as usize <= band.1,
                "K {k}, {what}: ρ {rho} outside μ {mu}'s band {band:?}"
            );
        };

        // The extremes: each kind alone, and `K` of it.
        for (i, kd) in kinds.iter().enumerate() {
            check(&[*kd], &format!("kind {i} alone"));
            check(&vec![*kd; k], &format!("{k} of kind {i}"));
        }

        // Adversarial orders: by response plane and by blocks, each way,
        // cycled to `K`; the widest and narrowest alternated; and `K − 1` of
        // the widest beside one narrowest, at either end.
        let mut idx: Vec<usize> = (0..kinds.len()).collect();
        let cycle = |order: &[usize]| -> Vec<Kind> {
            (0..k).map(|j| kinds[order[j % order.len()]]).collect()
        };
        idx.sort_by_key(|&i| (parts[i].plane, parts[i].blocks));
        check(&cycle(&idx), "planes ascending");
        idx.reverse();
        check(&cycle(&idx), "planes descending");
        idx.sort_by_key(|&i| parts[i].blocks);
        check(&cycle(&idx), "blocks ascending");
        idx.reverse();
        check(&cycle(&idx), "blocks descending");
        let (wide, narrow) = (idx[0], idx[idx.len() - 1]);
        let alternate: Vec<Kind> = (0..k)
            .map(|j| kinds[if j % 2 == 0 { wide } else { narrow }])
            .collect();
        check(&alternate, "widest and narrowest alternated");
        let mut tail = vec![kinds[wide]; k - 1];
        tail.push(kinds[narrow]);
        check(&tail, "the narrowest last");
        tail.rotate_right(1);
        check(&tail, "the narrowest first");

        // Random mixes of random lengths, in random orders.
        let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ k as u64;
        let mut next = || {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            state.wrapping_mul(0x2545_f491_4f6c_dd1d)
        };
        for t in 0..random {
            let n = 1 + (next() as usize) % k;
            let batch: Vec<Kind> = (0..n)
                .map(|_| kinds[(next() as usize) % kinds.len()])
                .collect();
            check(&batch, &format!("random mix {t}"));
        }
    }
}

/// At small `K` the superset holds every class the planner gives a
/// single-family batch of each length and a hundred random mixes; and every
/// supported kind's root has more than one claim, so `ROOT` draws `ζ`
/// whatever the batch.
#[test]
fn the_superset_holds_what_the_planner_gives() {
    let kinds = kinds();
    for k in [1usize, 2, 4, 8] {
        let set = superset(&Bounds::new(&kinds, k));
        let s = sampled(&kinds, k, 100, 99 + k as u64);
        assert!(s.refused.is_empty(), "K {k}: {:?}", s.refused.first());
        for c in s.classes.keys() {
            assert!(set.contains(c), "K {k}: {c:?} outside the superset");
        }
    }
    for kind in &kinds {
        let columns: usize = kind.columns.iter().sum();
        assert!(columns > 1, "{kind:?}: a claim a column, more than one");
    }
}

#[test]
#[ignore = "a probe: prints the classes"]
fn probe() {
    let kinds = kinds();
    for k in [1usize, 2, 4, 8, 16, 32, 64, 128, 231] {
        let b = Bounds::new(&kinds, k);
        let set = superset(&b);
        let s = sampled(&kinds, k, 200, k as u64);
        let mus: std::collections::BTreeSet<u32> = s.classes.keys().map(|c| c.0).collect();
        println!(
            "K {k:>3}: superset {} classes, μ {:?} ρ {:?}; sampled {} classes over {} μ, {} planned, {} refused",
            set.len(),
            b.mu,
            b.rho,
            s.classes.len(),
            mus.len(),
            s.planned,
            s.refused.len()
        );
        for c in s.classes.keys() {
            assert!(
                set.contains(c),
                "K {k}: sampled class {c:?} outside the superset"
            );
        }
    }
}

/// A probe of what the class-dependent programs cost: each `μ`'s tail (every
/// `FOLD`, the `TERMINAL`, the response's walk) exactly.
#[test]
#[ignore = "a probe: prints the tails' rows"]
fn probe_costs() {
    use pcs_verify::params::Schedule;
    use recursion::class::{self, Rows};
    use recursion::emit::{self, Spec};
    use recursion::node::batch;
    use recursion::node::specs;
    use recursion::programs::response::pieces;
    use recursion::programs::terminal::Term;

    let kinds = kinds();
    let layout = recursion::image::layout();
    let ledger = layout.ledger;
    let spec = Spec {
        limits: class::LIMITS,
        ..specs::phase(&ledger)
    };
    let rows = |name: &str, body: &dyn Fn(&mut recursion::Emit)| -> Rows {
        let p = emit::program(name, &spec, |b| body(b)).unwrap_or_else(|e| panic!("{name}: {e}"));
        Rows::of(&p.counts)
    };
    let s = sampled(&kinds, 231, 400, 7);
    let mut by_mu: std::collections::BTreeMap<u32, Vec<usize>> = Default::default();
    for (c, batch) in &s.classes {
        by_mu.entry(c.0).or_insert_with(|| batch.clone());
    }
    let mut total = Rows::default();
    let mut walks: std::collections::BTreeMap<(u32, usize, bool), Rows> = Default::default();
    for (mu, batch) in &by_mu {
        let shapes: Vec<_> = batch.iter().map(|&i| kinds[i].shape()).collect();
        let schedule = Schedule::plan(&shapes).expect("it plans");
        let mut t = Rows::default();
        for h in 1..schedule.folds() {
            t = t.plus(&rows("fold", &|b| {
                batch::fold(b, &ledger, &schedule, h, 4);
            }));
        }
        t = t.plus(&rows("terminal", &|b| {
            batch::terminal(b, &ledger, &schedule, 4);
        }));
        let term = Term::new(&schedule);
        let (bits, k, _) = term.lanes();
        let (bulk, r) = pieces(term.tm.m, k);
        for n in bulk {
            walks.entry((bits, n, false)).or_insert_with(|| {
                rows("response", &|b| {
                    batch::response(b, &ledger, bits, n);
                })
            });
        }
        walks.entry((bits, r, true)).or_insert_with(|| {
            rows("response_end", &|b| {
                batch::response_end(b, &ledger, bits, r);
            })
        });
        println!(
            "tail μ {mu}: {} folds, w {bits}, m {}: folds and terminal {t:?}",
            schedule.folds() - 1,
            term.tm.m
        );
        total = total.plus(&t);
    }
    println!(
        "tails over {} μ, folds and terminals: {total:?}",
        by_mu.len()
    );
    let mut w = Rows::default();
    for (key, r) in &walks {
        println!("  walk {key:?}: {r:?}");
        w = w.plus(r);
    }
    println!("walks, each once: {w:?}");
}
