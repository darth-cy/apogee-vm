//! The leaf's class set (`docs/spec/recursion.md` §6.4): the superset holds
//! every class the native planner gives a sampled batch, at every `K`.

use recursion::classes::{kind_of, sampled, standard_pairs, superset, Bounds};
use verifier_core::Kind;

fn kinds() -> Vec<Kind> {
    standard_pairs()
        .into_iter()
        .map(|(f, h)| kind_of(f, h).unwrap_or_else(|| panic!("({f}, {h}) has a circuit")))
        .collect()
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

/// A probe of what the class-dependent programs cost, from today's compiled
/// programs: each `μ`'s tail (every `FOLD`, the `TERMINAL`, the response's
/// walk) exactly, and a representative batch's compiled `ROOT` and
/// `ROOT_END` for each sampled class.
#[test]
#[ignore = "a probe: prints the tails' and roots' rows"]
fn probe_costs() {
    use pcs_verify::params::{Schedule, GROUPING};
    use recursion::class::{Class, Rows};
    use recursion::emit::{self, Spec};
    use recursion::node::batch;
    use recursion::node::specs;
    use recursion::programs::opening::Root;
    use recursion::programs::response::pieces;
    use recursion::programs::terminal::Term;

    let kinds = kinds();
    let class = Class::N22;
    let layout = class.layout();
    let ledger = layout.ledger;
    let spec = Spec {
        limits: class.limits(),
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
        let schedule = Schedule::plan(&shapes, GROUPING).expect("it plans");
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
    // A compiled root and root end of a class's representative, small ones
    // first.
    let mut shown = 0;
    for (c, batch) in &s.classes {
        if batch.len() > 24 || shown >= 12 {
            continue;
        }
        shown += 1;
        let ks: Vec<_> = batch.iter().map(|&i| kinds[i]).collect();
        let root = Root::new(&ks, GROUPING).expect("it plans");
        let r = rows("root", &|b| {
            batch::root(b, &ledger, &root, 4);
        });
        let e = rows("root_end", &|b| {
            batch::root_end(b, &ledger, &root);
        });
        println!(
            "class {c:?} ({} shards): ROOT {r:?} ROOT_END {e:?}",
            batch.len()
        );
    }
}
