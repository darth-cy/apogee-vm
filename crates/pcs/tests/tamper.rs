//! What an opening batch's verifier refuses (`docs/spec/pcs.md` §7), under
//! either grouping: every message of a batch's proof altered — each opening
//! payload, the nonce, a field of every fold kind and of the terminal, each
//! scan's `σ`, rounds and `s` and the merge's rounds and `s*` among them, each
//! refused by its own check; every input of every shard — a coordinate of its
//! point, a value, a lane of each commitment's payloads and of each outer
//! slice of a commitment of several, the family's `S` in one shard's entry
//! only; another batch — two shards swapped, a column count off by one, a
//! shard dropped, the other grouping; claims that cancel unless every claim of
//! the batch has its own weight; and a malformed proof, a scan or a merge of
//! the wrong rounds among them. Each is refused, and never by a panic.

mod common;

use std::collections::BTreeSet;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::OnceLock;

use common::{batch, check, columns, open, shards, Batch, BOTH, FIVE};
use field::{Fp, Fp2};
use pcs::params::{Method, D_C};
use pcs::proof::{Fold, Merge, Profile, Response, Scan, Stage, Tensor, Terminal};
use pcs::verify::recode;
use pcs::{commit, Commitment, Grouping, Proof, Schedule, Shape, Shard, Source};
use poly::MultilinearPoly;
use rayon::prelude::*;

/// Three shards: two column groups of 150 and 100 columns, then a family's
/// `M`, `W` and `S` twice, the third shard holding the second's `S` opener at
/// its own point. Its root has 262 blocks, so two opening slices, and after
/// the root come packing, then evaluation trace, each with compression.
const THREE: [(u32, &[usize]); 3] = [(12, &[150, 100]), (13, &[3, 1, 2]), (13, &[3, 1, 2])];

/// Two shards, of two column groups and of one, whose root successor's class
/// is `2^20` under either grouping, the one class whose tail stops
/// compressing (`docs/spec/pcs.md` §5): level 1 compresses, and its one
/// evaluation-trace level, the final fold, does not.
const TWO: [(u32, &[usize]); 2] = [(12, &[2, 1]), (12, &[1])];

/// A batch and its opening under each grouping of [`BOTH`], made once for
/// every test of the file.
struct Opened {
    batch: Batch,
    proofs: [Proof; 2],
}

impl Opened {
    fn new(seed: u64, shapes: &[(u32, &[usize])], keys: &[(usize, usize)]) -> Opened {
        let batch = batch(seed, shapes, keys);
        let proofs = BOTH.map(|g| open(&batch, g));
        Opened { batch, proofs }
    }

    fn schedule(&self, grouping: Grouping) -> Schedule {
        let shapes: Vec<Shape> = self.batch.shards.iter().map(|s| s.shape.clone()).collect();
        Schedule::new(&shapes, grouping).expect("a table plans the batch")
    }
}

/// The terminal's Rice code: the native profile, which the prover sends.
fn rice(t: &mut Terminal) -> &mut Vec<u8> {
    match &mut t.response {
        Response::Rice(code) => code,
        Response::Lanes(_) => panic!("the prover sends the native profile"),
    }
}

/// The terminal's response recoded to the node profile under `s`'s terminal
/// (R7): the same proof, its lanes on the wire.
fn node(s: &Schedule, t: &mut Terminal) {
    t.response = recode(&s.terminal, &t.response, Profile::Node).expect("an honest response");
}

/// The terminal's lanes, once [`node`] has recoded it.
fn lanes(t: &mut Terminal) -> &mut Vec<Fp> {
    match &mut t.response {
        Response::Lanes(lanes) => lanes,
        Response::Rice(_) => panic!("recoded to the node profile"),
    }
}

fn three() -> &'static Opened {
    static OPENED: OnceLock<Opened> = OnceLock::new();
    OPENED.get_or_init(|| Opened::new(41, &THREE, &[(1, 2)]))
}

fn five() -> &'static Opened {
    static OPENED: OnceLock<Opened> = OnceLock::new();
    OPENED.get_or_init(|| Opened::new(13, &FIVE, &[(0, 3)]))
}

fn two() -> &'static Opened {
    static OPENED: OnceLock<Opened> = OnceLock::new();
    OPENED.get_or_init(|| Opened::new(17, &TWO, &[]))
}

/// A shard as the verifier is given it, owned so that it can be altered: its
/// commitments with their column counts, its point and its values.
#[derive(Clone)]
struct Owned {
    commitments: Vec<(Commitment, usize)>,
    point: Vec<Fp2>,
    values: Vec<Fp2>,
}

/// The batch's shards, owned.
fn owned(b: &Batch) -> Vec<Owned> {
    shards(b)
        .into_iter()
        .map(|sh| Owned {
            commitments: sh
                .commitments
                .iter()
                .map(|&(c, n)| (c.clone(), n))
                .collect(),
            point: sh.point.to_vec(),
            values: sh.values.to_vec(),
        })
        .collect()
}

/// Owned shards as the verifier is given them.
fn view(shards: &[Owned]) -> Vec<Shard<'_>> {
    shards
        .iter()
        .map(|sh| Shard {
            commitments: sh.commitments.iter().map(|(c, n)| (c, *n)).collect(),
            point: &sh.point,
            values: &sh.values,
        })
        .collect()
}

/// One alteration: its name, what it makes, and the refusal it must meet,
/// `None` for any.
type Variant<T> = (String, T, Option<pcs::Error>);

/// Check every variant, side by side: the ones that are not refused as they
/// must be — admitted, refused for another reason than the one named, or
/// refused by a panic.
fn not_refused<T: Sync>(
    variants: &[Variant<T>],
    check: impl Fn(&T) -> Result<(), pcs::Error> + Sync,
) -> Vec<String> {
    variants
        .par_iter()
        .filter_map(
            |(name, v, want)| match catch_unwind(AssertUnwindSafe(|| check(v))) {
                Err(_) => Some(format!("{name}: a panic")),
                Ok(got) if want.map_or(got.is_err(), |w| got == Err(w)) => None,
                Ok(got) => Some(format!("{name}: {got:?}")),
            },
        )
        .collect()
}

/// Every message of a batch's proof is bound, under either grouping: at the
/// root each of its two opening payloads, the two swapped, one dropped, added
/// or a lane short, the nonce, a successor payload, the range and fused
/// rounds and claims; at level 1, at an evaluation-trace level with
/// compression and at one without, and at the final fold, their own; and
/// every field of the terminal. A payload count or length off the schedule's
/// is refused as such, before it is read.
///
/// And stage B's messages, each by the check that holds it
/// (`docs/spec/pcs.md` §4.1, §7.2, §7.3): at each of those fold kinds its
/// `σ_S` by the fused check, `v·(m_local + σ_S) + κ·v·(v + 1)`, which reads
/// it before the scan; its scan's first round at 0 and at 2, its last round
/// and its `s` by the scan's close; the terminal scan's last round by its
/// close; and the merge's first round at 0 and at 2, its last round and `s*`
/// by the merge's close.
///
/// No one batch has a trace level with compression and one without: over
/// every root class the format admits, the planner (`docs/spec/pcs.md` §5)
/// stops compressing only at class `2^20`, after level 1, and that tail has
/// one trace level. So [`THREE`] holds the root's two opening slices, level
/// 1, its compressed trace level and its final fold, and [`TWO`] the trace
/// level without compression: its input commitment's payloads and its
/// opening payload, uncompressed, and its scan.
#[test]
fn every_message_of_a_batch_proof_is_bound() {
    let o = three();
    let honest = shards(&o.batch);
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        assert_eq!(check(&o.batch, &honest, g, proof), Ok(()), "{g:?}");
        let s = o.schedule(g);
        // The node profile is the same proof (R7): its lanes verify too.
        let mut lanes_proof = proof.clone();
        node(&s, &mut lanes_proof.terminal);
        assert_eq!(check(&o.batch, &honest, g, &lanes_proof), Ok(()), "{g:?}");
        assert_eq!(proof.folds[0].opening.len(), 2, "two opening slices");
        // Every fold kind after the root but one: level 1 packs, and the
        // first trace level compresses. `TWO`'s, below, does not.
        let trace = 1 + s
            .levels
            .iter()
            .position(|l| l.method == Method::Trace)
            .expect("a trace level");
        assert_eq!(s.levels[0].method, Method::Pack);
        assert!(s.levels[trace - 1].compress && s.levels[trace - 1].s_max.is_some());
        let last = s.folds() - 1;
        let mut variants: Vec<Variant<Proof>> = Vec::new();
        let mut alter = |name: &str, want: Option<pcs::Error>, edit: &dyn Fn(&mut Proof)| {
            let mut p = proof.clone();
            edit(&mut p);
            variants.push((format!("{g:?}: {name}"), p, want));
        };
        let wrong_slices = Some("the opening has the wrong slices");
        alter("the first opening payload", None, &|p| {
            p.folds[0].opening[0][0] += Fp::ONE
        });
        alter("the last opening payload's last lane", None, &|p| {
            *p.folds[0].opening[1].last_mut().unwrap() += Fp::ONE
        });
        alter("the opening payloads swapped", None, &|p| {
            p.folds[0].opening.swap(0, 1)
        });
        alter("an opening payload dropped", wrong_slices, &|p| {
            p.folds[0].opening.pop();
        });
        alter("an opening payload added", wrong_slices, &|p| {
            let again = p.folds[0].opening[1].clone();
            p.folds[0].opening.push(again)
        });
        alter(
            "an opening payload a lane short",
            Some("an opening payload has the wrong length"),
            &|p| {
                p.folds[0].opening[1].pop();
            },
        );
        alter("the nonce", None, &|p| p.folds[0].nonce ^= 1);
        alter("a successor payload", None, &|p| {
            p.folds[0].successor[0][0] += Fp::ONE
        });
        alter("the last successor payload's last lane", None, &|p| {
            let last = p.folds[0].successor.last_mut().unwrap();
            *last.last_mut().unwrap() += Fp::ONE
        });
        alter("a range round", None, &|p| {
            p.folds[0].range[0].rounds[0][0] += Fp2::ONE
        });
        alter("a range claim", None, &|p| {
            p.folds[0].range[0].claims[0] += Fp2::ONE
        });
        alter("the last range stage's claim", None, &|p| {
            p.folds[0].range.last_mut().unwrap().claims[0] += Fp2::ONE
        });
        alter("a fused round", None, &|p| {
            p.folds[0].fused[0][0] += Fp2::ONE
        });
        alter("the last fused round", None, &|p| {
            *p.folds[0].fused.last_mut().unwrap().last_mut().unwrap() += Fp2::ONE
        });
        alter("the claim passed on", None, &|p| {
            p.folds[0].value += Fp2::ONE
        });
        alter("level 1's opening payload", None, &|p| {
            p.folds[1].opening[0][0] += Fp::ONE
        });
        alter("level 1's nonce", None, &|p| p.folds[1].nonce ^= 1);
        alter("a trace level's column partial", None, &|p| {
            p.folds[trace].tensor.as_mut().unwrap().partials[1] += Fp2::ONE
        });
        alter("a trace level's tensor round", None, &|p| {
            p.folds[trace].tensor.as_mut().unwrap().rounds[0][0] += Fp2::ONE
        });
        alter("a trace level's norm", None, &|p| {
            *p.folds[trace].norm.as_mut().unwrap() += Fp::ONE
        });
        alter("a trace level's opening payload", None, &|p| {
            p.folds[trace].opening[0][0] += Fp::ONE
        });
        alter("the terminal's inner image", None, &|p| {
            p.folds[last].successor[0][0] += Fp::ONE
        });
        alter("the terminal's last inner image's last lane", None, &|p| {
            let last_image = p.folds[last].successor.last_mut().unwrap();
            *last_image.last_mut().unwrap() += Fp::ONE
        });
        alter("the terminal's column partial", None, &|p| {
            p.terminal.tensor.partials[1] += Fp2::ONE
        });
        alter("the terminal's tensor round", None, &|p| {
            p.terminal.tensor.rounds[0][0] += Fp2::ONE
        });
        alter("the terminal's partial", None, &|p| {
            p.terminal.partials[0][0] += Fp::ONE
        });
        alter("the terminal's last partial", None, &|p| {
            *p.terminal.partials.last_mut().unwrap().last_mut().unwrap() += Fp::ONE
        });
        alter("the terminal's nonce", None, &|p| p.terminal.nonce ^= 1);
        alter("the terminal's response", None, &|p| {
            rice(&mut p.terminal)[0] ^= 4
        });
        alter("the terminal's response in lanes, a lane", None, &|p| {
            node(&s, &mut p.terminal);
            lanes(&mut p.terminal)[0] += Fp::ONE
        });
        alter("a quotient of (159)", None, &|p| {
            p.terminal.quotients[0][0] += Fp::ONE
        });
        alter("the last coefficient of (160)'s quotient", None, &|p| {
            *p.terminal.quotients.last_mut().unwrap().last_mut().unwrap() += Fp::ONE
        });
        alter("the terminal's σ_T", None, &|p| {
            p.terminal.setup.sigma += Fp2::ONE
        });
        alter("the terminal's setup round", None, &|p| {
            p.terminal.setup.rounds[0][0] += Fp2::ONE
        });
        alter("the terminal's s_T", None, &|p| {
            p.terminal.setup.s += Fp2::ONE
        });
        let scanned = Some("the setup sumcheck does not close");
        let merged = Some("the merge does not close");
        let kinds: BTreeSet<usize> = [0, 1, trace, last].into_iter().collect();
        for &h in &kinds {
            alter_scan(h, &mut alter);
        }
        alter("the terminal's last setup round", scanned, &|p| {
            p.terminal.setup.rounds.last_mut().unwrap()[1] += Fp2::ONE
        });
        alter("the merge's first round at 0", merged, &|p| {
            p.terminal.merge.rounds[0][0] += Fp2::ONE
        });
        alter("the merge's first round at 2", merged, &|p| {
            p.terminal.merge.rounds[0][1] += Fp2::ONE
        });
        alter("the merge's last round", merged, &|p| {
            p.terminal.merge.rounds.last_mut().unwrap()[1] += Fp2::ONE
        });
        alter("s*", merged, &|p| p.terminal.merge.s += Fp2::ONE);
        let wrong = not_refused(&variants, |p| check(&o.batch, &honest, g, p));
        assert!(wrong.is_empty(), "not refused: {wrong:#?}");
    }
    // `TWO`'s trace level, without compression: the payloads of its input,
    // which the fold before it commits under it, and its opening payload,
    // each uncompressed, and its scan.
    let o = two();
    let honest = shards(&o.batch);
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        assert_eq!(check(&o.batch, &honest, g, proof), Ok(()), "{g:?}");
        let s = o.schedule(g);
        let raw = 1 + s
            .levels
            .iter()
            .position(|l| !l.compress)
            .expect("a level without compression");
        let l = &s.levels[raw - 1];
        assert!(l.method == Method::Trace && l.s_max.is_some(), "{g:?}");
        assert_eq!(proof.folds[raw - 1].successor[0].len(), l.n_b * D_C);
        assert_eq!(proof.folds[raw].opening[0].len(), l.n_d * D_C);
        let mut variants: Vec<Variant<Proof>> = Vec::new();
        let mut alter = |name: &str, want: Option<pcs::Error>, edit: &dyn Fn(&mut Proof)| {
            let mut p = proof.clone();
            edit(&mut p);
            variants.push((format!("{g:?}: {name}"), p, want));
        };
        alter("an uncompressed level's input payload", None, &|p| {
            p.folds[raw - 1].successor[0][0] += Fp::ONE
        });
        alter("an uncompressed level's input's last lane", None, &|p| {
            let input = p.folds[raw - 1].successor.last_mut().unwrap();
            *input.last_mut().unwrap() += Fp::ONE
        });
        alter("an uncompressed level's opening payload", None, &|p| {
            *p.folds[raw].opening[0].last_mut().unwrap() += Fp::ONE
        });
        alter_scan(raw, &mut alter);
        let wrong = not_refused(&variants, |p| check(&o.batch, &honest, g, p));
        assert!(wrong.is_empty(), "not refused: {wrong:#?}");
    }
}

/// Fold `h`'s stage B messages altered by `alter`, each with the check that
/// holds it (`docs/spec/pcs.md` §4.1): its `σ_S` by the fused check, which
/// reads it before the scan; its scan's first round at 0 and at 2, its last
/// round and its `s` by the scan's close.
fn alter_scan(h: usize, alter: &mut impl FnMut(&str, Option<pcs::Error>, &dyn Fn(&mut Proof))) {
    let fused = Some("the fused sumcheck does not close");
    let scanned = Some("the setup sumcheck does not close");
    alter(&format!("fold {h}'s σ_S"), fused, &|p| {
        p.folds[h].setup.sigma += Fp2::ONE
    });
    alter(
        &format!("fold {h}'s first setup round at 0"),
        scanned,
        &|p| p.folds[h].setup.rounds[0][0] += Fp2::ONE,
    );
    alter(
        &format!("fold {h}'s first setup round at 2"),
        scanned,
        &|p| p.folds[h].setup.rounds[0][1] += Fp2::ONE,
    );
    alter(&format!("fold {h}'s last setup round"), scanned, &|p| {
        p.folds[h].setup.rounds.last_mut().unwrap()[1] += Fp2::ONE
    });
    alter(&format!("fold {h}'s s"), scanned, &|p| {
        p.folds[h].setup.s += Fp2::ONE
    });
}

/// Every input of every shard is bound, though a fresh transcript absorbs
/// none of them, so that only the relation's rows hold them: each coordinate
/// of each shard's point, each value, and the first and last lane of each
/// commitment's payloads in each shard's entry — the family's `S` in either
/// shard's — under either grouping.
#[test]
fn every_input_of_every_shard_is_bound() {
    let o = five();
    let honest = owned(&o.batch);
    let mut variants: Vec<Variant<Vec<Owned>>> = Vec::new();
    for (i, sh) in honest.iter().enumerate() {
        let mut alter = |name: String, edit: &dyn Fn(&mut [Owned])| {
            let mut v = honest.clone();
            edit(&mut v);
            variants.push((format!("shard {i}'s {name}"), v, None));
        };
        for k in 0..sh.point.len() {
            alter(format!("point coordinate {k}"), &|v| {
                v[i].point[k] += Fp2::ONE
            });
        }
        for k in 0..sh.values.len() {
            alter(format!("value {k}"), &|v| v[i].values[k] += Fp2::ONE);
        }
        for j in 0..sh.commitments.len() {
            alter(format!("commitment {j}'s first lane"), &|v| {
                let payloads = &mut v[i].commitments[j].0 .0;
                payloads[0][0] += Fp::ONE
            });
            alter(format!("commitment {j}'s last lane"), &|v| {
                let payloads = &mut v[i].commitments[j].0 .0;
                *payloads.last_mut().unwrap().last_mut().unwrap() += Fp::ONE
            });
        }
    }
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        assert_eq!(check(&o.batch, &view(&honest), g, proof), Ok(()));
        let wrong = not_refused(&variants, |v| check(&o.batch, &view(v), g, proof));
        assert!(wrong.is_empty(), "{g:?}: not refused: {wrong:#?}");
    }
}

/// A commitment of several outer slices is bound slice by slice: the first
/// and the last lane of each payload of the wide shard's two commitments — 5
/// slices of its first column group's 150 blocks, 4 of its second's 100, at
/// 32 blocks a slice — are each refused, under either grouping.
#[test]
fn every_outer_slice_of_a_commitment_is_bound() {
    let o = three();
    let honest = owned(&o.batch);
    let payloads = |c: &(Commitment, usize)| c.0 .0.len();
    let slices: Vec<usize> = honest[0].commitments.iter().map(payloads).collect();
    assert_eq!(slices, [5, 4]);
    let mut variants: Vec<Variant<Vec<Owned>>> = Vec::new();
    for (j, c) in honest[0].commitments.iter().enumerate() {
        for k in 0..payloads(c) {
            for (lane, at) in [("first", 0), ("last", c.0 .0[k].len() - 1)] {
                let mut v = honest.clone();
                v[0].commitments[j].0 .0[k][at] += Fp::ONE;
                let name = format!("commitment {j}'s payload {k}'s {lane} lane");
                variants.push((name, v, None));
            }
        }
    }
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        let wrong = not_refused(&variants, |v| check(&o.batch, &view(v), g, proof));
        assert!(wrong.is_empty(), "{g:?}: not refused: {wrong:#?}");
    }
}

/// A batch's opening is of that batch alone: the family's `S` altered in one
/// of its two shards' entries only, a fresh commitment of `S`'s shape in
/// either entry, the two shards of that family swapped with their
/// commitments, points and values, a column group claimed with a column more
/// or fewer (and a value more or fewer), the last shard dropped, and the
/// other grouping, are each refused.
#[test]
fn a_batch_other_than_the_one_opened_is_refused() {
    let o = five();
    let b = &o.batch;
    let honest = owned(b);
    // `S'`: other columns of the family's shape, under its root level.
    let shape = &b.shards[3].shape;
    let root = shape.root().expect("a root level");
    let mut rng = test_support::Rng::new(999);
    let cs = columns(&mut rng, shape.num_vars, root.d_a, 4, 2);
    let refs: Vec<&MultilinearPoly> = cs.iter().collect();
    let fresh = commit(&b.setup.0, &root, &Source::Columns(&refs)).commitment;
    assert_eq!(b.shards[0].commitments[2], b.shards[3].commitments[2]);
    let mut variants: Vec<Variant<Vec<Owned>>> = Vec::new();
    let mut alter = |name: &str, edit: &dyn Fn(&mut Vec<Owned>)| {
        let mut v = honest.clone();
        edit(&mut v);
        variants.push((name.into(), v, None));
    };
    alter("S altered in the second shard's entry only", &|v| {
        v[3].commitments[2].0 .0[0][0] += Fp::ONE
    });
    alter("S' in place of S in the first shard's entry", &|v| {
        v[0].commitments[2].0 = fresh.clone()
    });
    alter("S' in place of S in the second shard's entry", &|v| {
        v[3].commitments[2].0 = fresh.clone()
    });
    alter("the family's two shards swapped", &|v| v.swap(0, 3));
    alter("a column group of a column more", &|v| {
        v[1].commitments[0].1 += 1;
        v[1].values.insert(2, Fp2::ONE)
    });
    alter("a column group of a column fewer", &|v| {
        v[1].commitments[0].1 -= 1;
        v[1].values.remove(1);
    });
    alter("the last shard dropped", &|v| {
        v.pop();
    });
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        assert_eq!(check(b, &view(&honest), g, proof), Ok(()));
        let wrong = not_refused(&variants, |v| check(b, &view(v), g, proof));
        assert!(wrong.is_empty(), "{g:?}: not refused: {wrong:#?}");
        let other = match g {
            Grouping::Shard => Grouping::Commitment,
            Grouping::Commitment => Grouping::Shard,
        };
        assert!(
            check(b, &view(&honest), other, proof).is_err(),
            "a {g:?} opening is refused under {other:?}"
        );
    }
}

/// Claims of two groups that cancel are refused: claim 0 of shards 1 and 2,
/// each the first claim of its group under either grouping, moved by `+1` and
/// `−1`. Every claim of the batch has its own power of `ζ` (`docs/spec/pcs.md`
/// §7.2); this test fails under the mutant that restarts the powers at each
/// group on both sides (`&weights[..n]` for `&weights[claims - n..claims]`),
/// which weighs the first claim of every group 1.
#[test]
fn claims_of_two_groups_that_cancel_are_refused() {
    let o = five();
    let mut v = owned(&o.batch);
    v[1].values[0] += Fp2::ONE;
    v[2].values[0] -= Fp2::ONE;
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        assert!(check(&o.batch, &view(&v), g, proof).is_err(), "{g:?}");
    }
}

/// Claims of one group that cancel are refused: claims 0 and 1 of shard 2,
/// both of its first column group, moved by `+1` and `−1`. This test fails
/// under the mutant that weighs every claim 1.
#[test]
fn claims_of_one_group_that_cancel_are_refused() {
    let o = five();
    let mut v = owned(&o.batch);
    v[2].values[0] += Fp2::ONE;
    v[2].values[1] -= Fp2::ONE;
    for (g, proof) in BOTH.into_iter().zip(&o.proofs) {
        assert!(check(&o.batch, &view(&v), g, proof).is_err(), "{g:?}");
    }
}

/// A malformed proof of a batch is refused, never a panic: no fold, a fold
/// fewer or more; at every fold each vector — the opening payloads and the
/// successor's, the range stages, their rounds and claims, the fused rounds,
/// the tensor rounds — shortened, lengthened or emptied, an optional message
/// sent where none is due or missing where one is, a nonce out of range, a
/// norm past every bound; and at the terminal its tensor, partials, nonce,
/// quotients and scan likewise, a Rice-coded response empty, cut, of one bit
/// repeated, or overlong, and a response in lanes a lane short or long, a
/// lane past its fields or at `p − 1`, or a megabyte of lanes. And the
/// lengths stage B adds (`docs/spec/pcs.md` §4.1, §7.3), each by its own
/// count or degree: at every fold its scan of a round fewer or more or of
/// none, or with a round short, long or empty; the terminal's scan with a
/// round long or its last empty; and the merge likewise.
#[test]
fn a_malformed_batch_proof_is_refused_never_a_panic() {
    let o = three();
    let honest = shards(&o.batch);
    let proof = &o.proofs[0];
    let mut variants: Vec<Variant<Proof>> = Vec::new();
    let mut add = |name: String, p: Proof| variants.push((name, p, None));
    let mut p = proof.clone();
    p.folds.pop();
    add("a fold fewer".into(), p);
    let mut p = proof.clone();
    p.folds.push(proof.folds[0].clone());
    add("a fold more".into(), p);
    add("no fold".into(), Proof::default());
    for (h, f) in proof.folds.iter().enumerate() {
        let mut fold = |name: &str, edit: &dyn Fn(&mut Fold)| {
            let mut p = proof.clone();
            edit(&mut p.folds[h]);
            add(format!("fold {h}: {name}"), p);
        };
        fold("the tensor reduction flipped", &|f| {
            f.tensor = match f.tensor.take() {
                Some(_) => None,
                None => Some(Tensor {
                    partials: [Fp2::ZERO; 2],
                    rounds: Vec::new(),
                }),
            }
        });
        if f.tensor.is_some() {
            fold("a tensor round fewer", &|f| {
                f.tensor.as_mut().unwrap().rounds.pop();
            });
            fold("a tensor round more", &|f| {
                f.tensor.as_mut().unwrap().rounds.push(vec![Fp2::ZERO; 2])
            });
            fold("a tensor round short", &|f| {
                f.tensor.as_mut().unwrap().rounds[0].pop();
            });
            fold("a tensor round empty", &|f| {
                f.tensor.as_mut().unwrap().rounds[0].clear()
            });
        }
        fold("an opening payload fewer", &|f| {
            f.opening.pop();
        });
        fold("an opening payload more", &|f| {
            f.opening.push(f.opening[0].clone())
        });
        fold("no opening payload", &|f| f.opening.clear());
        fold("an opening payload short", &|f| {
            f.opening[0].pop();
        });
        fold("an opening payload empty", &|f| f.opening[0].clear());
        fold("the nonce u32::MAX", &|f| f.nonce = u32::MAX);
        fold("the nonce NONCES", &|f| f.nonce = pcs::params::NONCES);
        fold("a successor payload fewer", &|f| {
            f.successor.pop();
        });
        fold("a successor payload more", &|f| {
            f.successor.push(f.successor[0].clone())
        });
        fold("no successor payload", &|f| f.successor.clear());
        fold("a successor payload short", &|f| {
            f.successor[0].pop();
        });
        fold("a successor payload empty", &|f| f.successor[0].clear());
        fold("the norm flipped", &|f| {
            f.norm = match f.norm {
                Some(_) => None,
                None => Some(Fp::ZERO),
            }
        });
        if f.norm.is_some() {
            fold("the norm past every bound", &|f| f.norm = Some(-Fp::ONE));
        }
        fold("a range stage fewer", &|f| {
            f.range.pop();
        });
        fold("a range stage more", &|f| f.range.push(f.range[0].clone()));
        fold("no range stage", &|f| f.range.clear());
        fold("a range round fewer", &|f| {
            f.range[0].rounds.pop();
        });
        fold("a range round more", &|f| {
            let again = f.range[0].rounds[0].clone();
            f.range[0].rounds.push(again)
        });
        fold("no range round", &|f| f.range[0].rounds.clear());
        fold("a range round short", &|f| {
            f.range[0].rounds[0].pop();
        });
        fold("a range round empty", &|f| f.range[0].rounds[0].clear());
        fold("a last range claim fewer", &|f| {
            f.range.last_mut().unwrap().claims.pop();
        });
        fold("a last range claim more", &|f| {
            f.range.last_mut().unwrap().claims.push(Fp2::ZERO)
        });
        fold("no last range claim", &|f| {
            f.range.last_mut().unwrap().claims.clear()
        });
        fold("no first range claim", &|f| f.range[0].claims.clear());
        fold("an empty range stage", &|f| {
            f.range[0] = Stage {
                rounds: Vec::new(),
                claims: Vec::new(),
            }
        });
        fold("a fused round fewer", &|f| {
            f.fused.pop();
        });
        fold("a fused round more", &|f| f.fused.push(f.fused[0].clone()));
        fold("no fused round", &|f| f.fused.clear());
        fold("a fused round short", &|f| {
            f.fused[0].pop();
        });
        fold("a fused round empty", &|f| f.fused[0].clear());
        fold("the last fused round empty", &|f| {
            f.fused.last_mut().unwrap().clear()
        });
    }
    let mut terminal = |name: &str, edit: &dyn Fn(&mut Terminal)| {
        let mut p = proof.clone();
        edit(&mut p.terminal);
        add(format!("terminal: {name}"), p);
    };
    terminal("a tensor round fewer", &|t| {
        t.tensor.rounds.pop();
    });
    terminal("a tensor round more", &|t| {
        t.tensor.rounds.push(vec![Fp2::ZERO; 2])
    });
    terminal("no tensor round", &|t| t.tensor.rounds.clear());
    terminal("a tensor round empty", &|t| t.tensor.rounds[0].clear());
    terminal("a partial fewer", &|t| {
        t.partials.pop();
    });
    terminal("a partial more", &|t| {
        t.partials.push(t.partials[0].clone())
    });
    terminal("no partial", &|t| t.partials.clear());
    terminal("a partial short", &|t| {
        t.partials[0].pop();
    });
    terminal("a partial empty", &|t| t.partials[0].clear());
    terminal("the nonce u32::MAX", &|t| t.nonce = u32::MAX);
    terminal("no response", &|t| rice(t).clear());
    terminal("half the response", &|t| {
        let code = rice(t);
        code.truncate(code.len() / 2)
    });
    terminal("a response of ones", &|t| rice(t).fill(0xff));
    terminal("a response of zeros", &|t| rice(t).fill(0));
    terminal("a megabyte of ones", &|t| {
        t.response = Response::Rice(vec![0xff; 1 << 20])
    });
    terminal("a zero byte past the response", &|t| rice(t).push(0));
    terminal("a one bit past the response", &|t| rice(t).push(0x80));
    let s = o.schedule(Grouping::Shard);
    terminal("no lane", &|t| t.response = Response::Lanes(Vec::new()));
    terminal("a lane fewer", &|t| {
        node(&s, t);
        lanes(t).pop();
    });
    terminal("a lane more", &|t| {
        node(&s, t);
        lanes(t).push(Fp::ZERO)
    });
    terminal("a lane at 2^63", &|t| {
        node(&s, t);
        lanes(t)[0] = Fp::from_u64(1 << 63)
    });
    terminal("a lane at p − 1", &|t| {
        node(&s, t);
        lanes(t)[0] = Fp::MINUS_ONE
    });
    terminal("a megabyte of lanes", &|t| {
        t.response = Response::Lanes(vec![Fp::ZERO; 1 << 17])
    });
    terminal("a quotient fewer", &|t| {
        t.quotients.pop();
    });
    terminal("a quotient more", &|t| {
        t.quotients.push(t.quotients[0].clone())
    });
    terminal("no quotient", &|t| t.quotients.clear());
    terminal("a quotient short", &|t| {
        t.quotients[0].pop();
    });
    terminal("a quotient long", &|t| t.quotients[0].push(Fp::ZERO));
    terminal("the last quotient empty", &|t| {
        t.quotients.last_mut().unwrap().clear()
    });
    terminal("a setup round fewer", &|t| {
        t.setup.rounds.pop();
    });
    terminal("a setup round more", &|t| {
        t.setup.rounds.push(vec![Fp2::ZERO; 2])
    });
    terminal("no setup round", &|t| t.setup.rounds.clear());
    terminal("a setup round short", &|t| {
        t.setup.rounds[0].pop();
    });
    let (rounds, degree) = (
        "the setup sumcheck has the wrong rounds",
        "a sumcheck round has the wrong degree",
    );
    type ScanEdit = (&'static str, pcs::Error, fn(&mut Scan));
    let scans: [ScanEdit; 6] = [
        ("a setup round fewer", rounds, |s| {
            s.rounds.pop();
        }),
        ("a setup round more", rounds, |s| {
            s.rounds.push(vec![Fp2::ZERO; 2])
        }),
        ("no setup round", rounds, |s| s.rounds.clear()),
        ("a setup round short", degree, |s| {
            s.rounds[0].pop();
        }),
        ("a setup round long", degree, |s| {
            s.rounds[0].push(Fp2::ZERO)
        }),
        ("the last setup round empty", degree, |s| {
            s.rounds.last_mut().unwrap().clear()
        }),
    ];
    for h in 0..proof.folds.len() {
        for (name, why, edit) in scans {
            let mut p = proof.clone();
            edit(&mut p.folds[h].setup);
            variants.push((format!("fold {h}: {name}"), p, Some(why)));
        }
    }
    // The terminal's scan's count and a short round are above.
    for &(name, why, edit) in &scans[4..] {
        let mut p = proof.clone();
        edit(&mut p.terminal.setup);
        variants.push((format!("terminal: {name}"), p, Some(why)));
    }
    let wrong_rounds = "the merge has the wrong rounds";
    type MergeEdit = (&'static str, pcs::Error, fn(&mut Merge));
    let merges: [MergeEdit; 6] = [
        ("a merge round fewer", wrong_rounds, |m| {
            m.rounds.pop();
        }),
        ("a merge round more", wrong_rounds, |m| {
            m.rounds.push(vec![Fp2::ZERO; 2])
        }),
        ("no merge round", wrong_rounds, |m| m.rounds.clear()),
        ("a merge round short", degree, |m| {
            m.rounds[0].pop();
        }),
        ("a merge round long", degree, |m| {
            m.rounds[0].push(Fp2::ZERO)
        }),
        ("the last merge round empty", degree, |m| {
            m.rounds.last_mut().unwrap().clear()
        }),
    ];
    for (name, why, edit) in merges {
        let mut p = proof.clone();
        edit(&mut p.terminal.merge);
        variants.push((format!("terminal: {name}"), p, Some(why)));
    }
    let g = Grouping::Shard;
    assert_eq!(check(&o.batch, &honest, g, proof), Ok(()));
    let wrong = not_refused(&variants, |p| check(&o.batch, &honest, g, p));
    assert!(
        wrong.is_empty(),
        "{} variants; not refused: {wrong:#?}",
        variants.len()
    );
}
