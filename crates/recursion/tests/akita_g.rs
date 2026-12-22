//! Akita-G as an op list (`recursion::ops::akita`, `docs/spec/recursion.md`
//! §6.7): small batches under P2BN254 with W's prefix group, as `pcs`' own
//! Akita-G suite builds them, against `pcs_verify::verify_g`.

mod canon;
#[path = "../../pcs/tests/common/mod.rs"]
mod common;
mod whole;

use std::sync::OnceLock;

use common::{batch, fp2, open_with, shards, Batch};
use field::{Fp, Fp2};
use pcs::params::Profile;
use pcs::verify::{rice_decode, rice_encode, rice_k};
use pcs::{commit, open_g, prefix_columns, setup_eval, Opener, Prefix, Proof};
use pcs::{Schedule, SetupClaim, Shape, Shard, Source};
use poly::MultilinearPoly;
use recursion::ops::akita::{verify_g, Claims};
use recursion::ops::{self, Op, Ops, X};
use recursion::Builder;
use transcript::{Suite, Transcript};

/// The prefix's variables here: two columns of `2^12`.
const N: usize = 13;

/// Two shards, whose G schedule has a packing level and a trace level after
/// the root.
const SHAPES: [(u32, &[usize]); 2] = [(13, &[3, 1, 2]), (12, &[150, 100])];

struct G {
    batch: Batch,
    opener: Opener,
    claim: SetupClaim<N>,
    proof: Proof,
}

fn g(seed: u64) -> G {
    let batch = batch(seed, &SHAPES, &[]);
    let setup = batch.setup.prefix();
    let columns = prefix_columns(setup, N);
    let refs: Vec<&MultilinearPoly> = columns.iter().collect();
    let root = prefix_shape().root().unwrap();
    let opener = commit(setup, &root, &Source::Columns(&refs));
    let mut rng = test_support::Rng::new(seed);
    let rho: [Fp2; N] = core::array::from_fn(|_| fp2(&mut rng));
    let claim = SetupClaim {
        rho,
        s: setup_eval(setup, &rho),
    };
    let proof = open_with(&batch, |sh| {
        open_g(&mut fresh(), setup, sh, Some((&opener, &claim)))
    });
    G {
        batch,
        opener,
        claim,
        proof,
    }
}

fn honest() -> &'static G {
    static G7: OnceLock<G> = OnceLock::new();
    G7.get_or_init(|| g(7))
}

fn prefix_shape() -> Shape {
    Shape {
        num_vars: N as u32 - 1,
        columns: vec![2],
    }
}

fn fresh() -> Transcript {
    Transcript::of(Suite::P2BN254)
}

fn native(g: &G, proof: &Proof) -> Result<(), pcs::Error> {
    let claim = &g.claim;
    let prefix = Some(Prefix {
        commitment: &g.opener.commitment,
        claim,
    });
    let (setup, sh) = (g.batch.setup.prefix(), shards(&g.batch));
    pcs::verify_g(&mut fresh(), setup, &sh, prefix, proof)
}

/// A list, its data tape and W's whole list of it.
type Built = (Vec<Op>, Vec<u64>, Vec<Op>);

/// The list of `proof`'s check, the claims on it first, with its data tape,
/// as recorded; or the plan's refusal.
fn planned(g: &G, proof: &Proof) -> Result<Ops, String> {
    let mut o = Ops::new();
    let sp = o.fresh();
    let ext = |o: &mut Ops, xs: &[Fp2]| -> Vec<X> {
        xs.iter().map(|x| X([o.tape(x.c0), o.tape(x.c1)])).collect()
    };
    let mut sh = shards(&g.batch);
    let mut claims = Vec::new();
    for s in &sh {
        let lanes =
            |o: &mut Ops, c: &pcs::Commitment| c.0.iter().flatten().map(|&x| o.tape(x)).collect();
        claims.push(Claims {
            point: ext(&mut o, s.point),
            values: ext(&mut o, s.values),
            commitments: s
                .commitments
                .iter()
                .map(|(c, _)| lanes(&mut o, c))
                .collect(),
        });
    }
    let (rho, s) = (ext(&mut o, &g.claim.rho), ext(&mut o, &[g.claim.s])[0]);
    sh.push(Shard {
        commitments: vec![(&g.opener.commitment, 2)],
        point: &g.claim.rho[..N - 1],
        values: &[Fp2::ZERO; 2],
    });
    let setup = g.batch.setup.prefix();
    verify_g(&mut o, sp, setup, &sh, claims, Some((&rho, s)), proof)
        .map_err(|e| format!("plan: {e:?}"))?;
    Ok(o)
}

/// The list of `proof`'s check, its data tape, the claims on it first, and
/// W's whole list of it (`Ops::whole`); or the plan's refusal.
fn build(g: &G, proof: &Proof) -> Result<Built, String> {
    let o = planned(g, proof)?;
    let data = o.data().to_vec();
    let mut whole = o.clone();
    whole.whole();
    Ok((o.finish(), data, whole.finish()))
}

/// The list and W's whole list over their data tape: each `()`, or where
/// it refuses.
fn listed(g: &G, proof: &Proof) -> [Result<(), String>; 2] {
    match build(g, proof) {
        Ok((list, data, whole)) => [list, whole].map(|list| {
            ops::eval(&list, &data, &[])
                .map(|_| ())
                .map_err(|r| format!("{r:?}"))
        }),
        Err(e) => [Err(e.clone()), Err(e)],
    }
}

/// The response moved: `f` of its coefficients, re-encoded.
fn response(p: &mut Proof, f: fn(&mut Vec<i64>, i64)) {
    let shapes: Vec<Shape> = (SHAPES.iter())
        .map(|&(n, c)| Shape {
            num_vars: n,
            columns: c.to_vec(),
        })
        .chain([prefix_shape()])
        .collect();
    let tm = Schedule::plan_in(Profile::G, &shapes).unwrap().terminal;
    let (n, k) = (tm.m * tm.d_a, rice_k(&tm));
    let mut z = rice_decode(&p.terminal.response, n, k, usize::MAX).unwrap();
    f(&mut z, pcs::verify::isqrt(tm.s_max) as i64);
    p.terminal.response = rice_encode(&z, k);
}

type Twin = (&'static str, fn(&mut Proof));

/// The wires `op` reads.
fn reads(op: &Op) -> Vec<u32> {
    match op {
        Op::Const(_) | Op::Input(_) | Op::Record(_) => Vec::new(),
        Op::Inv(a) | Op::Range(a, _) | Op::Halves(a) => vec![*a],
        Op::Add(a, b) | Op::Sub(a, b) | Op::Mul(a, b) | Op::Div(a, b) | Op::Equal(a, b) => {
            vec![*a, *b]
        }
        Op::Perm(a, b, c) => vec![*a, *b, *c],
        Op::Lin(terms) => terms.iter().map(|t| t.0).collect(),
    }
}

/// **The response is not absorbed.** `verify_g` absorbs the terminal's
/// response after drawing its last challenge, the root, and draws nothing
/// after it; the list does not absorb it, so every permutation's state is
/// read by an op after it: a squeeze, the next permutation or a member's
/// check.
#[test]
fn every_permutation_is_read() {
    let g = honest();
    let list = build(g, &g.proof).unwrap().0;
    let (mut read, mut perms) = (Vec::new(), Vec::new());
    for (i, op) in list.iter().enumerate() {
        for w in reads(op) {
            read[w as usize] = true;
        }
        if matches!(op, Op::Perm(..)) {
            perms.push((i, read.len()));
        }
        read.extend(std::iter::repeat_n(false, op.outs() as usize));
    }
    let dead: Vec<usize> = (perms.iter())
        .filter(|&&(_, w)| !read[w..w + 3].contains(&true))
        .map(|p| p.0)
        .collect();
    assert!(!perms.is_empty() && dead.is_empty(), "no op reads {dead:?}");
}

/// **Akita-G's list is `verify_g`.** The honest batch is accepted by both;
/// each twin — the prefix values, every kind of fold message, the terminal's
/// and its response, within and past its bound — is refused by both, the
/// list at its plan or at an op, and W's whole list as well.
#[test]
fn akita_gs_list_accepts_and_refuses_as_verify_g() {
    let g = honest();
    assert_eq!(native(g, &g.proof), Ok(()));
    assert_eq!(listed(g, &g.proof), [Ok(()), Ok(())]);
    let twins: [Twin; 14] = [
        ("v₀", |p| p.prefix[0] += Fp2::ONE),
        ("an opening payload", |p| {
            p.folds[0].opening[0][0] += Fp::ONE
        }),
        ("the root's nonce", |p| p.folds[0].nonce ^= 1),
        ("a successor", |p| p.folds[1].successor[0][0] += Fp::ONE),
        ("the norm", |p| {
            p.folds[2].norm = p.folds[2].norm.map(|n| n + Fp::ONE)
        }),
        ("a range round", |p| {
            p.folds[1].range[0].rounds[0][0] += Fp2::ONE
        }),
        ("a fused round", |p| p.folds[0].fused[3][1] += Fp2::ONE),
        ("w̃(r₂)", |p| p.folds[2].value += Fp2::ONE),
        ("a tensor partial", |p| {
            p.terminal.tensor.partials[1] += Fp2::ONE
        }),
        ("a terminal partial", |p| {
            p.terminal.partials[0][5] += Fp::ONE
        }),
        ("the terminal's nonce", |p| p.terminal.nonce ^= 2),
        ("a response coefficient", |p| response(p, |z, _| z[9] += 1)),
        ("a response past its bound", |p| {
            response(p, |z, top| z[0] = top + 1)
        }),
        ("a scan", |p| p.folds[0].setup.sigma = Fp2::ONE),
    ];
    for (name, tamper) in twins {
        let mut twin = g.proof.clone();
        tamper(&mut twin);
        let (native, [listed, whole]) = (native(g, &twin), listed(g, &twin));
        assert!(
            native.is_err() && listed.is_err() && whole.is_err(),
            "{name}: {native:?}, {listed:?}, {whole:?}"
        );
    }
}

/// **The list is its class's.** Two batches of the same shapes from other
/// seeds give byte-identical lists, which round-trip their file; only the
/// data tape differs, and each list accepts its own.
#[test]
fn two_batches_of_a_class_give_one_list() {
    let (a, b) = (honest(), g(8));
    let ((la, da, wa), (lb, db, wb)) = (build(a, &a.proof).unwrap(), build(&b, &b.proof).unwrap());
    let file = ops::encode(&la);
    assert!(file == ops::encode(&lb), "the lists' files differ");
    assert!(
        ops::encode(&wa) == ops::encode(&wb),
        "the whole lists' files differ"
    );
    assert_eq!(ops::decode(&file).as_ref(), Some(&la));
    assert!(da.len() == db.len() && da != db);
    assert!(ops::eval(&lb, &db, &[]).is_ok());
}

/// **The list holds every hint and every lane it takes.** The honest
/// witness with one hint, a quotient or an inverse, or one data lane moved
/// by one is refused: a spread of each, by the list and by W's whole list.
#[test]
fn a_moved_hint_or_lane_is_refused() {
    let g = honest();
    let (list, data, whole) = build(g, &g.proof).unwrap();
    for list in [&list, &whole] {
        let hints: Vec<usize> = (0..list.len())
            .filter(|&i| matches!(list[i], Op::Div(..) | Op::Inv(_)))
            .collect();
        for &i in hints.iter().step_by(hints.len() / 24) {
            let moved = ops::eval_with(list, &data, &[], Some(i));
            assert!(moved.is_err(), "hint {i}, {:?}", list[i]);
        }
        for j in (0..data.len()).step_by(data.len() / 24) {
            let mut moved = data.clone();
            moved[j] += 1;
            assert!(ops::eval(list, &moved, &[]).is_err(), "lane {j}");
        }
    }
}

/// **The list keeps its size.** The honest list's ops, its `DIV`s (hinted
/// quotients, each reduction's among them) and the bits its `RANGE`s hold,
/// as this builder makes them. The values `docs/spec/recursion.md` §6.7
/// reduces once, where they are made, spare thousands of products a
/// reduction each: one of them left wide again adds thousands of `DIV`s, or
/// for a packing level's `α^stride` thousands of range bits, which the
/// circuit pays for. W's whole list of it (`Ops::whole`) is pinned too: it
/// is the one the circuit is built from, and a check it stops dropping, or
/// work it stops skipping, shows here and nowhere else before a full-size
/// count. A change to the builder that moves these counts sets them anew
/// here, and says why where they grow.
#[test]
fn the_list_keeps_its_size() {
    let g = honest();
    let (list, _, whole) = build(g, &g.proof).unwrap();
    let size = |list: &[Op]| {
        let divs = list.iter().filter(|op| matches!(op, Op::Div(..))).count();
        let bits: u64 = (list.iter())
            .map(|op| match *op {
                Op::Range(_, k) => u64::from(k),
                _ => 0,
            })
            .sum();
        (list.len(), divs, bits)
    };
    assert_eq!(
        size(&list),
        (3_905_264, 61_884, 15_852_946),
        "ops, DIVs and range bits"
    );
    assert_eq!(
        size(&whole),
        (3_897_229, 61_554, 15_787_866),
        "the whole list's ops, DIVs and range bits"
    );
}

/// **W's whole list drops only what no check needs** (`Ops::whole`): it
/// keeps every equality and every lane, drops the reductions no check
/// reads but holds every quotient it reads, round-trips its file and
/// accepts the honest batch.
#[test]
fn the_whole_list_drops_only_what_no_check_needs() {
    let g = honest();
    let (list, data, whole) = build(g, &g.proof).unwrap();
    let count = |l: &[Op], f: fn(&Op) -> bool| l.iter().filter(|&op| f(op)).count();
    let equal: fn(&Op) -> bool = |op| matches!(op, Op::Equal(..));
    let lane: fn(&Op) -> bool = |op| matches!(op, Op::Input(_) | Op::Record(_));
    let range: fn(&Op) -> bool = |op| matches!(op, Op::Range(..));
    assert_eq!(count(&whole, equal), count(&list, equal), "every equality");
    assert_eq!(count(&whole, lane), count(&list, lane), "every lane");
    assert!(count(&whole, range) < count(&list, range), "reductions");
    let held = whole::quotients_held(&whole);
    assert!(held.as_ref().is_ok_and(|&n| n > 0), "{held:?}");
    assert_eq!(ops::decode(&ops::encode(&whole)).as_ref(), Some(&whole));
    assert!(ops::eval(&whole, &data, &[]).is_ok());
}

/// **The pruning pass keeps every check below `p` here.** The checks that
/// a value is below `p` (`canon`), counted before and after the wrap step's
/// pruning pass (`Ops::whole`) over the ties the builder records: all
/// 24,692 kept, among them the 9 tied to a reduction's quotient, a looser
/// rule (any `RANGE(x, 64)` of an `ADD`) finding as many; the 660 range
/// checks it drops, all tied, are a quotient's and a remainder's of each of
/// 330 reductions no kept op reads. A pass that drops a tied check below
/// `p` fails here, as one that keeps other than its rule does.
#[test]
fn the_pruning_pass_keeps_every_check_below_p() {
    let g = honest();
    let (c, _) = canon::Canon::of(planned(g, &g.proof).unwrap());
    print!("{c}");
    assert_eq!(c.below_p, [24_692, 24_692], "checks below p");
    let tied = c.tied_below_p;
    assert_eq!(tied, [9, 9], "checks below p tied to a reduction");
    assert_eq!(c.looser, c.below_p, "the looser rule");
    assert_eq!(c.ops, [3_905_264, 3_897_229], "ops");
    let dropped = [
        (canon::Kind::Quotient, 330, 330),
        (canon::Kind::Remainder, 330, 330),
    ];
    assert_eq!(
        c.dropped(),
        dropped,
        "range checks dropped: kind, all, tied"
    );
    c.hold();
}
