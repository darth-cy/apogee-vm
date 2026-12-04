//! An opening batch's folds as the leaf runs them, through the generic
//! opening (`docs/spec/recursion.md` §5.1, §6.6 check 1), held to
//! `pcs_verify::verify_grouped` under shard grouping on the pcs tests'
//! synthetic batches — one shard, five and three — whose tails between them
//! have every fold kind: packing, then evaluation trace with and without
//! compression, on the Euclidean route.
//!
//! - every honest batch's folds accept, a setup claim a fold, and the
//!   consumer claim chain is the shards' links;
//! - every message of every fold altered is refused with `verify`'s own
//!   class, and so is every input of a shard: a point coordinate, a value
//!   and a payload lane.
//!
//! The layout, the terms and the generic programs against the compiled
//! reference are `tests/generic.rs`'s.

#[path = "../../pcs/tests/common/mod.rs"]
mod batches;

use std::sync::OnceLock;

use batches::{batch, open, shards, Batch, FIVE};
use field::{Fp, Fp2};
use pcs_verify::params::Grouping;
use pcs_verify::proof::Proof;
use pcs_verify::relation::Layout;
use pcs_verify::verify::log2_ceil;
use pcs_verify::{verify_grouped, Commitment, Schedule, Shape, Shard};
use recursion::programs::open::run::Refusal;
use recursion::programs::opening::generic::{run as generic_run, Fixed};
use recursion::programs::opening::run::{fresh, kinds_of, Folded};
use recursion::programs::opening::terms::profile_len;
use recursion::programs::opening::{Kind, Plan, COMMITMENT_TAGS};
use recursion::programs::shard::run::claim_link as claim_link_native;
use transcript::{Transcript, RATE};
use verifier_core::{commitment_digest, VerifyError};

/// Three shards: column groups of 150 and 100 columns, then a family's `M`,
/// `W` and `S` twice, the third holding the second's `S` opener. Two
/// opening slices at the root, then packing and evaluation-trace levels,
/// each compressed.
const THREE: [(u32, &[usize]); 3] = [(12, &[150, 100]), (13, &[3, 1, 2]), (13, &[3, 1, 2])];

/// One shard of two column groups, whose root successor's class is `2^20`:
/// level 1 packs, compressed, and its evaluation-trace level, the final
/// fold, is not compressed.
const ONE: [(u32, &[usize]); 1] = [(12, &[3, 2])];

/// Each batch's shards' groups, `0` (`M`), `1` (`W`), `2` (`S`), in layout
/// order, as `crates/pcs/tests/common` describes the synthetic shards.
const ONE_GROUPS: [&[usize]; 1] = [&[0, 1]];
const FIVE_GROUPS: [&[usize]; 5] = [&[0, 1, 2], &[0, 2], &[0, 1], &[0, 1, 2], &[0, 2]];
const THREE_GROUPS: [&[usize]; 3] = [&[0, 1], &[0, 1, 2], &[0, 1, 2]];

/// A batch and its opening under shard grouping.
struct Opened {
    batch: Batch,
    groups: &'static [&'static [usize]],
    proof: Proof,
}

impl Opened {
    fn new(
        seed: u64,
        shapes: &[(u32, &[usize])],
        groups: &'static [&'static [usize]],
        keys: &[(usize, usize)],
    ) -> Opened {
        let batch = batch(seed, shapes, keys);
        let proof = open(&batch, Grouping::Shard);
        Opened {
            batch,
            groups,
            proof,
        }
    }

    /// The kinds of `sh`, shards of this batch's shapes or altered in
    /// their values alone.
    fn kinds(&self, sh: &[Shard]) -> Vec<Kind> {
        kinds_of(sh, self.groups)
    }

    fn schedule(&self) -> Schedule {
        let shapes: Vec<Shape> = self.batch.shards.iter().map(|s| s.shape.clone()).collect();
        Schedule::new(&shapes, Grouping::Shard).expect("a table plans it")
    }
}

fn one() -> &'static Opened {
    static O: OnceLock<Opened> = OnceLock::new();
    O.get_or_init(|| Opened::new(7, &ONE, &ONE_GROUPS, &[]))
}

fn five() -> &'static Opened {
    static O: OnceLock<Opened> = OnceLock::new();
    O.get_or_init(|| Opened::new(13, &FIVE, &FIVE_GROUPS, &[(0, 3)]))
}

fn three() -> &'static Opened {
    static O: OnceLock<Opened> = OnceLock::new();
    O.get_or_init(|| Opened::new(41, &THREE, &THREE_GROUPS, &[(1, 2)]))
}

/// The tables a batch's generic run is fixed at: its own `μ` and `ρ`, the
/// bounds past them, as a leaf's table is past every batch's.
fn fixed_of(o: &Opened) -> Fixed {
    let s = o.schedule();
    let plan = Plan::new(s.clone(), 0);
    let parts = s.parts(0);
    let lay = Layout::new(&parts);
    let rho = log2_ceil(lay.rows());
    Fixed {
        mu_max: lay.vars() + 4,
        rho_max: rho + 3,
        band: (rho.saturating_sub(1).max(1), rho + 1),
        fold_digits: parts.iter().map(|(g, _)| g.fold_digits).max().unwrap_or(0),
        profile: profile_len(&plan),
    }
}

/// The generic folds of `proof` over `sh`, from a fresh transcript.
fn node(o: &Opened, sh: &[Shard], proof: &Proof) -> Result<Folded, Refusal> {
    generic_run(&o.kinds(sh), sh, proof, 0, fresh(), fixed_of(o))
}

/// `verify_grouped`'s answer under shard grouping, in a fresh transcript:
/// its refusal, or none.
fn native(sh: &[Shard], proof: &Proof) -> Option<VerifyError> {
    verify_grouped(&mut Transcript::new(), sh, Grouping::Shard, proof)
        .err()
        .map(VerifyError::Opening)
}

fn bump(x: &mut Fp2) {
    *x += Fp2::ONE;
}

fn bump_lane(x: &mut Fp) {
    *x += Fp::ONE;
}

/// **The folds accept every honest batch**: a setup claim a fold, the last
/// fold's point its successor's variables, and the consumer claim chain the
/// shards' links, each over its group digests, point and values.
#[test]
fn the_generic_folds_accept_every_honest_batch() {
    for o in [one(), five(), three()] {
        let sh = shards(&o.batch);
        assert_eq!(native(&sh, &o.proof), None, "verify accepts it");
        let f = node(o, &sh, &o.proof).unwrap_or_else(|r| panic!("{r:?}"));
        let s = o.schedule();
        assert_eq!(f.claims.len(), s.folds(), "a setup claim a fold");
        assert_eq!(
            f.last.point.len(),
            Layout::new(&s.parts(s.folds() - 1)).vars()
        );
        let kinds = o.kinds(&sh);
        let mut chi = [Fp::ZERO; RATE];
        for (i, (s, kind)) in sh.iter().zip(&kinds).enumerate() {
            let mut digests: [_; 3] = core::array::from_fn(|k| {
                commitment_digest(COMMITMENT_TAGS[k], &Commitment(Vec::new()))
            });
            let mut present = kind.present().into_iter();
            for (c, _) in &s.commitments {
                let k = present.next().expect("a group a commitment");
                digests[k] = commitment_digest(COMMITMENT_TAGS[k], c);
            }
            let [m, w, st] = &digests;
            chi = claim_link_native(&chi, i as u32, kind, [m, w, st], s.point, s.values);
        }
        assert_eq!(f.chain, chi, "the consumer claim chain");
    }
}

/// An alteration of a proof.
type Change = Box<dyn Fn(&mut Proof)>;

/// Every message of every fold altered, each by the program that reads it:
/// `(name, alteration)`.
fn alterations(proof: &Proof, s: &Schedule) -> Vec<(String, Change)> {
    let mut out: Vec<(String, Change)> = Vec::new();
    for (h, f) in proof.folds.iter().enumerate() {
        let mut add = |name: &str, a: Change| out.push((format!("fold {h}: {name}"), a));
        if !f.opening.is_empty() {
            add(
                "an opening payload",
                Box::new(move |p| bump_lane(&mut p.folds[h].opening[0][0])),
            );
            let last = f.opening.len() - 1;
            add(
                "the last opening payload",
                Box::new(move |p| bump_lane(p.folds[h].opening[last].last_mut().expect("a lane"))),
            );
        }
        add("the nonce", Box::new(move |p| p.folds[h].nonce += 1));
        add(
            "a nonce out of range",
            Box::new(move |p| p.folds[h].nonce = 256),
        );
        add(
            "a successor payload",
            Box::new(move |p| bump_lane(&mut p.folds[h].successor[0][0])),
        );
        add(
            "the last successor payload",
            Box::new(move |p| {
                bump_lane(
                    p.folds[h]
                        .successor
                        .last_mut()
                        .and_then(|x| x.last_mut())
                        .expect("a lane"),
                )
            }),
        );
        let stages = f.range.len();
        add(
            "a range round",
            Box::new(move |p| bump(&mut p.folds[h].range[0].rounds[0][0])),
        );
        add(
            "the last range round",
            Box::new(move |p| {
                let st = &mut p.folds[h].range[stages - 1];
                let r = st.rounds.last_mut().expect("a round");
                bump(r.last_mut().expect("a value"));
            }),
        );
        add(
            "a range claim",
            Box::new(move |p| bump(&mut p.folds[h].range[stages - 1].claims[0])),
        );
        if f.norm.is_some() {
            add(
                "the norm",
                Box::new(move |p| bump_lane(p.folds[h].norm.as_mut().expect("a norm"))),
            );
            let s_max = s.levels[h - 1].s_max.expect("the Euclidean route");
            add(
                "a norm past its bound",
                Box::new(move |p| p.folds[h].norm = Some(Fp::from_u64(s_max as u64 + 1))),
            );
        }
        if f.tensor.is_some() {
            add(
                "a column partial",
                Box::new(move |p| {
                    bump(&mut p.folds[h].tensor.as_mut().expect("a tensor").partials[1])
                }),
            );
            add(
                "a tensor round",
                Box::new(move |p| {
                    bump(&mut p.folds[h].tensor.as_mut().expect("a tensor").rounds[0][1])
                }),
            );
        }
        add(
            "a fused round",
            Box::new(move |p| bump(&mut p.folds[h].fused[0][0])),
        );
        add(
            "the last fused round",
            Box::new(move |p| {
                bump(
                    p.folds[h]
                        .fused
                        .last_mut()
                        .and_then(|r| r.last_mut())
                        .expect("a value"),
                )
            }),
        );
        add("w̃(r₂)", Box::new(move |p| bump(&mut p.folds[h].value)));
        add("σ_S", Box::new(move |p| bump(&mut p.folds[h].setup.sigma)));
        add(
            "a scan round",
            Box::new(move |p| bump(&mut p.folds[h].setup.rounds[0][0])),
        );
        add(
            "the last scan round",
            Box::new(move |p| {
                let r = p.folds[h].setup.rounds.last_mut().expect("a scan round");
                bump(r.last_mut().expect("a value"));
            }),
        );
        add("s", Box::new(move |p| bump(&mut p.folds[h].setup.s)));
    }
    out
}

/// **Every message of every fold altered is refused as natively**: the
/// generic programs refuse with `verify_grouped`'s own class.
#[test]
fn every_fold_message_altered_is_refused_as_natively() {
    for o in [one(), five(), three()] {
        let sh = shards(&o.batch);
        let s = o.schedule();
        for (name, alter) in alterations(&o.proof, &s) {
            let mut p = o.proof.clone();
            alter(&mut p);
            let want = native(&sh, &p).unwrap_or_else(|| panic!("{name}: verify accepts it"));
            let got = node(o, &sh, &p).err();
            assert_eq!(got.as_ref().map(Refusal::class), Some(&want), "{name}");
        }
    }
}

/// **Every input of a shard altered is refused as natively**: a point
/// coordinate, a value and a payload lane of each shard, which reach the
/// opening through its claims and payloads, refused by the generic programs
/// with `verify_grouped`'s class.
#[test]
fn every_input_of_a_shard_altered_is_refused_as_natively() {
    for o in [five(), three()] {
        for i in 0..o.batch.shards.len() {
            for what in ["a point coordinate", "a value", "a payload lane"] {
                let honest = shards(&o.batch);
                let mut point = honest[i].point.to_vec();
                let mut values = honest[i].values.to_vec();
                let mut commitments: Vec<(Commitment, usize)> = honest[i]
                    .commitments
                    .iter()
                    .map(|&(c, n)| (c.clone(), n))
                    .collect();
                match what {
                    "a point coordinate" => bump(&mut point[3]),
                    "a value" => bump(values.last_mut().expect("a value")),
                    _ => bump_lane(&mut commitments[0].0 .0[0][5]),
                }
                let mut sh = honest.clone();
                sh[i] = Shard {
                    commitments: commitments.iter().map(|(c, n)| (c, *n)).collect(),
                    point: &point,
                    values: &values,
                };
                let want = native(&sh, &o.proof)
                    .unwrap_or_else(|| panic!("{what} of shard {i}: verify accepts it"));
                let got = node(o, &sh, &o.proof).err();
                assert_eq!(
                    got.as_ref().map(Refusal::class),
                    Some(&want),
                    "shard {i}, {what}"
                );
            }
        }
    }
}
