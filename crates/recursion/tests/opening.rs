//! An opening batch's folds as the node runs them (`docs/spec/recursion.md`
//! §4.3 item 3, §6.6 check 1), held to `pcs_verify::verify` on the pcs
//! tests' synthetic batches — one shard and several, under both groupings,
//! whose tails between them have every fold kind: packing, then evaluation
//! trace with and without compression, on the Euclidean route.
//!
//! - every honest batch's folds accept, a call a program, and the consumer
//!   claim chain is the shards' links;
//! - every message of every fold altered, and every input of a shard, is
//!   refused with `verify`'s own class and message, and so is a message of
//!   the wrong count or length, by the plan;
//! - the programs' terms of `m_local(r₂)`, the targets and `ω̃(ρ)`, at random
//!   public inputs of real layouts, are `local::local`'s run family by run
//!   family, `contract::contract`'s, `setup::weights`' use by use and
//!   `contract::kappa`'s;
//! - O1 is `batch_transcript`'s first message, the chains and links are
//!   their native forms, and a fold's input not its predecessor's successor
//!   is refused;
//! - `PROFILE`'s `B` profile, which every `GROUP` of a root shares
//!   (`docs/spec/recursion.md` §6.4 item 3), gives each group the uses of
//!   `ω̃(ρ)` its own profile gives, at random inputs, and the folds with it
//!   the whole folds' values and refusals on every batch and alteration.
//!
//! **Compiled out** until stage 3: the old shape programs' tests, which the generic opening replaces (K-shard stage 3b).
#![cfg(any())]

#[path = "../../pcs/tests/common/mod.rs"]
mod batches;

use std::sync::OnceLock;

use batches::{batch, open, shards, Batch, BOTH, FIVE};
use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use pcs_verify::params::{Grouping, Method, D_C, D_F2};
use pcs_verify::proof::Proof;
use pcs_verify::relation::{Layout, Opening, PackGroup, Public};
use pcs_verify::sample::fold_challenges;
use pcs_verify::{verify_grouped, Commitment, Schedule, Shape, Shard};
use poly::eq_table;
use recursion::programs::frame::Cursor;
use recursion::programs::open::run::Refusal;
use recursion::programs::opening::run::{fresh, kinds_of, run, run_whole, Folded};
use recursion::programs::opening::terms::{kappa, profile, profile_len, Open, Weigh};
use recursion::programs::opening::{
    chain, chain_at, chain_native, claim_link, fold, o1, root_entry, Kind, Passed, Plan, Read,
    Successor, CARRY, COMMITMENT_TAGS,
};
use recursion::programs::shard::run::claim_link as claim_link_native;
use recursion::programs::shard::{stage, Batch as BatchBlob};
use recursion::{Builder, Native, Tape};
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
/// order, which a circuit's committed layout fixes and the synthetic shards
/// name none for: `FIVE`'s as `crates/pcs/tests/common` describes them.
const ONE_GROUPS: [&[usize]; 1] = [&[0, 1]];
const FIVE_GROUPS: [&[usize]; 5] = [&[0, 1, 2], &[0, 2], &[0, 1], &[0, 1, 2], &[0, 2]];
const THREE_GROUPS: [&[usize]; 3] = [&[0, 1], &[0, 1, 2], &[0, 1, 2]];

/// A batch and its opening under each grouping of [`BOTH`].
struct Opened {
    batch: Batch,
    groups: &'static [&'static [usize]],
    proofs: [Proof; 2],
}

impl Opened {
    fn new(
        seed: u64,
        shapes: &[(u32, &[usize])],
        groups: &'static [&'static [usize]],
        keys: &[(usize, usize)],
    ) -> Opened {
        let batch = batch(seed, shapes, keys);
        let proofs = BOTH.map(|g| open(&batch, g));
        Opened {
            batch,
            groups,
            proofs,
        }
    }

    /// The kinds of `sh`, shards of this batch's shapes or altered in
    /// their values alone.
    fn kinds(&self, sh: &[Shard]) -> Vec<Kind> {
        kinds_of(sh, self.groups)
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

/// The node's folds of `proof` over `o`'s shards, from a fresh transcript.
fn node(o: &Opened, grouping: Grouping, proof: &Proof) -> Result<Folded, Refusal> {
    let sh = shards(&o.batch);
    run(&o.kinds(&sh), &sh, grouping, proof, 0, fresh())
}

/// `verify_grouped`'s answer, in a fresh transcript: its refusal, or none.
fn native(b: &Batch, grouping: Grouping, proof: &Proof) -> Option<VerifyError> {
    verify_grouped(&mut Transcript::new(), &shards(b), grouping, proof)
        .err()
        .map(VerifyError::Opening)
}

fn bump(x: &mut Fp2) {
    *x += Fp2::ONE;
}

fn bump_lane(x: &mut Fp) {
    *x += Fp::ONE;
}

#[test]
fn the_folds_accept_every_honest_batch_a_call_a_program() {
    for o in [one(), five(), three()] {
        for (grouping, proof) in BOTH.iter().zip(&o.proofs) {
            assert_eq!(native(&o.batch, *grouping, proof), None, "{grouping:?}");
            let f = node(o, *grouping, proof).unwrap_or_else(|r| panic!("{grouping:?}: {r:?}"));
            let shapes: Vec<Shape> = o.batch.shards.iter().map(|s| s.shape.clone()).collect();
            let s = Schedule::new(&shapes, *grouping).expect("a table plans it");
            assert_eq!(f.claims.len(), s.folds(), "a setup claim a fold");
            assert_eq!(f.calls.len(), 2 + s.groups.len() + 1 + s.levels.len());
            assert_eq!(f.calls[..2], ["ROOT", "PROFILE"]);
            assert_eq!(f.calls[2 + s.groups.len()], "ROOT_END");
            assert_eq!(f.last.point.len(), {
                let parts = s.parts(s.folds() - 1);
                Layout::new(&parts).vars()
            });
        }
    }
}

/// Every fold kind after the root is in a tail the folds are altered on,
/// under either grouping: `THREE`'s packs at level 1 and compresses its
/// evaluation-trace levels, and `ONE`'s trace level has no compression, each
/// on the Euclidean route. No one tail has both: over every root class the
/// format admits, the planner (`docs/spec/pcs.md` §5) stops compressing only
/// at class `2^20`, after level 1, and that tail has one trace level.
#[test]
fn the_tail_has_every_fold_kind() {
    let tail = |batch: &[(u32, &[usize])], grouping| {
        let shapes: Vec<Shape> = batch
            .iter()
            .map(|&(n, c)| Shape {
                num_vars: n,
                columns: c.to_vec(),
            })
            .collect();
        Schedule::new(&shapes, grouping)
            .expect("a table plans it")
            .levels
    };
    for grouping in BOTH {
        let three = tail(&THREE, grouping);
        assert_eq!(three[0].method, Method::Pack, "{grouping:?}");
        assert!(
            three
                .iter()
                .any(|l| l.method == Method::Trace && l.compress && l.s_max.is_some()),
            "{grouping:?}"
        );
        let one = tail(&ONE, grouping);
        assert!(
            one.iter()
                .any(|l| l.method == Method::Trace && !l.compress && l.s_max.is_some()),
            "{grouping:?}"
        );
    }
}

#[test]
fn the_consumer_claim_chain_is_the_shards_links() {
    for o in [one(), five(), three()] {
        let sh = shards(&o.batch);
        let kinds = o.kinds(&sh);
        let f = node(o, Grouping::Shard, &o.proofs[0]).expect("accepted");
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
        assert_eq!(f.chain, chi);
        let f = node(o, Grouping::Commitment, &o.proofs[1]).expect("accepted");
        assert_eq!(f.chain, [Fp::ZERO; RATE], "no chain under another grouping");
    }
}

/// An alteration of a proof.
type Change = Box<dyn Fn(&mut Proof)>;

/// Every message of every fold altered, each by the program that reads it:
/// `(name, alteration)`.
type Alter = (String, Change);

fn alterations(proof: &Proof, s: &Schedule) -> Vec<Alter> {
    let mut out: Vec<Alter> = Vec::new();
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
            Box::new(move |p| bump(&mut p.folds[h].setup.rounds[21][1])),
        );
        add("s", Box::new(move |p| bump(&mut p.folds[h].setup.s)));
    }
    out
}

#[test]
fn every_fold_message_altered_is_refused_as_natively() {
    for o in [one(), five(), three()] {
        for (grouping, proof) in BOTH.iter().zip(&o.proofs) {
            let shapes: Vec<Shape> = o.batch.shards.iter().map(|s| s.shape.clone()).collect();
            let s = Schedule::new(&shapes, *grouping).expect("a table plans it");
            for (name, alter) in alterations(proof, &s) {
                let mut p = proof.clone();
                alter(&mut p);
                let want = native(&o.batch, *grouping, &p)
                    .unwrap_or_else(|| panic!("{grouping:?}, {name}: verify accepts it"));
                let got = node(o, *grouping, &p).err();
                assert_eq!(
                    got.as_ref().map(Refusal::class),
                    Some(&want),
                    "{grouping:?}, {name}"
                );
            }
        }
    }
}

#[test]
fn every_input_of_a_shard_altered_is_refused_as_natively() {
    // The pcs tests' transcript is fresh: a shard's inputs reach the opening
    // through its claims and payloads alone, which `GROUP` reads.
    for o in [five(), three()] {
        for (grouping, proof) in BOTH.iter().zip(&o.proofs) {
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
                    let want = verify_grouped(&mut Transcript::new(), &sh, *grouping, proof)
                        .err()
                        .map(VerifyError::Opening)
                        .unwrap_or_else(|| panic!("{what} of shard {i}: verify accepts it"));
                    let got = run(&o.kinds(&sh), &sh, *grouping, proof, 0, fresh()).err();
                    assert_eq!(
                        got.as_ref().map(Refusal::class),
                        Some(&want),
                        "{grouping:?}, shard {i}, {what}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_message_of_the_wrong_count_or_length_is_refused_by_the_plan() {
    let o = three();
    let proof = &o.proofs[0];
    let cases: Vec<(&str, Change)> = vec![
        (
            "a fold too many",
            Box::new(|p| p.folds.push(p.folds[1].clone())),
        ),
        (
            "an opening payload dropped",
            Box::new(|p| {
                p.folds[0].opening.pop();
            }),
        ),
        (
            "an opening payload short",
            Box::new(|p| {
                p.folds[0].opening[0].pop();
            }),
        ),
        (
            "a successor payload dropped",
            Box::new(|p| {
                p.folds[0].successor.pop();
            }),
        ),
        (
            "a successor payload long",
            Box::new(|p| p.folds[1].successor[0].push(Fp::ZERO)),
        ),
        (
            "a range stage dropped",
            Box::new(|p| {
                p.folds[1].range.pop();
            }),
        ),
        (
            "a range round dropped",
            Box::new(|p| {
                p.folds[0].range[0].rounds.pop();
            }),
        ),
        (
            "a range round of another degree",
            Box::new(|p| {
                p.folds[0].range[0].rounds[0].pop();
            }),
        ),
        (
            "a range claim too many",
            Box::new(|p| p.folds[0].range[0].claims.push(Fp2::ZERO)),
        ),
        (
            "a fused round dropped",
            Box::new(|p| {
                p.folds[0].fused.pop();
            }),
        ),
        (
            "a scan round dropped",
            Box::new(|p| {
                p.folds[0].setup.rounds.pop();
            }),
        ),
        (
            "a scan round of another degree",
            Box::new(|p| p.folds[2].setup.rounds[3].push(Fp2::ZERO)),
        ),
        (
            "a tensor reduction at a packing level",
            Box::new(|p| {
                let t = p.folds[2].tensor.clone();
                p.folds[1].tensor = t;
            }),
        ),
        (
            "a norm off the Euclidean route",
            Box::new(|p| p.folds[0].norm = Some(Fp::ONE)),
        ),
    ];
    for (name, alter) in cases {
        let mut p = proof.clone();
        alter(&mut p);
        let want =
            native(&o.batch, Grouping::Shard, &p).unwrap_or_else(|| panic!("{name}: accepted"));
        match node(o, Grouping::Shard, &p) {
            Err(Refusal::Plan(class)) => assert_eq!(class, want, "{name}"),
            other => panic!("{name}: {other:?}"),
        }
    }
}

#[test]
fn a_batch_verify_refuses_before_its_messages_the_plan_refuses() {
    let o = five();
    let sh = shards(&o.batch);
    let kinds = o.kinds(&sh);
    let p = &o.proofs[0];
    let empty: Vec<Shard> = Vec::new();
    match run(&[], &empty, Grouping::Shard, p, 0, fresh()) {
        Err(Refusal::Plan(class)) => {
            assert_eq!(class, VerifyError::Opening("an opening batch has no shard"))
        }
        other => panic!("{other:?}"),
    }
    let mut short = sh.clone();
    let values = &sh[1].values[1..];
    short[1].values = values;
    let want = native_shards(&short, p);
    match run(&kinds, &short, Grouping::Shard, p, 0, fresh()) {
        Err(Refusal::Plan(class)) => assert_eq!(Some(class), want),
        other => panic!("{other:?}"),
    }
}

fn native_shards(sh: &[Shard], p: &Proof) -> Option<VerifyError> {
    verify_grouped(&mut Transcript::new(), sh, Grouping::Shard, p)
        .err()
        .map(VerifyError::Opening)
}

// -- the terms at random public inputs --------------------------------------------

/// SplitMix64.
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

/// Fold `h` of `s` at random public inputs: the programs' terms, run family
/// by run family, target by target and use by use, against `local::local`,
/// `contract::contract`, `setup::weights` and `contract::kappa`.
fn check_terms(s: &Schedule, h: usize, rng: &mut Rng) {
    let plan = Plan::new(s.clone(), h);
    let parts = s.parts(h);
    let lay = Layout::new(&parts);
    let l = parts[0].0;
    let (mu, t) = (lay.vars(), plan.tau1());
    let alpha = rng.fp2();
    let r2 = rng.fp2s(mu);
    let tau1 = rng.fp2s(t);
    let rho = rng.fp2s(pcs_verify::SETUP_VARS);
    let eq_rows = eq_table(&tau1);
    let Some(chal) = fold_challenges(rng.fp2(), 0, l.family, lay.blocks) else {
        return;
    };
    // Every chain's payload: compressed, the second map's 16 lanes; else
    // its rank's raw rows of 64.
    let payloads: Vec<Vec<Fp>> = (0..lay.chains())
        .map(|ch| {
            let n = match l.compress {
                true => D_F2,
                false => lay.chain(ch).1 * D_C,
            };
            (0..n).map(|_| rng.fp()).collect()
        })
        .collect();
    // The opening: per group a point and its claims' values and weights, or
    // a trace fold's tensor reduction.
    let (opening, opens): (Opening, Vec<Open<Fp2>>) = match l.method {
        Method::Pack => {
            let mut groups = Vec::new();
            let mut opens = Vec::new();
            let total = plan.claims();
            let zeta = rng.fp2();
            let mut a = 0;
            for (g, ((gl, _), ga)) in parts.iter().zip(&lay.groups).enumerate() {
                // A root group's point is its shard's; level 1's the root's
                // successor's.
                let vars = match h {
                    0 => s.shapes[s.groups[g].shard].num_vars as usize,
                    _ => gl.input_len.trailing_zeros() as usize,
                };
                let point = rng.fp2s(vars);
                let columns = gl.blocks / ((1usize << vars) / gl.block_len());
                let values = rng.fp2s(columns);
                let weights: Vec<Fp2> = (0..columns)
                    .map(|c| {
                        if total > 1 {
                            pow(zeta, a + c)
                        } else {
                            Fp2::ONE
                        }
                    })
                    .collect();
                a += columns;
                let pg = pcs_verify::verify::pack_claims(gl, ga.first, &point, &values, &weights);
                opens.push(open_of(&pg));
                groups.push(pg);
            }
            (Opening::Pack(groups), opens)
        }
        Method::Trace => {
            let lp = (l.d_a / 2).trailing_zeros() as usize;
            let log_m = l.m.trailing_zeros() as usize;
            let rho_t = rng.fp2s(lp + log_m + lay.blocks.ilog2() as usize);
            let (theta, value) = (rng.fp2(), rng.fp2());
            let o = Opening::Trace {
                rho_pack: rho_t[..lp].to_vec(),
                rho_pos: rho_t[lp..lp + log_m].to_vec(),
                rho_blk: rho_t[lp + log_m..].to_vec(),
                theta,
                value,
            };
            let open = Open::Trace {
                rho_pack: rho_t[..lp].to_vec(),
                rho_pos: rho_t[lp..lp + log_m].to_vec(),
                rho_blk: rho_t[lp + log_m..].to_vec(),
                theta,
                value,
            };
            (o, vec![open])
        }
    };
    let public = Public {
        parts: &parts,
        layout: &lay,
        setup: &[],
        challenges: &chal,
        alpha,
        opening: &opening,
        payloads: &payloads,
    };
    let norm_pt = rng.fp2s(mu);
    let eta = rng.fp2();
    let norm = l.s_max.map(|_| (eta, norm_pt.as_slice()));
    let local = pcs_verify::local::local(&public, &eq_rows, &r2, norm);
    let (contracted, targets) = pcs_verify::contract::contract(&public, &eq_rows, &r2, norm);
    assert_eq!(local.value(), contracted, "the references agree");

    let mut b = Native::new(Tape::default());
    let mut w = Weigh::new(&mut b, &plan, alpha, &r2, &tau1, &rho);
    let ladder = pcs_verify::ring::powers(pow(alpha, l.stride()), l.family.dim);
    let at_alpha = pcs_verify::ring::powers(alpha, l.family.dim);
    let mut runs = [Fp2::ZERO; pcs_verify::local::RUNS];
    let mut target = Fp2::ZERO;
    for (g, ga) in lay.groups.iter().enumerate() {
        let c: Vec<(Fp2, Fp2)> = chal[ga.first..ga.first + ga.blocks]
            .iter()
            .map(|c| (c.eval(&at_alpha), c.eval(&ladder)))
            .collect();
        let open = &opens[g.min(opens.len() - 1)];
        for (run, v) in w.local_group(&mut b, g, &c, open) {
            runs[run as usize] += v;
        }
        let slices = &payloads[ga.slices.clone()];
        let slices: Vec<Vec<Fp2>> = slices
            .iter()
            .map(|p| p.iter().map(|&x| Fp2::from(x)).collect())
            .collect();
        target += w.targets_group(&mut b, g, &slices, open);
    }
    let trace = match l.method {
        Method::Trace => Some(&opens[0]),
        Method::Pack => None,
    };
    for (run, v) in w.local_shared(&mut b, trace, norm) {
        runs[run as usize] += v;
    }
    assert_eq!(
        runs, local.runs,
        "fold {h}: m_local run family by run family"
    );
    let openings: Vec<Vec<Fp2>> = payloads[lay.slices.len()..]
        .iter()
        .map(|p| p.iter().map(|&x| Fp2::from(x)).collect())
        .collect();
    target += w.targets_opening(&mut b, &openings);
    let want = targets
        .iter()
        .zip(&eq_rows)
        .fold(Fp2::ZERO, |a, (&y, &e)| a + y * e);
    assert_eq!(target, want, "fold {h}: the targets");

    let mut uses = Vec::new();
    for g in 0..lay.groups.len() {
        uses.extend(w.weights_group(&mut b, g));
    }
    uses.extend(w.weights_shared(&mut b));
    let mut native_uses = Vec::new();
    pcs_verify::setup::weights(&public, &eq_rows, &r2, &rho, &mut |u, v| {
        native_uses.push((u, v))
    });
    // `weights` hands every group's `A` before any `B`; a group's call
    // makes its `A` and its slices' `B` together.
    assert_eq!(uses.len(), native_uses.len(), "fold {h}: ω̃(ρ)'s uses");
    for (u, v) in &native_uses {
        let got = uses.iter().find(|(x, _)| x == u).map(|&(_, y)| y);
        assert_eq!(got, Some(*v), "fold {h}: ω̃(ρ)'s use {u:?}");
    }

    let (r_virt, gamma, zeta) = (rng.fp2s(mu), rng.fp2(), rng.fp2());
    let zeta = if l.compress { zeta } else { Fp2::ZERO };
    let k = kappa(&mut b, &lay, &r_virt, &r2, gamma, zeta);
    assert_eq!(
        k,
        pcs_verify::contract::kappa(&lay, &r_virt, &r2, gamma, zeta),
        "fold {h}: κ̃"
    );
}

fn pow(x: Fp2, n: usize) -> Fp2 {
    (0..n).fold(Fp2::ONE, |a, _| a * x)
}

fn open_of(pg: &PackGroup) -> Open<Fp2> {
    Open::Pack {
        r_pack: pg.r_pack.clone(),
        r_tail: pg.r_tail.clone(),
        r_pos: pg.r_pos.clone(),
        r_blk: pg.claims[0].r_blk.clone(),
        claims: pg.claims.iter().map(|c| (c.weight, c.value)).collect(),
    }
}

#[test]
fn the_terms_are_local_contract_and_weights_at_random_inputs() {
    let mut rng = Rng(5);
    for batch in [&ONE[..], &FIVE[..], &THREE[..]] {
        let shapes: Vec<Shape> = batch
            .iter()
            .map(|&(n, c)| Shape {
                num_vars: n,
                columns: c.to_vec(),
            })
            .collect();
        for grouping in BOTH {
            let s = Schedule::new(&shapes, grouping).expect("a table plans it");
            for h in 0..s.folds() {
                check_terms(&s, h, &mut rng);
            }
        }
    }
}

// -- O1, the chains and the carry ---------------------------------------------------

/// `o1` is O1, the first of `batch_transcript`'s messages: after it, each
/// position's O2 as `SHARD_END` absorbs it, `SHARD_DIGEST` of its shard's
/// digest, leaves `batch_transcript`'s transcript of `[a, end)`, which takes
/// a digest for every position of the range.
#[test]
fn o1_is_the_batch_transcripts_first_message() {
    let mut rng = Rng(9);
    let digest = rng.fp2();
    let (a, end) = (17u32, 60u32);
    let digests: Vec<[Fp; RATE]> = (a..end)
        .map(|_| core::array::from_fn(|_| rng.fp()))
        .collect();
    let mut t = verifier_core::batch_transcript(digest, a, end, &digests);
    let want = t.challenge(constants::transcript_tags::PCS_CHALLENGE);
    let mut b = Native::new(Tape::default());
    let mut sp = b.fresh();
    let (va, vb) = (b.base(a.into()), b.base(end.into()));
    o1(&mut b, &mut sp, digest, va, vb);
    for d in &digests {
        let lanes = d.map(Fp2::from);
        b.append_scalars(&mut sp, constants::transcript_tags::SHARD_DIGEST, &lanes);
    }
    let got = b.challenge(&mut sp, constants::transcript_tags::PCS_CHALLENGE);
    assert_eq!(got, want);
}

#[test]
fn a_chain_and_a_link_are_their_native_forms() {
    let mut rng = Rng(11);
    let mut b = Native::new(Tape::default());
    for n in [0, 1, 16, 40] {
        let lanes: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
        let values: Vec<Fp2> = lanes.iter().map(|&x| Fp2::from(x)).collect();
        assert_eq!(chain(&mut b, &values).map(|x| x.c0), chain_native(&lanes));
    }
    // Absorbed where they lie: the same seal, the lanes read or not.
    for n in [1, 16, 40] {
        let lanes: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
        let mut at = Native::new(Tape::default());
        at.tape_mut().advice = lanes
            .iter()
            .flat_map(|x| x.to_u64().to_le_bytes())
            .collect();
        let (read, sealed) = at
            .call("chain", ADVICE_ORIGIN, |b| {
                chain_at(b, Cursor(0).take(n), n, true)
            })
            .expect("a chain refuses nothing");
        let (none, bare) = at
            .call("chain", ADVICE_ORIGIN, |b| {
                chain_at(b, Cursor(0).take(n), n, false)
            })
            .expect("a chain refuses nothing");
        assert!(none.is_empty(), "a chain unread reads no value");
        assert_eq!(sealed.map(|x| x.c0), chain_native(&lanes), "{n} lanes");
        assert_eq!(bare, sealed, "{n} lanes");
        let values: Vec<Fp2> = lanes.iter().map(|&x| Fp2::from(x)).collect();
        assert_eq!(read, values, "{n} lanes");
    }
    let chi: [Fp; RATE] = core::array::from_fn(|_| rng.fp());
    let digests: [[Fp; RATE]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| rng.fp()));
    let (point, values) = (rng.fp2s(13), rng.fp2s(6));
    let kind = Kind {
        num_vars: 13,
        columns: [3, 1, 2],
    };
    let [m, w, st] = &digests;
    let want = claim_link_native(&chi, 42, &kind, [m, w, st], &point, &values);
    let read = Read {
        point: point.clone(),
        values: values.clone(),
        digests: (0..3).map(|k| (k, digests[k].map(Fp2::from))).collect(),
    };
    let s = b.base(42);
    let got = claim_link(&mut b, &chi.map(Fp2::from), s, &kind, &read);
    assert_eq!(got.map(|x| x.c0), want);
    // An absent group's digest is the empty commitment's.
    let kind = Kind {
        num_vars: 13,
        columns: [4, 0, 2],
    };
    let mut absent = digests;
    absent[1] = commitment_digest(COMMITMENT_TAGS[1], &Commitment(Vec::new()));
    let [m, w, st] = &absent;
    let want = claim_link_native(&chi, 42, &kind, [m, w, st], &point, &values);
    let read = Read {
        digests: [0, 2]
            .iter()
            .map(|&k| (k, digests[k].map(Fp2::from)))
            .collect(),
        ..read
    };
    let got = claim_link(&mut b, &chi.map(Fp2::from), s, &kind, &read);
    assert_eq!(got.map(|x| x.c0), want);
}

#[test]
fn a_fold_whose_input_is_not_its_predecessors_successor_is_refused() {
    let o = three();
    let shapes: Vec<Shape> = o.batch.shards.iter().map(|s| s.shape.clone()).collect();
    let s = Schedule::new(&shapes, Grouping::Shard).expect("a table plans it");
    let plan = Plan::new(s, 1);
    let (count, len) = plan.inputs(0)[0];
    let input = vec![0u8; 8 * count * len];
    let mut b = Native::new(Tape::new(input));
    let vars = plan.level().input_len.trailing_zeros() as usize;
    let fail = b
        .call("FOLD(1)", constants::guest_memory::ADVICE_ORIGIN, |b| {
            let prev = Passed {
                point: vec![Fp2::ONE; vars],
                value: Fp2::ONE,
                successor: Successor::Chain([Fp2::ONE; RATE]),
            };
            let mut sp = b.fresh();
            fold(b, &plan, &mut sp, &prev, &mut Cursor(0));
        })
        .expect_err("the carry is refused");
    assert_eq!(fail.class, CARRY);
}

#[test]
fn a_kind_is_its_shape_and_its_groups() {
    let k = Kind {
        num_vars: 13,
        columns: [3, 0, 2],
    };
    assert_eq!(k.shape().columns, vec![3, 2]);
    assert_eq!(k.present(), vec![0, 2]);
}

#[test]
fn root_enters_a_batch_at_its_end_with_no_walk_pending() {
    let mut b = Native::new(Tape::default());
    let mut sp = b.fresh();
    let digest = Fp2::from(Fp::from_u64(3));
    let (a, end) = (b.base(5), b.base(9));
    o1(&mut b, &mut sp, digest, a, end);
    let saved = b.save(sp);
    let mut sponge = [Fp2::ZERO; 17];
    sponge[0] = Fp2::from(Fp::from_u64(saved.absorbed.into()));
    sponge[1..].copy_from_slice(&saved.lanes);
    let at = saved.absorbed;
    let batch = BatchBlob {
        stage: Fp2::from(Fp::from_u64(stage::SHARDS)),
        a: Fp2::from(Fp::from_u64(5)),
        b: Fp2::from(Fp::from_u64(9)),
        s: Fp2::from(Fp::from_u64(9)),
        identity: [Fp2::ZERO; RATE],
        glob: [Fp2::ZERO; 6],
        chain_a: [Fp2::ZERO; RATE],
        chain: [Fp2::ZERO; RATE],
        products: [Fp2::ONE; 2],
        claims: [Fp2::ZERO; RATE],
        totals: [Fp2::ZERO; recursion::programs::opening::generic::RUNNING_LANES],
        strings: [[Fp2::ZERO; 1 + RATE]; 2],
        pending: [Fp2::ZERO; RATE],
        sponge,
    };
    let mut enter = |batch: BatchBlob<Fp2>, at: u8| {
        b.call("ROOT", constants::guest_memory::ADVICE_ORIGIN, |b| {
            root_entry(b, &batch, at);
        })
    };
    assert_eq!(enter(batch, at), Ok(()));
    let order = VerifyError::Malformed("a program out of its order");
    let before_its_end = BatchBlob {
        s: Fp2::from(Fp::from_u64(8)),
        ..batch
    };
    assert_eq!(enter(before_its_end, at).map_err(|f| f.class), Err(order));
    let mut walking = batch;
    walking.pending[3] = Fp2::ONE;
    assert_eq!(enter(walking, at).map_err(|f| f.class), Err(order));
    assert_eq!(enter(batch, (at + 2) % 8).map_err(|f| f.class), Err(order));
}

// -- the shared B profile -------------------------------------------------------------

/// **`PROFILE`'s profile is every group's own** (`docs/spec/recursion.md`
/// §6.4 item 3): at every root of the three batches under both groupings, at
/// random `α`, `r₂`, `τ₁` and `ρ`, each group's uses of `ω̃(ρ)` read from the
/// root's one profile are the ones it computes alone, use by use; and the
/// profile is as long as the longest group's view.
#[test]
fn the_shared_profile_gives_every_group_its_own_uses() {
    let mut rng = Rng(23);
    for batch in [&ONE[..], &FIVE[..], &THREE[..]] {
        let shapes: Vec<Shape> = batch
            .iter()
            .map(|&(n, c)| Shape {
                num_vars: n,
                columns: c.to_vec(),
            })
            .collect();
        for grouping in BOTH {
            let s = Schedule::new(&shapes, grouping).expect("a table plans it");
            let plan = Plan::new(s.clone(), 0);
            let (mu, t) = (plan.mu(), plan.tau1());
            let alpha = rng.fp2();
            let r2 = rng.fp2s(mu);
            let tau1 = rng.fp2s(t);
            let rho = rng.fp2s(pcs_verify::SETUP_VARS);
            let mut b = Native::new(Tape::default());
            let n = profile_len(&plan);
            let f = profile(&mut b, &plan, &rho, &r2, n);
            assert_eq!(f.len(), n);
            let mut w = Weigh::new(&mut b, &plan, alpha, &r2, &tau1, &rho);
            for g in 0..s.groups.len() {
                let own = w.weights_group(&mut b, g);
                let shared = w.weights_group_with(&mut b, g, Some(&f));
                assert_eq!(shared, own, "{grouping:?}, group {g}: ω̃(ρ)'s uses");
            }
        }
    }
}

/// **The folds with `PROFILE` are the whole folds**: on every honest batch
/// under both groupings the same claims, pass, transcript and consumer
/// chain; and every fold message altered, and every input of a shard, is
/// refused with the class the whole folds refuse it with.
#[test]
fn the_folds_with_the_shared_profile_are_the_whole_folds() {
    for o in [one(), five(), three()] {
        for (grouping, proof) in BOTH.iter().zip(&o.proofs) {
            let sh = shards(&o.batch);
            let kinds = o.kinds(&sh);
            let whole = run_whole(&kinds, &sh, *grouping, proof, 0, fresh()).expect("accepted");
            let shared = run(&kinds, &sh, *grouping, proof, 0, fresh()).expect("accepted");
            assert_eq!(shared.claims, whole.claims, "{grouping:?}");
            assert_eq!(shared.last, whole.last, "{grouping:?}");
            assert_eq!(shared.sponge, whole.sponge, "{grouping:?}");
            assert_eq!(shared.chain, whole.chain, "{grouping:?}");
            assert_eq!(shared.calls.len(), whole.calls.len() + 1, "one PROFILE");
        }
    }
    for o in [one(), five(), three()] {
        for (grouping, proof) in BOTH.iter().zip(&o.proofs) {
            let sh = shards(&o.batch);
            let kinds = o.kinds(&sh);
            let shapes: Vec<Shape> = o.batch.shards.iter().map(|s| s.shape.clone()).collect();
            let s = Schedule::new(&shapes, *grouping).expect("a table plans it");
            for (name, alter) in alterations(proof, &s) {
                let mut p = proof.clone();
                alter(&mut p);
                let whole = run_whole(&kinds, &sh, *grouping, &p, 0, fresh()).err();
                let shared = run(&kinds, &sh, *grouping, &p, 0, fresh()).err();
                assert!(whole.is_some(), "{grouping:?}, {name}: the whole refuses");
                assert_eq!(
                    shared.as_ref().map(Refusal::class),
                    whole.as_ref().map(Refusal::class),
                    "{grouping:?}, {name}"
                );
            }
            for i in 0..sh.len() {
                let mut values = sh[i].values.to_vec();
                bump(values.last_mut().expect("a value"));
                let mut altered = sh.clone();
                altered[i] = Shard {
                    commitments: sh[i].commitments.clone(),
                    point: sh[i].point,
                    values: &values,
                };
                let whole = run_whole(&kinds, &altered, *grouping, proof, 0, fresh()).err();
                let shared = run(&kinds, &altered, *grouping, proof, 0, fresh()).err();
                assert!(
                    whole.is_some(),
                    "{grouping:?}, shard {i}: the whole refuses"
                );
                assert_eq!(
                    shared.as_ref().map(Refusal::class),
                    whole.as_ref().map(Refusal::class),
                    "{grouping:?}, shard {i}"
                );
            }
        }
    }
}
