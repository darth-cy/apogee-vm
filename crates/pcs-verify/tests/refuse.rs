//! The opening batch's refusals (`docs/spec/pcs.md` §7.2): each in the
//! spec's order, every one over every shard and before any message is read.
//! Each case breaks one rule and none before it, and as many after it as it
//! can, so the first refusal must win.

use field::{Fp, Fp2};
use pcs_verify::proof::{Fold, Proof, Scan};
use pcs_verify::{setup_need, verify_grouped, Commitment, Grouping, Schedule, Shape, Shard};
use transcript::Transcript;

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

fn shape(num_vars: u32, columns: &[usize]) -> Shape {
    Shape {
        num_vars,
        columns: columns.to_vec(),
    }
}

/// A commitment of `columns` of `s`'s columns: the right slice count and
/// payload length, every lane zero.
fn fitting(s: &Shape, columns: usize) -> Commitment {
    let (n, len) = s.commitment_shape(columns);
    Commitment(vec![vec![Fp::ZERO; len]; n])
}

/// A fold of no message.
fn empty() -> Fold {
    Fold {
        tensor: None,
        opening: Vec::new(),
        nonce: 0,
        successor: Vec::new(),
        digest: None,
        norm: None,
        range: Vec::new(),
        fused: Vec::new(),
        value: Fp2::ZERO,
        setup: Scan::default(),
    }
}

fn point(n: usize) -> Vec<Fp2> {
    (0..n)
        .map(|i| Fp2::from(Fp::from_u64(i as u64 + 2)))
        .collect()
}

/// A shard's parts, owned: its commitments with their column counts, its
/// point and its values.
type Owned = (Vec<(Commitment, usize)>, Vec<Fp2>, Vec<Fp2>);

/// One case: its shards and the refusal it must meet.
struct Case {
    name: &'static str,
    shards: Vec<Owned>,
    want: &'static str,
}

impl Case {
    fn shards(&self) -> Vec<Shard<'_>> {
        self.shards
            .iter()
            .map(|(commitments, point, values)| Shard {
                commitments: commitments.iter().map(|(c, n)| (c, *n)).collect(),
                point,
                values,
            })
            .collect()
    }
}

/// A well-formed shard of shape `s`: fitting commitments, one value a column.
fn good(s: &Shape) -> Owned {
    let commitments = s.columns.iter().map(|&c| (fitting(s, c), c)).collect();
    let values = vec![Fp2::ONE; s.columns.iter().sum()];
    (commitments, point(s.num_vars as usize), values)
}

/// Run `case` under `grouping` with `setup` and `proof`, in a transcript that
/// has absorbed nothing; the refusal, and whether the transcript is untouched.
fn run(
    case: &Case,
    grouping: Grouping,
    setup: &[Fp],
    proof: &Proof,
) -> (Result<(), &'static str>, bool) {
    let mut t = Transcript::new();
    let got = verify_grouped(&mut t, setup, &case.shards(), grouping, proof).map(drop);
    let untouched = t.event_log().is_empty() && t.snapshot() == Transcript::new().snapshot();
    (got, untouched)
}

#[test]
fn every_refusal_comes_in_order_before_any_message() {
    let a = shape(12, &[4, 2]);
    let b = shape(13, &[3]);
    let unfit = Commitment(Vec::new());
    let cases = [
        Case {
            name: "no shard",
            shards: vec![],
            want: "an opening batch has no shard",
        },
        Case {
            name: "a point of 11 variables, in the second shard",
            shards: vec![
                good(&a),
                (vec![(unfit.clone(), 0)], point(11), vec![Fp2::ONE]),
            ],
            want: "a shard's point has fewer than 12 variables",
        },
        Case {
            name: "a column group of no column",
            shards: vec![
                good(&a),
                (
                    vec![(fitting(&b, 3), 3), (unfit.clone(), 0)],
                    point(13),
                    vec![],
                ),
            ],
            want: "a column group has no column",
        },
        Case {
            name: "a value short",
            shards: vec![good(&b), {
                let (c, p, mut v) = good(&a);
                v.pop();
                (
                    c.into_iter().map(|(_, n)| (unfit.clone(), n)).collect(),
                    p,
                    v,
                )
            }],
            want: "a shard has not one value per column",
        },
        Case {
            name: "a value over",
            shards: vec![{
                let (c, p, mut v) = good(&a);
                v.push(Fp2::ONE);
                (c, p, v)
            }],
            want: "a shard has not one value per column",
        },
        Case {
            name: "a commitment a slice short",
            shards: vec![good(&a), {
                let (mut c, p, v) = good(&b);
                c[0].0 .0.pop();
                (c, p, v)
            }],
            want: "a commitment is not of its root level's shape",
        },
        Case {
            name: "a commitment's payload a lane long",
            shards: vec![{
                let (mut c, p, v) = good(&a);
                c[1].0 .0[0].push(Fp::ZERO);
                (c, p, v)
            }],
            want: "a commitment is not of its root level's shape",
        },
        Case {
            name: "a shape with no root level fits no commitment",
            shards: vec![(vec![(unfit.clone(), 1)], point(64), vec![Fp2::ONE])],
            want: "a commitment is not of its root level's shape",
        },
        Case {
            name: "a shard of no column group",
            shards: vec![good(&a), (vec![], point(12), vec![])],
            want: "no table plans the batch",
        },
    ];
    for case in &cases {
        for g in GROUPINGS {
            let (got, untouched) = run(case, g, &[], &Proof::default());
            assert_eq!(got, Err(case.want), "{}, {g:?}", case.name);
            assert!(
                untouched,
                "{}, {g:?}: refused before any message",
                case.name
            );
        }
    }
}

/// A batch each shard of which plans alone, and 16 of which plan together,
/// but 32 of which have a root successor past every table row: refused as
/// unplanned once its commitments fit, never a panic. A shard's aligned root
/// successor is about `2^31.2` entries (R10), so 16 have the class `2^36`,
/// whose terminal's Euclidean instance has a row (`⌈log₂ η²⌉ = 66`), and 32
/// the class `2^37`, whose has none (67).
#[test]
fn a_batch_no_table_plans_is_refused_after_its_commitments() {
    let big = shape(28, &[128]);
    let one = good(&big);
    for g in GROUPINGS {
        assert!(Schedule::new(&vec![big.clone(); 16], g).is_some(), "{g:?}");
        assert!(Schedule::new(&vec![big.clone(); 32], g).is_none(), "{g:?}");
    }
    let case = Case {
        name: "32 shards of 2^28 rows by 128 columns",
        shards: vec![one; 32],
        want: "no table plans the batch",
    };
    for g in GROUPINGS {
        let (got, untouched) = run(&case, g, &[], &Proof::default());
        assert_eq!(got, Err(case.want), "{g:?}");
        assert!(untouched, "{g:?}");
    }
}

/// A planned batch is held to its fold count, then to its setup, and only
/// then reads its first fold, whose first check, the opening payload count,
/// still precedes its first message.
#[test]
fn a_planned_batch_is_held_to_its_folds_then_its_setup() {
    let shapes = [shape(12, &[4, 2]), shape(13, &[3]), shape(14, &[1, 1, 1])];
    let case = |want| Case {
        name: "three shards, every commitment fitting",
        shards: shapes.iter().map(good).collect(),
        want,
    };
    for g in GROUPINGS {
        let s = Schedule::new(&shapes, g).expect("a table plans it");
        let need = setup_need(&s);
        let folds = |n: usize| Proof {
            folds: vec![empty(); n],
            ..Proof::default()
        };
        let wrong = case("the proof has the wrong folds");
        for n in [0, s.folds() - 1, s.folds() + 1] {
            let (got, untouched) = run(&wrong, g, &vec![Fp::ZERO; need], &folds(n));
            assert_eq!(got, Err(wrong.want), "{n} folds, {g:?}");
            assert!(untouched, "{g:?}");
        }
        let short = case("the setup is too short for the batch");
        for len in [0, need - 1] {
            let (got, untouched) = run(&short, g, &vec![Fp::ZERO; len], &folds(s.folds()));
            assert_eq!(got, Err(short.want), "setup {len}, {g:?}");
            assert!(untouched, "{g:?}");
        }
        let past = case("the opening has the wrong slices");
        let (got, untouched) = run(&past, g, &vec![Fp::ZERO; need], &folds(s.folds()));
        assert_eq!(got, Err(past.want), "{g:?}");
        assert!(untouched, "{g:?}");
    }
}
