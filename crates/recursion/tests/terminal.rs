//! An opening's terminal and the merges as the node runs them
//! (`docs/spec/recursion.md` §4.3 item 3, §4.5, §6.6 check 1), held to
//! `pcs_verify::verify`'s terminal and `setup::merge`:
//!
//! - after the folds of the pcs tests' synthetic batches — one shard and
//!   several, under both groupings, and a tail of every fold kind —
//!   `TERMINAL` returns `verify`'s claim, which holds of the setup, the
//!   response in the node's lanes or Rice-coded;
//! - every terminal and merge message altered is refused with `verify`'s
//!   class and message, a count or a length by the plan; images not the last
//!   fold's successor are refused as `CARRY`;
//! - on B7's synthetic terminals (m 1 to 8, n_A 1 to 5, 2 and 4 blocks) the
//!   terminal returns `verify::terminal`'s claim, the prover's, and every
//!   lane `unpack_lanes` refuses is refused with its message;
//! - `MERGE` of two true claims is a true claim, its native counterpart's,
//!   at the real 22 variables and the small analogue's 6; of a false claim
//!   and a true one, refused at its close, or with `s*` fitted a false claim;
//!   every message, both claims and their order are bound;
//! - (160)'s embedded sum, the trace weights and `ω̃_T` are
//!   `ring::embed_eval`'s, `ring::trace_weights`' and
//!   `verify::terminal_weight_at`'s at random inputs;
//! - `TERMINAL` as the node runs it, its response a walk of its own
//!   (`docs/spec/recursion.md` §6.4 item 2), gives the whole terminal's
//!   claims and refuses what it refuses with its class, on every batch, every
//!   alteration and every synthetic terminal.

#[path = "../../pcs/tests/common/mod.rs"]
mod batches;

use std::sync::OnceLock;

use batches::{batch, open, shards, Batch, BOTH, FIVE};
use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs_verify::params::{euclid_cap, Grouping, Terminal as Params, FAMILY_64};
use pcs_verify::proof::{Merge, Profile, Proof, Response, Terminal};
use pcs_verify::ring::{embed_eval, fp, powers};
use pcs_verify::setup::{merge_target, merged_weight};
use pcs_verify::verify::{
    absorb_round, interpolate, isqrt, recode, round_values, terminal_weight_at,
};
use pcs_verify::SETUP_VARS;
use pcs_verify::{check_claim, setup_eval, verify_grouped, Schedule, SetupClaim, Shape, Shard};
use poly::eq_table;
use recursion::programs::open::run::Refusal;
use recursion::programs::opening::run::{fresh, kinds_of, Folded};
use recursion::programs::opening::{Kind, Passed, Successor, CARRY};
use recursion::programs::terminal::run::{
    fields, merge_pair, merge_pair_native, merge_transcript, opening, opening_whole, run,
    run_whole, terminal, terminal_whole, Ended,
};
use recursion::programs::terminal::{embedded, trace_weights, weight_at, Term, MERGE};
use recursion::{Builder, Native, Saved, Tape};
use transcript::Transcript;
use verifier_core::VerifyError;

fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

fn bump(x: &mut Fp2) {
    *x += Fp2::ONE;
}

fn bump_lane(x: &mut Fp) {
    *x += Fp::ONE;
}

/// The setup claim does not hold.
const FALSE: Result<(), &str> = Err("the setup claim does not hold");

// -- the batches --------------------------------------------------------------------

/// Three shards, as `tests/opening.rs`': a tail of every fold kind.
const THREE: [(u32, &[usize]); 3] = [(12, &[150, 100]), (13, &[3, 1, 2]), (13, &[3, 1, 2])];

/// One shard of two column groups.
const ONE: [(u32, &[usize]); 1] = [(12, &[3, 2])];

/// Each batch's shards' groups, `0` (`M`), `1` (`W`), `2` (`S`), in layout
/// order, which a circuit's committed layout fixes and the synthetic shards
/// name none for: `FIVE`'s as `crates/pcs/tests/common` describes them.
const ONE_GROUPS: [&[usize]; 1] = [&[0, 1]];
const FIVE_GROUPS: [&[usize]; 5] = [&[0, 1, 2], &[0, 2], &[0, 1], &[0, 1, 2], &[0, 2]];
const THREE_GROUPS: [&[usize]; 3] = [&[0, 1], &[0, 1, 2], &[0, 1, 2]];

/// A batch and its opening under each grouping of [`BOTH`]: as the prover
/// sends it, Rice-coded, and in the node profile, its response in lanes.
struct Opened {
    batch: Batch,
    groups: &'static [&'static [usize]],
    rice: [Proof; 2],
    lanes: [Proof; 2],
}

impl Opened {
    fn new(
        seed: u64,
        shapes: &[(u32, &[usize])],
        groups: &'static [&'static [usize]],
        keys: &[(usize, usize)],
    ) -> Opened {
        let batch = batch(seed, shapes, keys);
        let rice = BOTH.map(|g| open(&batch, g));
        let lanes = core::array::from_fn(|i| {
            let mut p = rice[i].clone();
            let tm = schedule(&batch, BOTH[i]).terminal;
            p.terminal.response =
                recode(&tm, &p.terminal.response, Profile::Node).expect("an honest response");
            p
        });
        Opened {
            batch,
            groups,
            rice,
            lanes,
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

fn schedule(b: &Batch, grouping: Grouping) -> Schedule {
    let shapes: Vec<Shape> = b.shards.iter().map(|s| s.shape.clone()).collect();
    Schedule::new(&shapes, grouping).expect("a table plans it")
}

/// The node's opening of `proof` over `b`'s shards, from a fresh transcript:
/// the folds, then `TERMINAL`.
fn node(o: &Opened, grouping: Grouping, proof: &Proof) -> Result<(Folded, Ended), Refusal> {
    let sh = shards(&o.batch);
    opening(&o.kinds(&sh), &sh, grouping, proof, 0, fresh())
}

/// `verify_grouped`'s answer, in a fresh transcript.
fn native(b: &Batch, grouping: Grouping, proof: &Proof) -> Result<SetupClaim, VerifyError> {
    verify_grouped(&mut Transcript::new(), &shards(b), grouping, proof)
        .map_err(VerifyError::Opening)
}

/// The lanes of a node-profile response.
fn lanes_mut(p: &mut Proof) -> &mut Vec<Fp> {
    match &mut p.terminal.response {
        Response::Lanes(lanes) => lanes,
        Response::Rice(_) => panic!("a response in the node profile"),
    }
}

#[test]
fn terminal_returns_verifys_claim_on_every_honest_batch() {
    for o in [one(), five(), three()] {
        for (i, grouping) in BOTH.iter().enumerate() {
            for proof in [&o.lanes[i], &o.rice[i]] {
                let want = native(&o.batch, *grouping, proof).expect("verify accepts it");
                let (folded, ended) =
                    node(o, *grouping, proof).unwrap_or_else(|r| panic!("{grouping:?}: {r:?}"));
                assert_eq!(ended.claim, want, "{grouping:?}: the merge's claim");
                assert_eq!(check_claim(&o.batch.setup.0, &ended.claim), Ok(()));
                assert_eq!(
                    check_claim(&o.batch.setup.0, &ended.terminal),
                    Ok(()),
                    "{grouping:?}: the terminal's scan's claim is true"
                );
                assert_eq!(
                    folded.claims.len(),
                    schedule(&o.batch, *grouping).folds(),
                    "the merge takes a claim a fold, then the terminal's"
                );
            }
        }
    }
}

/// An alteration of a proof.
type Change = Box<dyn Fn(&mut Proof)>;

/// Every message of the terminal and of the proof's merge altered:
/// `(name, alteration)`. The response's lanes are the node profile's.
fn alterations(term: &Term, proof: &Proof) -> Vec<(String, Change)> {
    let t = &proof.terminal;
    let (n_a, d) = (term.tm.n_a, term.tm.d_a);
    let (w, k, count) = term.lanes();
    let top = isqrt(term.tm.s_max) as u64;
    let mask = (1u64 << w) - 1;
    let tensor_rounds = t.tensor.rounds.len();
    let blocks = t.partials.len();
    let mut out: Vec<(String, Change)> = Vec::new();
    let mut add = |name: &str, a: Change| out.push((name.to_string(), a));
    add(
        "a tensor partial",
        Box::new(|p| bump(&mut p.terminal.tensor.partials[0])),
    );
    add(
        "the other tensor partial",
        Box::new(|p| bump(&mut p.terminal.tensor.partials[1])),
    );
    add(
        "a tensor round",
        Box::new(|p| bump(&mut p.terminal.tensor.rounds[0][0])),
    );
    add(
        "the last tensor round",
        Box::new(move |p| bump(&mut p.terminal.tensor.rounds[tensor_rounds - 1][1])),
    );
    add(
        "a partial",
        Box::new(|p| bump_lane(&mut p.terminal.partials[0][0])),
    );
    add(
        "the last partial's last lane",
        Box::new(move |p| bump_lane(&mut p.terminal.partials[blocks - 1][d - 1])),
    );
    add("the nonce", Box::new(|p| p.terminal.nonce += 1));
    add("a nonce out of range", Box::new(|p| p.terminal.nonce = 256));
    add(
        "a lane within its fields",
        Box::new(|p| {
            let lane = &mut lanes_mut(p)[1];
            *lane = Fp::from_u64(lane.to_u64() ^ 2);
        }),
    );
    add(
        "a lane past its fields",
        Box::new(|p| lanes_mut(p)[0] = Fp::from_u64(1 << 63)),
    );
    add(
        "a field above 2Z",
        Box::new(move |p| {
            let lane = &mut lanes_mut(p)[0];
            *lane = Fp::from_u64((lane.to_u64() & !mask) | (2 * top + 1));
        }),
    );
    let used = term.coefficients() - (count - 1) * k;
    if used < k {
        add(
            "a nonzero tail",
            Box::new(move |p| {
                let lane = &mut lanes_mut(p)[count - 1];
                *lane = Fp::from_u64(lane.to_u64() | 1 << (w as usize * used));
            }),
        );
    }
    add(
        "a quotient",
        Box::new(|p| bump_lane(&mut p.terminal.quotients[0][0])),
    );
    add(
        "r_e's last coefficient",
        Box::new(move |p| bump_lane(&mut p.terminal.quotients[n_a][d - 2])),
    );
    add("σ_T", Box::new(|p| bump(&mut p.terminal.setup.sigma)));
    add(
        "a scan round",
        Box::new(|p| bump(&mut p.terminal.setup.rounds[0][0])),
    );
    add(
        "the last scan round",
        Box::new(|p| bump(&mut p.terminal.setup.rounds[SETUP_VARS - 1][1])),
    );
    add("s_T", Box::new(|p| bump(&mut p.terminal.setup.s)));
    add(
        "a merge round",
        Box::new(|p| bump(&mut p.terminal.merge.rounds[0][0])),
    );
    add(
        "the last merge round",
        Box::new(|p| bump(&mut p.terminal.merge.rounds[SETUP_VARS - 1][1])),
    );
    add("s*", Box::new(|p| bump(&mut p.terminal.merge.s)));
    out
}

/// Each of the terminal's messages of the wrong count or length:
/// `(name, alteration)`, every one `verify` refuses before it reads it.
fn misshapen() -> Vec<(&'static str, Change)> {
    vec![
        (
            "a tensor round dropped",
            Box::new(|p| {
                p.terminal.tensor.rounds.pop();
            }),
        ),
        (
            "a tensor round of another degree",
            Box::new(|p| p.terminal.tensor.rounds[0].push(Fp2::ZERO)),
        ),
        (
            "a partial dropped",
            Box::new(|p| {
                p.terminal.partials.pop();
            }),
        ),
        (
            "a partial short",
            Box::new(|p| {
                p.terminal.partials[0].pop();
            }),
        ),
        (
            "a lane dropped",
            Box::new(|p| {
                lanes_mut(p).pop();
            }),
        ),
        ("a lane too many", Box::new(|p| lanes_mut(p).push(Fp::ZERO))),
        (
            "a quotient too many",
            Box::new(|p| p.terminal.quotients.push(vec![Fp::ZERO; 63])),
        ),
        (
            "a quotient long",
            Box::new(|p| p.terminal.quotients[1].push(Fp::ZERO)),
        ),
        (
            "a scan round dropped",
            Box::new(|p| {
                p.terminal.setup.rounds.pop();
            }),
        ),
        (
            "a scan round of another degree",
            Box::new(|p| {
                p.terminal.setup.rounds[4].pop();
            }),
        ),
        (
            "a merge round dropped",
            Box::new(|p| {
                p.terminal.merge.rounds.pop();
            }),
        ),
        (
            "a merge round too many",
            Box::new(|p| p.terminal.merge.rounds.push(vec![Fp2::ZERO; 2])),
        ),
        (
            "a merge round of another degree",
            Box::new(|p| p.terminal.merge.rounds[3].push(Fp2::ZERO)),
        ),
    ]
}

/// The node's `TERMINAL` of `proof` after the honest folds `folded`.
fn after_folds(s: &Schedule, folded: &Folded, proof: &Proof) -> Result<Ended, Refusal> {
    let images = &proof.folds.last().expect("a fold").successor;
    run(s, folded, images, &proof.terminal)
}

#[test]
fn every_terminal_message_altered_is_refused_as_natively() {
    for o in [one(), three()] {
        for (i, grouping) in BOTH.iter().enumerate() {
            let proof = &o.lanes[i];
            let s = schedule(&o.batch, *grouping);
            let term = Term::new(&s);
            let (folded, _) = node(o, *grouping, proof).expect("accepted");
            for (name, alter) in alterations(&term, proof) {
                let mut p = proof.clone();
                alter(&mut p);
                let want = native(&o.batch, *grouping, &p)
                    .err()
                    .unwrap_or_else(|| panic!("{grouping:?}, {name}: verify accepts it"));
                let got = after_folds(&s, &folded, &p).err();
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
fn a_message_of_the_wrong_count_or_length_is_refused_by_the_plan() {
    let o = three();
    let proof = &o.lanes[0];
    let s = schedule(&o.batch, Grouping::Shard);
    let (folded, _) = node(o, Grouping::Shard, proof).expect("accepted");
    for (name, alter) in misshapen() {
        let mut p = proof.clone();
        alter(&mut p);
        let want = native(&o.batch, Grouping::Shard, &p)
            .err()
            .unwrap_or_else(|| panic!("{name}: verify accepts it"));
        match after_folds(&s, &folded, &p) {
            Err(Refusal::Plan(class)) => assert_eq!(class, want, "{name}"),
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// The plan reads a Rice-coded response as the lanes it encodes, and refuses
/// a code `verify` refuses with its message.
#[test]
fn a_rice_code_is_read_as_its_lanes() {
    let o = one();
    let rice = &o.rice[0];
    let s = schedule(&o.batch, Grouping::Shard);
    let (folded, ended) = node(o, Grouping::Shard, rice).expect("accepted");
    let (_, lanes) = node(o, Grouping::Shard, &o.lanes[0]).expect("accepted");
    assert_eq!(ended, lanes, "one proof in two encodings");
    let mut p = rice.clone();
    match &mut p.terminal.response {
        Response::Rice(code) => code.push(0),
        Response::Lanes(_) => panic!("the prover's response is Rice-coded"),
    }
    let want = native(&o.batch, Grouping::Shard, &p).expect_err("refused");
    assert_eq!(
        want,
        VerifyError::Opening("the response code has trailing bytes")
    );
    match after_folds(&s, &folded, &p) {
        Err(Refusal::Plan(class)) => assert_eq!(class, want),
        other => panic!("{other:?}"),
    }
}

/// The terminal reads the final fold's successor again, as its images: one
/// not the successor that fold absorbed, whose chain it passed on, is
/// refused (no native step reads them twice); and images of another shape
/// are refused by the plan, as `verify::terminal` refuses them.
#[test]
fn images_not_the_last_folds_successor_are_refused() {
    let o = three();
    let proof = &o.lanes[0];
    let s = schedule(&o.batch, Grouping::Shard);
    let (folded, _) = node(o, Grouping::Shard, proof).expect("accepted");
    let honest = &proof.folds.last().expect("a fold").successor;
    assert!(run(&s, &folded, honest, &proof.terminal).is_ok());
    for (i, j) in [(0, 0), (honest.len() - 1, 17)] {
        let mut images = honest.clone();
        bump_lane(&mut images[i][j]);
        match run(&s, &folded, &images, &proof.terminal) {
            Err(Refusal::Call(fail)) => assert_eq!(fail.class, CARRY, "image {i}, lane {j}"),
            other => panic!("image {i}, lane {j}: {other:?}"),
        }
    }
    let mut images = honest.clone();
    images.pop();
    assert_eq!(
        run(&s, &folded, &images, &proof.terminal),
        Err(Refusal::Plan(VerifyError::Opening(
            "the terminal's inner images have the wrong shape"
        )))
    );
}

// -- B7's synthetic terminals ---------------------------------------------------------

/// A synthetic terminal (`crates/pcs/tests/terminal.rs`'s): at `m`, `n_A` and
/// `blocks`, a setup prefix of the `A_term` view's size, a witness of digits
/// in `[−8, 8)`, a point, the claim `w̃(point)` on it and the inner images
/// the final fold sends; the prover's terminal, its response recoded to
/// lanes, and its claim. The transcript the terminal starts from absorbed
/// the images, as the final fold's has.
struct Case {
    term: Term,
    images: Vec<Vec<Fp>>,
    point: Vec<Fp2>,
    value: Fp2,
    setup: Vec<Fp>,
    proof: Terminal,
    claim: SetupClaim,
}

fn case(seed: u64, m: usize, n_a: usize, blocks: usize) -> Case {
    let mut rng = test_support::Rng::new(seed);
    let len = 64 * m * blocks;
    let tm = Params {
        d_a: 64,
        family: FAMILY_64,
        m,
        n_a,
        s_max: euclid_cap(FAMILY_64, len, 16),
    };
    let setup: Vec<Fp> = (0..n_a * m * 64)
        .map(|_| Fp::from_u64(rng.next_u64()))
        .collect();
    let w: Vec<i8> = (0..len).map(|_| (rng.next_u64() % 16) as i8 - 8).collect();
    let point: Vec<Fp2> = (0..len.trailing_zeros()).map(|_| fp2(&mut rng)).collect();
    let value = eq_table(&point)
        .iter()
        .zip(&w)
        .fold(Fp2::ZERO, |a, (&e, &x)| a + e * fp(x as i64));
    let images = pcs::terminal_images(&setup, &tm, &w);
    let (mut proof, claim) = pcs::terminal(&mut before(&images), &setup, &tm, &point, &images, &w);
    proof.response = recode(&tm, &proof.response, Profile::Node).expect("an honest response");
    Case {
        term: Term { tm, len, folds: 0 },
        images,
        point,
        value,
        setup,
        proof,
        claim,
    }
}

/// The transcript the terminal starts from: the final fold's, which drew its
/// root challenge and then absorbed every block's inner image (R6).
fn before(images: &[Vec<Fp>]) -> Transcript {
    let mut t = Transcript::new();
    t.append_ext(PCS_MESSAGE, &[Fp2::ONE]);
    let _ = t.challenge(PCS_CHALLENGE);
    for image in images {
        t.append_scalars(PCS_MESSAGE, image);
    }
    t
}

/// [`before`]'s sponge before the images and after them: what the final
/// fold passes the terminal (`opening::Successor::States`).
fn states(images: &[Vec<Fp>]) -> (Saved<Fp2>, Saved<Fp2>) {
    let mut b = Native::new(Tape::default());
    let mut sp = b.fresh();
    let one = b.one();
    b.append_ext(&mut sp, PCS_MESSAGE, &[one]);
    b.challenge(&mut sp, PCS_CHALLENGE);
    let start = b.save(sp);
    let mut sp = b.restore(&start);
    for image in images {
        let xs: Vec<Fp2> = image.iter().map(|&x| Fp2::from(x)).collect();
        b.append_scalars(&mut sp, PCS_MESSAGE, &xs);
    }
    (start, b.save(sp))
}

/// [`before`]'s sponge, as the batch blob carries it.
fn sponge(images: &[Vec<Fp>]) -> Saved<Fp2> {
    states(images).1
}

impl Case {
    /// `verify::terminal`'s answer on `p`.
    fn native(&self, p: &Terminal) -> Result<SetupClaim, VerifyError> {
        pcs_verify::verify::terminal(
            &mut before(&self.images),
            &self.term.tm,
            &self.point,
            self.value,
            self.term.len,
            &self.images,
            p,
        )
        .map_err(VerifyError::Opening)
    }

    /// The node's terminal on `p`, its response a walk of its own.
    fn node(&self, p: &Terminal) -> Result<SetupClaim, Refusal> {
        terminal(
            &self.term,
            &sponge(&self.images),
            &self.last(),
            &self.images,
            p,
        )
    }

    /// The whole terminal on `p`, its response with it.
    fn whole(&self, p: &Terminal) -> Result<SetupClaim, Refusal> {
        terminal_whole(
            &self.term,
            &sponge(&self.images),
            &self.last(),
            &self.images,
            p,
        )
    }

    fn last(&self) -> Passed<Fp2> {
        Passed {
            point: self.point.clone(),
            value: self.value,
            successor: {
                let (start, end) = states(&self.images);
                Successor::States(start.lanes, end.lanes)
            },
        }
    }

    fn lanes(&self) -> Vec<Fp> {
        match &self.proof.response {
            Response::Lanes(lanes) => lanes.clone(),
            Response::Rice(_) => panic!("recoded to lanes"),
        }
    }

    fn with_lanes(&self, lanes: Vec<Fp>) -> Terminal {
        let mut p = self.proof.clone();
        p.response = Response::Lanes(lanes);
        p
    }
}

#[test]
fn the_sponge_the_synthetic_terminal_starts_from_is_verifys() {
    let c = case(1, 1, 1, 2);
    let mut b = Native::new(Tape::default());
    let mut sp = b.restore(&sponge(&c.images));
    assert_eq!(
        b.challenge(&mut sp, PCS_CHALLENGE),
        before(&c.images).challenge(PCS_CHALLENGE)
    );
}

/// Honest terminals at m 1, 2, 4 and 8, `n_A` 1, 2, 3 and 5 and 2 or 4
/// blocks, as B7's: the node returns `verify::terminal`'s claim, the
/// prover's, which holds of the setup.
#[test]
fn on_synthetic_terminals_the_node_returns_the_provers_claim() {
    for (seed, m, n_a, blocks) in [
        (1, 1, 1, 2),
        (2, 2, 2, 2),
        (3, 4, 3, 4),
        (4, 1, 5, 4),
        (5, 8, 5, 2),
    ] {
        let c = case(seed, m, n_a, blocks);
        assert_eq!(c.native(&c.proof), Ok(c.claim), "m {m}, n_A {n_a}");
        assert_eq!(c.node(&c.proof), Ok(c.claim), "m {m}, n_A {n_a}");
        assert_eq!(setup_eval(&c.setup, &c.claim.rho), c.claim.s);
    }
}

/// Every lane `unpack_lanes` refuses — a lane at `2^63`, a field `2Z + 1`, a
/// nonzero field past the last coefficient, at each end of the lanes — and
/// a lane too few, each refused with its message, as `verify::terminal`
/// refuses it; a lane changed within its fields is refused as natively.
#[test]
fn every_lane_unpack_lanes_refuses_is_refused_with_its_message() {
    let c = case(9, 1, 2, 2);
    let (w, k, count) = c.term.lanes();
    let top = isqrt(c.term.tm.s_max) as u64;
    let mask = (1u64 << w) - 1;
    let used = c.term.coefficients() - (count - 1) * k;
    assert!(used < k, "the last lane has a tail: w {w}, k {k}");
    let honest = c.lanes();
    assert_eq!(fields(&c.term, &honest).len(), count * k);
    let field = |lane: Fp, f: u64| Fp::from_u64((lane.to_u64() & !mask) | f);
    let mut cases: Vec<(String, Vec<Fp>, Option<&str>)> = Vec::new();
    for at in [0, count - 1] {
        let mut bad = honest.clone();
        bad[at] = Fp::from_u64(1 << 63);
        cases.push((
            format!("lane {at} at 2^63"),
            bad,
            Some("a response lane has a bit past its fields"),
        ));
        let mut bad = honest.clone();
        bad[at] = field(bad[at], 2 * top + 1);
        cases.push((
            format!("lane {at}'s first field 2Z + 1"),
            bad,
            Some("a response field is above 2Z"),
        ));
    }
    let mut bad = honest.clone();
    bad[count - 1] = Fp::from_u64(bad[count - 1].to_u64() | 1 << (w as usize * used));
    cases.push((
        "a nonzero tail".into(),
        bad,
        Some("the last response lane's tail is not zero"),
    ));
    let mut bad = honest.clone();
    bad[1] = Fp::from_u64(bad[1].to_u64() ^ 1 << w);
    cases.push(("a lane changed within its fields".into(), bad, None));
    for (name, lanes, message) in cases {
        let p = c.with_lanes(lanes);
        let want = c.native(&p).expect_err("verify refuses it");
        if let Some(m) = message {
            assert_eq!(want, VerifyError::Opening(m), "{name}");
        }
        match c.node(&p) {
            Err(Refusal::Call(fail)) => assert_eq!(fail.class, want, "{name}"),
            other => panic!("{name}: {other:?}"),
        }
    }
    let mut short = honest.clone();
    short.pop();
    let p = c.with_lanes(short);
    let want = VerifyError::Opening("the response has the wrong lanes");
    assert_eq!(c.native(&p), Err(want));
    assert_eq!(c.node(&p), Err(Refusal::Plan(want)));
}

/// Every quotient coefficient, partial, image row, `σ_T`, a scan round and
/// `s_T` changed on a synthetic terminal: refused as `verify::terminal`
/// refuses it.
#[test]
fn every_synthetic_terminal_message_altered_is_refused_as_natively() {
    let c = case(6, 2, 3, 4);
    let mut edits: Vec<(String, Terminal)> = Vec::new();
    let mut edit = |name: String, f: &dyn Fn(&mut Terminal)| {
        let mut p = c.proof.clone();
        f(&mut p);
        edits.push((name, p));
    };
    for k in 0..c.proof.quotients.len() {
        for l in [0, 31, 62] {
            edit(format!("quotient {k}, coefficient {l}"), &|p| {
                bump_lane(&mut p.quotients[k][l])
            });
        }
    }
    for i in 0..c.proof.partials.len() {
        edit(format!("partial {i}"), &|p| {
            bump_lane(&mut p.partials[i][(17 * i) % 64])
        });
    }
    edit("σ_T".into(), &|p| bump(&mut p.setup.sigma));
    edit("a scan round".into(), &|p| bump(&mut p.setup.rounds[3][1]));
    edit("s_T".into(), &|p| bump(&mut p.setup.s));
    edit("a tensor partial".into(), &|p| {
        bump(&mut p.tensor.partials[1])
    });
    edit("a tensor round".into(), &|p| {
        bump(&mut p.tensor.rounds[2][0])
    });
    edit("the nonce".into(), &|p| p.nonce += 1);
    for (name, p) in &edits {
        let want = c
            .native(p)
            .err()
            .unwrap_or_else(|| panic!("{name}: accepted"));
        assert_eq!(
            c.node(p).err().as_ref().map(Refusal::class),
            Some(&want),
            "{name}"
        );
    }
}

// -- MERGE --------------------------------------------------------------------

/// `j` true claims of `N` variables on `prefix`, each at a random point.
fn true_claims<const N: usize>(
    rng: &mut test_support::Rng,
    prefix: &[Fp],
    j: usize,
) -> Vec<SetupClaim<N>> {
    (0..j)
        .map(|_| {
            let rho: [Fp2; N] = core::array::from_fn(|_| fp2(rng));
            SetupClaim {
                rho,
                s: setup_eval(prefix, &rho),
            }
        })
        .collect()
}

/// The prover's merge of `next` into `running` over `prefix`, honest over
/// the prefix whatever the claims say: `pcs::setup::merge` in
/// [`merge_transcript`].
fn prove_pair<const N: usize>(
    prefix: &[Fp],
    running: &SetupClaim<N>,
    next: &SetupClaim<N>,
) -> (Merge, SetupClaim<N>) {
    pcs::setup::merge(
        &mut merge_transcript(running, next),
        prefix,
        &[*running, *next],
    )
}

/// `p` with `s*` fitted to its close: the last round's value over
/// `W̃_ζ(ρ*)`, `ζ` and `ρ*` replayed in [`merge_transcript`]. `s*` is sent
/// after the last challenge, so the point is `p`'s.
fn fitted<const N: usize>(running: &SetupClaim<N>, next: &SetupClaim<N>, p: &Merge) -> Merge {
    let mut t = merge_transcript(running, next);
    let zeta = t.challenge(PCS_CHALLENGE);
    let rho: [Fp2; N] = core::array::from_fn(|j| absorb_round(&mut t, &p.rounds[j]));
    let claims = [*running, *next];
    let mut claim = merge_target(&claims, zeta);
    for (round, &x) in p.rounds.iter().zip(&rho) {
        claim = interpolate(&round_values(round, claim), x);
    }
    let weight = merged_weight(&claims, zeta, &rho);
    Merge {
        rounds: p.rounds.clone(),
        s: claim * weight.inverse().expect("W̃_ζ(ρ*) is not zero"),
    }
}

/// `MERGE`'s answer and its native counterpart's, as one class.
fn both<const N: usize>(
    running: &SetupClaim<N>,
    next: &SetupClaim<N>,
    p: &Merge,
) -> (
    Result<SetupClaim<N>, VerifyError>,
    Result<SetupClaim<N>, VerifyError>,
) {
    (
        merge_pair(running, next, p).map_err(|r| *r.class()),
        merge_pair_native(running, next, p).map_err(VerifyError::Opening),
    )
}

/// An honest merge of two true claims is a true claim, the prover's and the
/// native counterpart's: at the small analogue's 6 variables over a full
/// prefix and a short one, and at the real 22.
#[test]
fn merge_of_two_true_claims_is_a_true_claim() {
    let mut rng = test_support::Rng::new(21);
    for n in [64, 40] {
        let prefix: Vec<Fp> = (0..n).map(|_| Fp::from_u64(rng.next_u64())).collect();
        let c = true_claims::<6>(&mut rng, &prefix, 2);
        let (p, claim) = prove_pair(&prefix, &c[0], &c[1]);
        assert_eq!(both(&c[0], &c[1], &p), (Ok(claim), Ok(claim)), "prefix {n}");
        assert_eq!(check_claim(&prefix, &claim), Ok(()));
    }
    let prefix: Vec<Fp> = (0..3000).map(|_| Fp::from_u64(rng.next_u64())).collect();
    let c = true_claims::<SETUP_VARS>(&mut rng, &prefix, 2);
    let (p, claim) = prove_pair(&prefix, &c[0], &c[1]);
    assert_eq!(p.rounds.len(), SETUP_VARS);
    assert_eq!(both(&c[0], &c[1], &p), (Ok(claim), Ok(claim)));
    assert_eq!(check_claim(&prefix, &claim), Ok(()));
}

/// A false claim merged with a true one, running or merged in, makes the
/// merged claim false (packet (C4.1), B8's analogue): the prover's rounds,
/// honest over the prefix, fail the close; with `s*` fitted to the close
/// the merge passes, as natively, and the claim it returns fails
/// `check_claim`.
#[test]
fn merge_of_a_false_claim_and_a_true_one_is_a_false_claim() {
    let mut rng = test_support::Rng::new(22);
    let prefix: Vec<Fp> = (0..64).map(|_| Fp::from_u64(rng.next_u64())).collect();
    let close = VerifyError::Opening("the merge does not close");
    assert_eq!(MERGE, close);
    for k in 0..2 {
        let mut c = true_claims::<6>(&mut rng, &prefix, 2);
        c[k].s -= Fp2::ONE;
        assert_eq!(check_claim(&prefix, &c[k]), FALSE);
        let (honest, _) = prove_pair(&prefix, &c[0], &c[1]);
        assert_eq!(
            both(&c[0], &c[1], &honest),
            (Err(close), Err(close)),
            "claim {k} false"
        );
        let fit = fitted(&c[0], &c[1], &honest);
        let (got, want) = both(&c[0], &c[1], &fit);
        let got = got.expect("an s* fitted to the close passes MERGE");
        assert_eq!(Ok(got), want, "claim {k} false");
        assert_eq!(got.rho, prove_pair(&prefix, &c[0], &c[1]).1.rho);
        assert_eq!(check_claim(&prefix, &got), FALSE, "claim {k} false");
    }
}

/// Every message of `MERGE` is bound — either value of any round and
/// `s*` — and so are both claims, each coordinate of `ρ` and `s`, which its
/// sponge absorbs before `ζ`, and their order: each changed is refused at the
/// close, as natively. A round fewer or more, or of another degree, is
/// refused by the plan with `setup::merge`'s message.
#[test]
fn every_merge_message_and_both_claims_are_bound() {
    let mut rng = test_support::Rng::new(23);
    let prefix: Vec<Fp> = (0..64).map(|_| Fp::from_u64(rng.next_u64())).collect();
    let c = true_claims::<6>(&mut rng, &prefix, 2);
    let (honest, claim) = prove_pair(&prefix, &c[0], &c[1]);
    assert_eq!(both(&c[0], &c[1], &honest).0, Ok(claim));
    let close = Err(VerifyError::Opening("the merge does not close"));
    let mut cases: Vec<(String, [SetupClaim<6>; 2], Merge)> = Vec::new();
    let mut p = honest.clone();
    bump(&mut p.s);
    cases.push(("s*".into(), [c[0], c[1]], p));
    for j in 0..6 {
        for v in 0..2 {
            let mut p = honest.clone();
            bump(&mut p.rounds[j][v]);
            cases.push((format!("round {j}'s value {v}"), [c[0], c[1]], p));
        }
    }
    for which in 0..2 {
        for j in [0, 5] {
            let mut moved = [c[0], c[1]];
            bump(&mut moved[which].rho[j]);
            cases.push((format!("claim {which}'s ρ_{j}"), moved, honest.clone()));
        }
        let mut moved = [c[0], c[1]];
        bump(&mut moved[which].s);
        cases.push((format!("claim {which}'s s"), moved, honest.clone()));
    }
    cases.push(("the claims swapped".into(), [c[1], c[0]], honest.clone()));
    for (name, [a, b], p) in &cases {
        let (got, want) = both(a, b, p);
        assert_eq!(got, close, "{name}");
        assert_eq!(want, close, "{name}");
    }
    let mut short = honest.clone();
    short.rounds.pop();
    let mut long = honest.clone();
    long.rounds.push(honest.rounds[0].clone());
    let mut low = honest.clone();
    low.rounds[2].pop();
    for (p, why) in [
        (short, "the merge has the wrong rounds"),
        (long, "the merge has the wrong rounds"),
        (Merge::default(), "the merge has the wrong rounds"),
        (low, "a sumcheck round has the wrong degree"),
    ] {
        let class = VerifyError::Opening(why);
        assert_eq!(merge_pair_native(&c[0], &c[1], &p), Err(why));
        assert_eq!(merge_pair(&c[0], &c[1], &p), Err(Refusal::Plan(class)));
    }
}

// -- the arithmetic ---------------------------------------------------------------------

/// (160)'s `Σ_x ψ̃(a_x)·z_x` from the conjugate is `ring::embed_eval`'s from
/// the coordinates; the trace weights are `ring::trace_weights`; and
/// `ω̃_T(ρ)` is `verify::terminal_weight_at`'s — at random inputs.
#[test]
fn the_terminals_arithmetic_is_pcs_verifys() {
    let mut rng = test_support::Rng::new(31);
    let mut b = Native::new(Tape::default());
    for m in [1usize, 2, 8, 64] {
        let rho_pos: Vec<Fp2> = (0..m.trailing_zeros()).map(|_| fp2(&mut rng)).collect();
        let za: Vec<Fp2> = (0..m).map(|_| fp2(&mut rng)).collect();
        let alpha = fp2(&mut rng);
        let pows = powers(alpha, 65);
        let want = eq_table(&rho_pos)
            .iter()
            .zip(&za)
            .fold(Fp2::ZERO, |a, (&ax, &zx)| {
                a + embed_eval(ax, pows[16], pows[48]) * zx
            });
        assert_eq!(embedded(&mut b, &rho_pos, &za, alpha, 64), want, "m {m}");
    }
    let chi: Vec<Fp2> = (0..32).map(|_| fp2(&mut rng)).collect();
    assert_eq!(
        trace_weights(&mut b, &chi),
        pcs_verify::ring::trace_weights(&chi)
    );
    for (m, n_a) in [(1, 1), (2, 3), (4, 5), (8, 2)] {
        let tm = Params {
            d_a: 64,
            family: FAMILY_64,
            m,
            n_a,
            s_max: 1 << 20,
        };
        let alpha = fp2(&mut rng);
        let w: Vec<Fp2> = (0..n_a).map(|_| fp2(&mut rng)).collect();
        let za: Vec<Fp2> = (0..m).map(|_| fp2(&mut rng)).collect();
        let rho: Vec<Fp2> = (0..SETUP_VARS).map(|_| fp2(&mut rng)).collect();
        assert_eq!(
            weight_at(&mut b, &tm, alpha, &w, &za, &rho),
            terminal_weight_at(&tm, alpha, &w, &za, &rho),
            "m {m}, n_A {n_a}"
        );
    }
}

/// A batch's terminal class: its schedule's terminal, the last fold's
/// successor class and a claim a fold; `TERMINAL`'s blocks are
/// `⌈len/(d·m)⌉`, one image each, as the last fold's successor holds them.
#[test]
fn a_batchs_terminal_class_is_its_schedules() {
    for o in [one(), five(), three()] {
        for (i, grouping) in BOTH.iter().enumerate() {
            let s = schedule(&o.batch, *grouping);
            let term = Term::new(&s);
            assert_eq!(term.tm, s.terminal);
            assert_eq!(term.folds, s.folds());
            let images = &o.lanes[i].folds.last().expect("a fold").successor;
            assert_eq!(images.len(), term.blocks(), "{grouping:?}");
            assert!(images.iter().all(|x| x.len() == term.tm.n_a * term.tm.d_a));
            assert_eq!(o.lanes[i].terminal.partials.len(), term.blocks());
            assert_eq!(o.lanes[i].terminal.tensor.rounds.len() + 1, term.vars());
        }
    }
}

// -- the shared walk against the whole terminal ----------------------------------------

/// **The walk gives the whole terminal's values** (`docs/spec/recursion.md`
/// §6.4 items 2 and 3): on every honest batch, under both groupings, its
/// response in lanes or Rice-coded, the node's opening — `PROFILE`'s shared
/// `B` profile and the response's walk — leaves the folds and the claims the
/// whole programs leave.
#[test]
fn the_shared_parts_give_the_whole_programs_claims_on_every_honest_batch() {
    for o in [one(), five(), three()] {
        for (i, grouping) in BOTH.iter().enumerate() {
            for proof in [&o.lanes[i], &o.rice[i]] {
                let sh = shards(&o.batch);
                let kinds = o.kinds(&sh);
                let (wf, we) = opening_whole(&kinds, &sh, *grouping, proof, 0, fresh())
                    .unwrap_or_else(|r| panic!("{grouping:?}: the whole refuses: {r:?}"));
                let (sf, se) = node(o, *grouping, proof)
                    .unwrap_or_else(|r| panic!("{grouping:?}: the shared refuse: {r:?}"));
                assert_eq!(
                    se, we,
                    "{grouping:?}: the terminal's and the merge's claims"
                );
                assert_eq!(sf.claims, wf.claims, "{grouping:?}: the folds' claims");
                assert_eq!(sf.last, wf.last, "{grouping:?}: the last fold's pass");
                assert_eq!(sf.sponge, wf.sponge, "{grouping:?}: the transcript");
                assert_eq!(sf.chain, wf.chain, "{grouping:?}: the consumer chain");
            }
        }
    }
}

/// **The walk refuses what the whole terminal refuses**, with its class:
/// every terminal and merge message altered, after honest folds.
#[test]
fn every_terminal_message_altered_is_refused_alike_by_the_walk_and_the_whole() {
    for o in [one(), three()] {
        for (i, grouping) in BOTH.iter().enumerate() {
            let proof = &o.lanes[i];
            let s = schedule(&o.batch, *grouping);
            let term = Term::new(&s);
            let (folded, _) = node(o, *grouping, proof).expect("accepted");
            let images = &proof.folds.last().expect("a fold").successor;
            for (name, alter) in alterations(&term, proof) {
                let mut p = proof.clone();
                alter(&mut p);
                let whole = run_whole(&s, &folded, images, &p.terminal).err();
                let shared = run(&s, &folded, images, &p.terminal).err();
                assert!(whole.is_some(), "{grouping:?}, {name}: the whole refuses");
                assert_eq!(
                    shared.as_ref().map(Refusal::class),
                    whole.as_ref().map(Refusal::class),
                    "{grouping:?}, {name}"
                );
            }
        }
    }
}

/// On B7's synthetic terminals, the walk returns the whole terminal's claim,
/// and refuses each lane and message the whole refuses with its class.
#[test]
fn on_synthetic_terminals_the_walk_is_the_whole_terminal() {
    for (seed, m, n_a, blocks) in [
        (1, 1, 1, 2),
        (2, 2, 2, 2),
        (3, 4, 3, 4),
        (4, 1, 5, 4),
        (5, 8, 5, 2),
    ] {
        let c = case(seed, m, n_a, blocks);
        assert_eq!(c.node(&c.proof), c.whole(&c.proof), "m {m}, n_A {n_a}");
        let (w, k, count) = c.term.lanes();
        let top = isqrt(c.term.tm.s_max) as u64;
        let mask = (1u64 << w) - 1;
        let honest = c.lanes();
        let mut bad: Vec<(&str, Terminal)> = Vec::new();
        for (name, at, x) in [
            ("a first lane past its fields", 0, Fp::from_u64(1 << 63)),
            (
                "a last field above 2Z",
                count - 1,
                Fp::from_u64((honest[count - 1].to_u64() & !mask) | (2 * top + 1)),
            ),
            (
                "a lane within its fields",
                count / 2,
                Fp::from_u64(honest[count / 2].to_u64() ^ 1 << w),
            ),
        ] {
            let mut lanes = honest.clone();
            lanes[at] = x;
            bad.push((name, c.with_lanes(lanes)));
        }
        let mut p = c.proof.clone();
        bump(&mut p.setup.s);
        bad.push(("s_T", p));
        let mut p = c.proof.clone();
        bump_lane(&mut p.quotients[0][1]);
        bad.push(("a quotient", p));
        for (name, p) in &bad {
            let whole = c.whole(p).err();
            assert!(whole.is_some(), "m {m}, k {k}: {name}: the whole refuses");
            assert_eq!(
                c.node(p).err().as_ref().map(Refusal::class),
                whole.as_ref().map(Refusal::class),
                "m {m}, k {k}: {name}"
            );
        }
    }
}
