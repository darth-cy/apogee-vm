//! `SHARD`, `SHARD_END` and `WORDS` (`docs/spec/recursion.md` §4.3) held to
//! `verifier_core` and `gkr_verify` (§6.6): the final check of every
//! transition of every registered circuit is `gkr_verify::summand` (check
//! 3); an honest shard's run is `verify_shard_local`'s claims, digest,
//! record and link, its O2 `batch_transcript`'s, and a tampered one is
//! refused with its class (check 1's shard part); `SHARD_END`, the O2
//! `SHARD(f, h)` shares among its four positions (§6.4 item 1), absorbs the
//! digest `SHARD` sealed and leaves the walk's seal, in its order; a public
//! string's walk is step 10c and the string's digest.

#[path = "../../verifier-core/tests/common/mod.rs"]
mod vc;

use constants::family;
use constants::guest_memory::ADVICE_ORIGIN;
use constants::transcript_tags as tags;
use constraints::{family_circuit, CircuitArtifact, Coeff, PolyAddress, VirtualKind};
use field::{Fp, Fp2};
use gkr::{BaseLayer, ExternalChallenges};
use poly::{eq_eval, MultilinearPoly, PolyBacking};
use recursion::node::take::Seg;
use recursion::programs::frame;
use recursion::programs::shard::run::{
    begin, claim_link, plan, positions, shards, sponge_lanes, words_steps, Position, Runner, Step,
};
use recursion::programs::shard::{
    self as sh, last_words, piece_words, Batch, Challenges, Literals, INPUT, INPUT_STRING, OUTPUT,
    OUTPUT_STRING, PUBLIC_VARS,
};
use recursion::{Builder, Lane, Ledger, Native, Saved, Tape};
use test_support::Rng;
use verifier_core::{
    batch_transcript, commitment_digest, derive_global_phase, global_commit_bounded,
    identity_digest, key_root, public_io_words, shard_challenges, shard_transcript, string_digest,
    verify_shard_local, walk_positions, BoundaryState, Commitment, Cursor, GlobalChallenges,
    GlobalSponge, Kind, PublicInputs, Segment, Setup, ShardProof, VerifyError, VerifyingKey,
    VmConfig, TRIVIAL_TS_WINDOW, ZERO_DIGEST,
};

fn fp2(rng: &mut Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

fn ledger() -> Ledger {
    frame::ledger(ADVICE_ORIGIN - 128, ADVICE_ORIGIN - 64)
}

/// `body` run natively as one call that must accept.
fn native<T>(body: impl FnOnce(&mut Native) -> T) -> T {
    Native::new(Tape::default())
        .call("test", ADVICE_ORIGIN, body)
        .expect("the call asserts nothing false")
}

fn values(b: &mut Native, xs: &[Fp2]) -> Vec<Fp2> {
    xs.iter().map(|&x| b.constant(x)).collect()
}

/// Every slot a gate of `a` names, each a random value.
fn slots(rng: &mut Rng, a: &CircuitArtifact) -> Vec<(u32, Fp2)> {
    let mut out: Vec<(u32, Fp2)> = Vec::new();
    for list in &a.layers {
        let gates = list
            .cached
            .iter()
            .map(|e| &e.gate)
            .chain(list.producing.iter().map(|e| &e.gate))
            .chain(list.enforcing.iter().map(|e| &e.gate));
        for g in gates {
            for c in g.coefficients() {
                if let Coeff::Challenge(s) = c {
                    if !out.iter().any(|(t, _)| *t == s) {
                        out.push((s, fp2(rng)));
                    }
                }
            }
        }
    }
    out
}

// -- check 3: the final check against the artifact ------------------------------------

/// **Check 3 of §6.6.** For every registered `(f, h)`, every transition's
/// summand as the program computes it, at random values of its operands,
/// weights and challenges, is `gkr_verify::summand`'s.
#[test]
fn every_registered_circuits_final_check_is_gkr_verifys_summand() {
    let mut rng = Rng::new(41);
    let mut checked = 0;
    for f in (0..family::COUNT).filter(|f| !family::RETIRED.contains(f)) {
        for vars in family::HEIGHT_MENU.map(u32::trailing_zeros) {
            let Some(c) = family_circuit(f, vars) else {
                continue;
            };
            let a = &c.artifact;
            let drawn = slots(&mut rng, a);
            let mut ext = ExternalChallenges::new();
            for &(s, v) in &drawn {
                ext.insert(s, v);
            }
            for k in 0..a.depth() {
                let list = &a.layers[k];
                let width = a.layer_width(k) as usize;
                let mut random = |n: usize| (0..n).map(|_| fp2(&mut rng)).collect::<Vec<_>>();
                let lower = random(width);
                let upper = if list.halving { random(width) } else { vec![] };
                let virtuals = if list.halving {
                    vec![]
                } else {
                    random(a.virtuals.len())
                };
                let weights = random(list.producing.len() + list.enforcing.len());
                let want = gkr_verify::summand(a, k, &weights, &lower, &upper, &virtuals, &ext);
                let got = native(|b| {
                    let mut lit = Literals::new();
                    let ch = Challenges(drawn.iter().map(|&(s, v)| (s, b.constant(v))).collect());
                    let (w, l) = (values(b, &weights), values(b, &lower));
                    let (u, v) = (values(b, &upper), values(b, &virtuals));
                    sh::summand(b, &mut lit, a, k, &w, &l, &u, &v, &ch)
                });
                assert_eq!(got, want, "family {f} at 2^{vars}, transition {k}");
                checked += 1;
            }
        }
    }
    assert!(
        checked > 500,
        "every registered circuit's transitions: {checked}"
    );
}

/// The virtual tables' closed forms and `eq` over the builder are
/// `gkr_verify::virtual_at_point` and `poly::eq_eval`, at every size the
/// tables switch at.
#[test]
fn the_virtual_tables_and_eq_are_the_native_closed_forms() {
    let mut rng = Rng::new(42);
    let kinds = [
        VirtualKind::RowIndex,
        VirtualKind::RamLive,
        VirtualKind::Range19,
        VirtualKind::Range16,
    ];
    for n in [0, 1, 5, 12, 14, 15, 16, 17, 19, 20, 22] {
        let p: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
        let q: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
        for kind in kinds {
            let got = native(|b| {
                let v = values(b, &p);
                sh::virtual_at(b, &mut Literals::new(), kind, &v)
            });
            assert_eq!(
                got,
                gkr_verify::virtual_at_point(kind, &p),
                "{kind:?} at {n}"
            );
        }
        let got = native(|b| {
            let (x, y) = (values(b, &p), values(b, &q));
            sh::eq(b, &mut Literals::new(), &x, &y)
        });
        assert_eq!(got, eq_eval(&p, &q), "eq at {n}");
    }
}

// -- honest and tampered shards ------------------------------------------------------------

/// A key over `config` with zero setup commitments, as `verifier-core`'s
/// fixtures make one.
fn key(config: VmConfig) -> VerifyingKey {
    let circuits: Vec<_> = config
        .families
        .iter()
        .map(|(f, h)| family_circuit(*f, h.trailing_zeros()).unwrap())
        .collect();
    let setup_commitments: Vec<Commitment> = circuits.iter().map(|c| vc::zeros(c, 2)).collect();
    VerifyingKey {
        code_version: family::CODE_VERSION,
        entry_pc: 0x1_0000,
        identity: identity_digest(
            family::CODE_VERSION,
            &config,
            0x1_0000,
            &setup_commitments,
            &circuits,
        ),
        config,
        setup_commitments,
        circuits,
        pcs: Setup::default(),
    }
}

/// `verifier-core`'s fixture key, its `ADD_SUB_LUI_AUIPC` at its compact
/// height `2^16`, and its statement to match.
fn compact() -> (VerifyingKey, PublicInputs) {
    let mut config = vc::config();
    config.families[0].1 = 1 << 16;
    let mut public = vc::statement();
    public.memory_commitments[1] = vc::memory_zeros(vc::ADD, 16);
    (key(config), public)
}

/// An honest proof of shard `(f, index)` of `public` under `vk`, its witness
/// the circuit's padding row on every row after `tamper`, proved by the GKR
/// prover in the shard's transcript.
fn padded(
    vk: &VerifyingKey,
    public: &mut PublicInputs,
    f: u32,
    index: u32,
    tamper: impl FnOnce(&mut Vec<(PolyAddress, Vec<Fp>)>),
) -> ShardProof {
    let glob = derive_global_phase(vk, public, 0).expect("the fixture statement is the key's");
    let c = vk.circuit(f).expect("a config family").clone();
    let a = &c.artifact;
    let rows = 1usize << a.trace_vars;
    let mut columns: Vec<(PolyAddress, Vec<Fp>)> = a
        .committed()
        .into_iter()
        .zip(&a.padding.row)
        .map(|(addr, &x)| (addr, vec![x; rows]))
        .collect();
    tamper(&mut columns);
    let base = BaseLayer::new(
        columns
            .into_iter()
            .map(|(addr, col)| (addr, MultilinearPoly::new(PolyBacking::Fp(col))))
            .collect(),
    );
    let witness = vc::zeros(&c, 1);
    let (mut t, g, beta) = shard_transcript(glob.digest, f, index, TRIVIAL_TS_WINDOW, &witness);
    let challenges = shard_challenges(&c, index, &public.windows, &glob.memory, g, beta);
    let layers = gkr::forward(a, &base, &challenges);
    let gkr = gkr::prove(a, &layers, &challenges, &mut t);
    let top = layers.layers.last().expect("a circuit has a gate list");
    let outputs: Vec<Fp2> = a
        .outputs
        .iter()
        .map(|o| match o {
            PolyAddress::Inner { offset, .. } => top[*offset as usize].get(0),
            other => panic!("an output is a top column, not {other}"),
        })
        .collect();
    ShardProof {
        family: f,
        shard_index: index,
        ts_window: TRIVIAL_TS_WINDOW,
        global_digest: glob.digest,
        witness_commitment: witness,
        outputs,
        gkr,
    }
}

/// `INIT_TEARDOWN`'s shard, position 0 of the fixture statement, proved
/// honestly.
fn init() -> (VerifyingKey, PublicInputs, ShardProof) {
    let vk = vc::vk();
    let mut public = vc::statement();
    let proof = padded(&vk, &mut public, vc::INIT, 0, |_| {});
    (vk, public, proof)
}

/// The shard at `position` alone, natively and through `SHARD`: each's
/// acceptance or class.
fn both(
    vk: &VerifyingKey,
    public: &PublicInputs,
    proof: &ShardProof,
    position: u32,
) -> (Result<(), VerifyError>, Result<(), VerifyError>) {
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let native = verify_shard_local(vk, &glob, proof, public).map(|_| ());
    let start = start_at(vk, public, position);
    let node = shards(
        ledger(),
        vk,
        &handoff(vk, public, &start, position + 1),
        [&public.input, &public.output],
        &glob,
        core::slice::from_ref(proof),
        &start,
    )
    .map(|_| ())
    .map_err(|r| *r.class());
    (native, node)
}

fn digest2(d: &transcript::Digest) -> [Fp2; 8] {
    d.map(Fp2::from)
}

/// The boundary state at position `p` of `public` under `vk`: where a batch
/// of one shard there starts, from the prover's one pass.
fn start_at(vk: &VerifyingKey, public: &PublicInputs, p: u32) -> BoundaryState {
    let (_, b) = global_commit_bounded(vk, public, 0, 1);
    b.starts.get(p as usize).copied().unwrap_or(b.end)
}

/// Positions `[start, end)` as the batch's handoff carries them.
fn handoff(
    vk: &VerifyingKey,
    public: &PublicInputs,
    start: &BoundaryState,
    end: u32,
) -> Vec<Position> {
    positions(&vk.config, public, start, end)
}

/// `BATCH_BEGIN`'s blob for `[start, end)` of `vk`'s block under `glob`,
/// and the cursor's lanes beside it.
fn begun(
    vk: &VerifyingKey,
    glob: &GlobalChallenges,
    start: &BoundaryState,
    end: u32,
) -> (Vec<Fp>, Vec<Fp>) {
    (
        begin(
            &vk.identity.0,
            &key_root(vk),
            glob,
            [start.position, end],
            start,
        ),
        start.cursor.lanes().to_vec(),
    )
}

/// A boundary state of no statement: the zero sponge and cursor, for a
/// blob whose walk no call reads.
fn no_walk() -> BoundaryState {
    BoundaryState {
        position: 0,
        global: GlobalSponge {
            lanes: [Fp::ZERO; 16],
            at: 0,
        },
        cursor: Cursor::ZERO,
        seal: Cursor::ZERO.seal(),
    }
}

/// Where `B.pending` lies in the batch blob's lanes: just before the batch
/// sponge's 17.
const PENDING_LANE: usize = Batch::<()>::LANES - 17 - 8;

/// **An honest shard's run is `verify_shard_local`'s.** `SHARD` accepts it
/// with the native digest, point and values; its record extends the chain
/// as `record_link` does over the statement's record, its roots are the
/// products, its claim link is `claim_link` over the native claims and the
/// three commitments' digests, its O2 leaves the batch transcript
/// `batch_transcript` makes, and `s` moves on.
#[test]
fn an_honest_shard_is_verify_shard_locals_claims() {
    let (vk, public, proof) = init();
    let glob = derive_global_phase(&vk, &public, 0).unwrap();
    let claims =
        verify_shard_local(&vk, &glob, &proof, &public).expect("the native verifier accepts");
    let start = start_at(&vk, &public, 0);
    let (batch, cursor, computed) = shards(
        ledger(),
        &vk,
        &handoff(&vk, &public, &start, 1),
        [&public.input, &public.output],
        &glob,
        core::slice::from_ref(&proof),
        &start,
    )
    .expect("SHARD accepts");
    let s = &computed[0];
    assert_eq!(s.digest, digest2(&claims.digest), "S5");
    assert_eq!(s.point, claims.point, "u");
    assert_eq!(s.values, claims.values, "the values");

    let roots = [[proof.outputs[0], proof.outputs[1]]];
    let end = walk_positions(&vk.config, &public, &start, 1).expect("the walk past position 0");
    assert_eq!(
        batch.g_s.map(|x| x.c0).to_vec(),
        sponge_lanes(&end.global),
        "g_1, walk_positions'"
    );
    assert_eq!(batch.w_s, digest2(&end.seal), "w_1, the cursor's seal");
    assert_eq!(cursor, end.cursor.lanes().to_vec(), "the cursor's lanes");
    assert_eq!(batch.products, roots[0], "the products");
    let j = vk
        .config
        .families
        .iter()
        .position(|(f, _)| *f == vc::INIT)
        .unwrap();
    let d_m = commitment_digest(tags::MEMORY_COMMITMENT, &public.memory_commitments[0]);
    let d_w = commitment_digest(tags::WITNESS_COMMITMENT, &proof.witness_commitment);
    let d_s = commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[j]);
    assert_eq!(s.d_w, digest2(&d_w), "d_W");
    assert_eq!(
        batch.claims,
        digest2(&claim_link(
            &ZERO_DIGEST,
            0,
            &Kind::of(&vk.circuits[j].artifact),
            [&d_m, &d_w, &d_s],
            &claims.point,
            &claims.values
        )),
        "the claim link"
    );
    assert_eq!(batch.s, Fp2::from(Fp::ONE));
    assert_eq!(batch.strings, [[Fp2::ZERO; 9]; 2], "no string");

    let t = batch_transcript(glob.digest, 0, 1, &[claims.digest]);
    let sponge = batch.sponge;
    let got = native(|b| {
        let sp = b.restore(&Saved {
            lanes: core::array::from_fn(|j| sponge[1 + j]),
            absorbed: sponge[0].c0.to_u64() as u8,
            squeezed: 8,
        });
        b.digest(sp)
    });
    assert_eq!(
        got,
        digest2(&t.digest()),
        "O2's sponge is the batch transcript's"
    );
}

/// **The statement walk is `walk_positions`', the segment
/// `segment_of_batch`'s** (`docs/spec/recursion.md` §4.3, §6.6). The
/// fixture's init shard and public windows, its input empty, beside three
/// zero-window shards at ids 1, 2 and 5, their order interleaved at random
/// (each a padded shard the native verifier accepts): at every batch split of
/// `K = 1, 2, 3` and of the whole statement, each batch run from its
/// boundary state alone — the prover's one pass, the handoff's positions —
/// leaves the cursor's lanes and the segment `BATCH_END` takes: the walk's
/// state at `b` and the cursor's seal there `walk_positions`', the products
/// the batch's roots' and each string's digest where the batch holds its
/// window, as `segment_of_batch` makes them.
#[test]
fn the_walk_is_walk_positions_at_every_split_and_order() {
    let mut rng = Rng::new(17);
    let vk = vc::vk();
    let zero = vk
        .config
        .families
        .iter()
        .position(|(f, _)| *f == vc::ZERO)
        .unwrap();
    let add = vk
        .config
        .families
        .iter()
        .position(|(f, _)| *f == vc::ADD)
        .unwrap();
    for trial in 0..4 {
        let mut public = vc::statement();
        public.input.clear();
        public.shard_counts[add] = 0;
        public.shard_counts[zero] = 3;
        public.windows = vec![1, 2, 5];
        let mut pairs: Vec<(u32, Commitment)> = public
            .order
            .iter()
            .copied()
            .zip(public.memory_commitments.iter().cloned())
            .filter(|(f, _)| *f != vc::ADD)
            .collect();
        pairs.extend((0..3).map(|_| (vc::ZERO, vc::memory_zeros(vc::ZERO, 16))));
        if trial > 0 {
            for i in (1..pairs.len()).rev() {
                pairs.swap(i, rng.next_u64() as usize % (i + 1));
            }
        }
        public.order = pairs.iter().map(|p| p.0).collect();
        public.memory_commitments = pairs.into_iter().map(|p| p.1).collect();
        let glob = derive_global_phase(&vk, &public, 0).expect("every interleaving is a statement");
        let mut counts = std::collections::BTreeMap::<u32, u32>::new();
        let order = public.order.clone();
        let proofs: Vec<ShardProof> = order
            .iter()
            .map(|&f| {
                let index = counts.entry(f).or_default();
                let proof = padded(&vk, &mut public, f, *index, |_| {});
                *index += 1;
                proof
            })
            .collect();
        for proof in &proofs {
            verify_shard_local(&vk, &glob, proof, &public)
                .expect("a padded shard the native accepts");
        }
        let n = order.len() as u32;
        for k in [1, 2, 3, n] {
            let (_, bounds) = global_commit_bounded(&vk, &public, 0, k);
            for start in &bounds.starts {
                let (a, b) = (start.position, (start.position + k).min(n));
                let range = a as usize..b as usize;
                let (batch, cursor, _) = shards(
                    ledger(),
                    &vk,
                    &handoff(&vk, &public, start, b),
                    [&public.input, &public.output],
                    &glob,
                    &proofs[range.clone()],
                    start,
                )
                .unwrap_or_else(|r| panic!("an honest batch [{a}, {b}) of {order:?}: {r:?}"));
                let end = walk_positions(&vk.config, &public, start, b).unwrap();
                assert_eq!(cursor, end.cursor.lanes().to_vec(), "the cursor at {b}");
                let (read, write) = proofs[range.clone()]
                    .iter()
                    .fold((Fp2::ONE, Fp2::ONE), |(r, w), p| {
                        (r * p.outputs[0], w * p.outputs[1])
                    });
                let holds = |f: u32| order[range.clone()].contains(&f);
                let want = Segment {
                    identity: vk.identity,
                    kt: key_root(&vk),
                    glob,
                    a,
                    b,
                    g_a: start.global,
                    g_b: end.global,
                    w_a: start.seal,
                    w_b: end.seal,
                    read,
                    write,
                    input: holds(vc::PIN)
                        .then(|| string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
                    output: holds(vc::POUT)
                        .then(|| string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
                };
                assert_eq!(
                    Seg::of(&batch).segment(),
                    want,
                    "trial {trial}, K = {k}, [{a}, {b}) of {order:?}"
                );
            }
        }
    }
}

/// A zero window's id is the cursor's to hold (`docs/spec/recursion.md`
/// §4.3): a position whose id is not above the last one taken is refused as
/// a window not its shard's, though its proof is honest.
#[test]
fn a_zero_window_not_above_the_last_is_refused() {
    let vk = vc::vk();
    let zero = vk
        .config
        .families
        .iter()
        .position(|(f, _)| *f == vc::ZERO)
        .unwrap();
    let mut public = vc::statement();
    public.input.clear();
    public.shard_counts[zero] = 2;
    public.windows = vec![3, 4];
    public.order.extend([vc::ZERO, vc::ZERO]);
    public
        .memory_commitments
        .extend((0..2).map(|_| vc::memory_zeros(vc::ZERO, 16)));
    let add = public.order.iter().position(|f| *f == vc::ADD).unwrap();
    public.order.remove(add);
    public.memory_commitments.remove(add);
    let a_index = vk
        .config
        .families
        .iter()
        .position(|(f, _)| *f == vc::ADD)
        .unwrap();
    public.shard_counts[a_index] = 0;
    let glob = derive_global_phase(&vk, &public, 0).expect("the statement");
    let n = public.order.len() as u32;
    let proofs: Vec<ShardProof> = [(vc::ZERO, 0), (vc::ZERO, 1)]
        .iter()
        .map(|&(f, i)| padded(&vk, &mut public, f, i, |_| {}))
        .collect();
    let (_, bounds) = global_commit_bounded(&vk, &public, 0, n);
    let start = bounds.starts[0];
    let mut pos = handoff(&vk, &public, &start, n);
    // The second window's id the first's: not above the last.
    let (first, second) = (n as usize - 2, n as usize - 1);
    pos[second].window = pos[first].window;
    let mut all: Vec<ShardProof> = Vec::new();
    let mut counts = std::collections::BTreeMap::<u32, u32>::new();
    for p in &pos[..first] {
        let index = counts.entry(p.family).or_default();
        all.push(padded(&vk, &mut public, p.family, *index, |_| {}));
        *index += 1;
    }
    all.extend(proofs);
    let refused = shards(
        ledger(),
        &vk,
        &pos,
        [&public.input, &public.output],
        &glob,
        &all,
        &start,
    )
    .unwrap_err();
    assert_eq!(
        *refused.class(),
        sh::WINDOW,
        "a zero window not above the last"
    );
}

/// An edit of a shard proof.
type Tamper = Box<dyn Fn(&mut ShardProof)>;

/// An edit of a piece's words.
type Edit = fn(&mut Vec<u64>);

/// A tamper `verify_shard_local` refuses is refused by `SHARD` with its
/// class: a round, a claim and an output (`Constraint` at the transition
/// that reads it), a time window (step 4), the seed's digest (step 5), and
/// a proof of another shape (step 6, the plan's).
#[test]
fn a_tampered_shard_is_refused_with_the_native_class() {
    let (vk, public, honest) = init();
    let depth = honest.gkr.layers.len();
    let one = Fp2::from(Fp::ONE);
    let top = (0..depth)
        .rev()
        .find(|&k| !honest.gkr.layers[k].rounds.is_empty())
        .expect("a transition with rounds");
    let tampers: Vec<(&str, Tamper, Option<VerifyError>)> = vec![
        (
            "a round",
            Box::new(move |p| p.gkr.layers[top].rounds[0][1] += one),
            Some(VerifyError::Constraint { layer: top }),
        ),
        (
            "a claim",
            Box::new(move |p| p.gkr.layers[0].final_evals[0] += one),
            Some(VerifyError::Constraint { layer: 0 }),
        ),
        (
            "an output",
            Box::new(move |p| p.outputs[0] += one),
            Some(VerifyError::Constraint { layer: depth - 1 }),
        ),
        (
            "an end past the clock",
            Box::new(|p| p.ts_window = [0, (1 << 38) + 1]),
            Some(sh::TIME_WINDOW),
        ),
        (
            "a start past the end",
            Box::new(|p| p.ts_window = [9, 8]),
            Some(sh::TIME_WINDOW),
        ),
        (
            "the seed's digest",
            Box::new(move |p| p.global_digest += one),
            Some(sh::SEED),
        ),
        (
            "an output too few",
            Box::new(|p| {
                p.outputs.pop();
            }),
            None,
        ),
        (
            "a round too few",
            Box::new(move |p| {
                p.gkr.layers[top].rounds.pop();
            }),
            None,
        ),
    ];
    for (what, tamper, class) in tampers {
        let mut proof = honest.clone();
        tamper(&mut proof);
        let (native, node) = both(&vk, &public, &proof, 0);
        assert!(native.is_err(), "{what}: the native verifier refuses it");
        if let Some(class) = class {
            assert_eq!(native, Err(class), "{what}: the native class");
        }
        assert_eq!(node, native, "{what}: SHARD's class is the native one");
    }
}

/// **Step 9.** A shard of a circuit with channels, its padding witness's
/// multiplicity column moved on one row, is refused by both at its channel;
/// untampered, the two agree too.
#[test]
fn a_channel_that_does_not_balance_is_refused_at_its_channel() {
    let (vk, mut public) = compact();
    let c = vk.circuit(vc::ADD).unwrap().clone();
    let honest = padded(&vk, &mut public, vc::ADD, 0, |_| {});
    let (native, node) = both(&vk, &public, &honest, 1);
    assert_eq!(node, native, "the padded shard");

    let m = c.channels[0].multiplicity;
    let mut public = compact().1;
    let proof = padded(&vk, &mut public, vc::ADD, 0, |cols| {
        let col = cols
            .iter_mut()
            .find(|(a, _)| *a == m)
            .expect("the multiplicity column");
        col.1[0] += Fp::ONE;
    });
    let (native, node) = both(&vk, &public, &proof, 1);
    assert!(
        matches!(native, Err(VerifyError::Lookup { .. })),
        "the native verifier refuses it at a channel: {native:?}"
    );
    assert_eq!(node, native);
}

/// A `SHARD_END` call at another position of the batch sponge than the
/// blob's is refused: the plan picks the variant, and a prover's other pick
/// has no witness. `SHARD` has none: it leaves the transcript as it found
/// it, and its digest pending.
#[test]
fn another_variant_is_refused() {
    let (vk, public, proof) = init();
    let glob = derive_global_phase(&vk, &public, 0).unwrap();
    let start = start_at(&vk, &public, 0);
    let pos = handoff(&vk, &public, &start, 1);
    let strings = [public.input.as_slice(), public.output.as_slice()];
    let steps = plan(
        &vk,
        &pos,
        strings,
        &glob,
        core::slice::from_ref(&proof),
        &start,
    )
    .unwrap();
    assert!(matches!(
        steps[..],
        [Step::Statement { .. }, Step::Shard { .. }, Step::ShardEnd]
    ));
    let (blob, cursor) = begun(&vk, &glob, &start, 1);
    let mut runner = Runner::new(ledger(), blob, cursor);
    assert_eq!(runner.at(), 6, "O1 is 6 lanes");
    let sponge = runner.blob().sponge;
    runner.step(&steps[0]).expect("STATEMENT");
    runner.step(&steps[1]).expect("SHARD");
    assert_eq!(runner.blob().sponge, sponge, "SHARD absorbs no O2");
    assert_eq!(
        runner.blob().stage,
        Fp2::from(Fp::from_u64(sh::stage::SHARD_END))
    );
    for at in [2, 4, 8] {
        let fail = runner.step_at(&steps[2], Some(at)).unwrap_err();
        assert_eq!(fail.class, frame::ORDER, "at {at}");
    }
    runner.step(&steps[2]).expect("the blob's own variant");
    assert_eq!(runner.at(), 8, "O2 is 10 lanes");
    assert!(
        runner.step(&steps[0]).is_err(),
        "a position past the batch's end"
    );
}

/// `SHARD_END`'s order: a second `SHARD`, a `WORDS` or a `ROOT`-bound end
/// before the last `SHARD`'s O2 is refused, and a `SHARD_END` with no
/// `SHARD` before it; a pending state not its seal is refused as `BLOB`.
#[test]
fn shard_end_runs_after_each_shard_and_only_then() {
    let (vk, public, proof) = init();
    let glob = derive_global_phase(&vk, &public, 0).unwrap();
    let start = start_at(&vk, &public, 0);
    let pos = handoff(&vk, &public, &start, 1);
    let strings = [public.input.as_slice(), public.output.as_slice()];
    let steps = plan(
        &vk,
        &pos,
        strings,
        &glob,
        core::slice::from_ref(&proof),
        &start,
    )
    .unwrap();
    let (blob, cursor) = begun(&vk, &glob, &start, 2);

    // A SHARD_END with no SHARD before it, and a SHARD with no STATEMENT:
    // the stage is SHARDS.
    let mut runner = Runner::new(ledger(), blob.clone(), cursor.clone());
    let fail = runner.step(&steps[2]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "SHARD_END first");
    let fail = runner.step(&steps[1]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "SHARD before its STATEMENT");

    // Two SHARDs with no SHARD_END between: the stage is SHARD_END.
    let mut runner = Runner::new(ledger(), blob.clone(), cursor.clone());
    runner.step(&steps[0]).expect("STATEMENT");
    runner.step(&steps[1]).expect("SHARD");
    let fail = runner.step(&steps[1]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "SHARD twice");

    // A WORDS before the SHARD_END: the stage is SHARD_END.
    let words = words_steps(INPUT_STRING, b"seven b");
    let fail = runner.step(&words[0]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "WORDS before SHARD_END");

    // A pending state not the one SHARD sealed.
    let mut tampered = Runner::new(ledger(), blob, cursor);
    tampered.step(&steps[0]).expect("STATEMENT");
    tampered.step(&steps[1]).expect("SHARD");
    tampered.pending[3] += Fp::ONE;
    let fail = tampered.step(&steps[2]).unwrap_err();
    assert_eq!(fail.class, frame::BLOB, "a digest not SHARD's");
}

/// **`SHARD_END` is the O2 the whole `SHARD` made.** At each of the four
/// positions of a batch `[0, 4)`, from a blob in the stage `SHARD_END` whose
/// pending state is a digest and a walk's seal: the batch transcript is the
/// one that absorbed `SHARD_DIGEST` of the digest at that position, the
/// walk's seal is pending and the stage is `SHARDS` again, every other lane
/// as it was. The batch transcript through a position is O1 and the O2s up
/// to it, `batch_transcript`'s first messages, and at the last position its
/// whole, which takes a digest for every position of the range.
#[test]
fn shard_end_absorbs_the_digest_and_leaves_the_walk_pending() {
    let mut rng = Rng::new(45);
    for shards_before in 0..4u32 {
        let glob = GlobalChallenges {
            memory: core::array::from_fn(|_| fp2(&mut rng)),
            digest: fp2(&mut rng),
        };
        let digests: Vec<transcript::Digest> = (0..4)
            .map(|_| core::array::from_fn(|_| Fp::from_u64(rng.next_u64())))
            .collect();
        let walk: transcript::Digest = core::array::from_fn(|_| Fp::from_u64(rng.next_u64()));
        // The transcript after O1 and the O2s before this shard's.
        let earlier = &digests[..shards_before as usize];
        let mut t = transcript::Transcript::new();
        t.append_scalars(
            tags::OPENING_BATCH,
            &[glob.digest.c0, glob.digest.c1, Fp::ZERO, Fp::from_u64(4)],
        );
        for d in earlier {
            t.append_scalars(tags::SHARD_DIGEST, d);
        }
        let mut blob = begin(&ZERO_DIGEST, &ZERO_DIGEST, &glob, [0, 4], &no_walk());
        let sponge = native(|b| {
            let mut sp = b.fresh();
            let lanes = [glob.digest.c0, glob.digest.c1, Fp::ZERO, Fp::from_u64(4)].map(Fp2::from);
            b.append_scalars(&mut sp, tags::OPENING_BATCH, &lanes);
            for d in earlier {
                let xs = d.map(Fp2::from);
                b.append_scalars(&mut sp, tags::SHARD_DIGEST, &xs);
            }
            b.save(sp)
        });
        let n = Batch::<()>::LANES;
        blob[n - 17] = Fp::from_u64(sponge.absorbed.into());
        for (j, x) in sponge.lanes.iter().enumerate() {
            blob[n - 16 + j] = x.c0;
        }
        let mut end = digests[shards_before as usize].to_vec();
        end.extend_from_slice(&walk);
        blob[0] = Fp::from_u64(sh::stage::SHARD_END);
        blob[3] = Fp::from_u64((shards_before + 1).into());
        let at = PENDING_LANE;
        blob[at..at + 8].copy_from_slice(&verifier_core::seal(
            constants::recursion::seal::BATCH,
            &end,
        ));
        let mut runner = Runner::new(ledger(), blob.clone(), Cursor::ZERO.lanes().to_vec());
        runner.pending = end;
        let position = runner.at();
        assert_eq!(position, [6, 8, 2, 4][shards_before as usize]);
        runner.step(&Step::ShardEnd).expect("SHARD_END");
        let after = runner.blob();
        assert_eq!(after.stage, Fp2::from(Fp::from_u64(sh::stage::SHARDS)));
        assert_eq!(after.pending, walk.map(Fp2::from), "the walk's seal");
        assert!(runner.pending.is_empty(), "no walk blob laid out here");
        t.append_scalars(tags::SHARD_DIGEST, &digests[shards_before as usize]);
        let want = t.digest();
        if shards_before == 3 {
            let whole = batch_transcript(glob.digest, 0, 4, &digests);
            assert_eq!(want, whole.digest(), "the last O2 ends batch_transcript's");
        }
        let s = after.sponge;
        let got = native(|b| {
            let sp = b.restore(&Saved {
                lanes: core::array::from_fn(|j| s[1 + j]),
                absorbed: s[0].c0.to_u64() as u8,
                squeezed: 8,
            });
            b.digest(sp)
        });
        assert_eq!(got, digest2(&want), "O2 at position {position}");
        let before = Batch::from_lanes(&blob);
        assert_eq!(
            (after.a, after.b, after.s, after.g_s, after.claims),
            (before.a, before.b, before.s, before.g_s, before.claims),
            "nothing else moves"
        );
    }
}

// -- the public strings' walk ------------------------------------------------------------------

/// The pieces' sizes: bulk pieces of `8·2^j` lanes, at most 256, then the
/// last below 8; each covers the words its bytes lie in.
#[test]
fn a_strings_pieces_cover_its_lanes_and_words() {
    assert_eq!(
        (0..8).map(last_words).collect::<Vec<_>>(),
        [0, 2, 4, 6, 7, 9, 11, 13]
    );
    assert_eq!(piece_words(8, false), 14);
    assert_eq!(piece_words(256, false), 448);
    for len in [
        0usize, 1, 6, 7, 8, 13, 55, 56, 57, 448, 1000, 1792, 1793, 16_380,
    ] {
        let bytes: Vec<u8> = (0..len).map(|i| (i * 31 + 7) as u8).collect();
        let steps = words_steps(INPUT_STRING, &bytes);
        let (mut lanes, mut words) = (0, 0);
        for (i, step) in steps.iter().enumerate() {
            let Step::Words {
                lanes: n,
                words: w,
                last,
                ..
            } = step
            else {
                panic!("a walk is WORDS calls");
            };
            assert_eq!(*last, i + 1 == steps.len(), "{len}: the last piece is last");
            assert!(*last == (*n < 8), "{len}: only the last piece is below 8");
            assert_eq!(w.len(), piece_words(*n, *last));
            lanes += n;
            words += w.len();
        }
        assert_eq!(lanes, len.div_ceil(7), "{len}: every lane once");
        assert_eq!(
            words,
            (7 * lanes).div_ceil(4),
            "{len}: every word its lanes touch"
        );
    }
}

/// A runner whose batch blob holds a `WORDS` walk of `bytes` pending, its
/// claim `v` at a random `u`, as a public window's `SHARD` leaves one.
fn walk(rng: &mut Rng, string: u64, bytes: &[u8], v_shift: Fp2) -> Runner {
    let u: [Fp2; PUBLIC_VARS] = core::array::from_fn(|_| fp2(rng));
    let words = public_io_words(bytes);
    let v = MultilinearPoly::new(PolyBacking::U32(words)).evaluate(&u) + v_shift;
    let tag = match string {
        INPUT_STRING => tags::PUBLIC_INPUT_STREAM,
        _ => tags::PUBLIC_OUTPUT_STREAM,
    };
    let len = bytes.len() as u64;
    let saved = native(|b| {
        let mut sp = b.fresh();
        let l = b.base(len);
        b.begin(&mut sp, tag, Lane::Base(l));
        b.save(sp)
    });
    let e0 = u.iter().fold(Fp2::ONE, |acc, x| acc * (Fp2::ONE - *x));
    let sum = Fp2::from(Fp::from_u64(len)) * e0;
    let mut pending = vec![Fp::from_u64(string)];
    for x in u.iter().chain([&v, &sum]) {
        pending.extend([x.c0, x.c1]);
    }
    pending.push(Fp::ONE);
    pending.push(Fp::from_u64(saved.absorbed.into()));
    pending.extend(saved.lanes.iter().map(|x| x.c0));

    let glob = GlobalChallenges {
        memory: core::array::from_fn(|_| fp2(rng)),
        digest: fp2(rng),
    };
    let mut batch = begin(&ZERO_DIGEST, &ZERO_DIGEST, &glob, [0, 1], &no_walk());
    let at = PENDING_LANE;
    batch[at..at + 8].copy_from_slice(&verifier_core::seal(
        constants::recursion::seal::BATCH,
        &pending,
    ));
    let mut runner = Runner::new(ledger(), batch, Cursor::ZERO.lanes().to_vec());
    runner.pending = pending;
    runner
}

/// **Step 10c.** A public string's walk over its window's words accepts the
/// claim that is the window's value at `u`, records the string's digest
/// (`string_digest`) and ends the walk, at every length a piece cuts at; a
/// claim off by one is refused with 10c's class, for each string.
#[test]
fn a_strings_walk_is_step_10c_and_its_digest() {
    let mut rng = Rng::new(43);
    for (string, tag, class) in [
        (INPUT_STRING, tags::PUBLIC_INPUT_STREAM, INPUT),
        (OUTPUT_STRING, tags::PUBLIC_OUTPUT_STREAM, OUTPUT),
    ] {
        for len in [0, 1, 6, 7, 8, 13, 55, 56, 57, 448, 1000, 16_380] {
            let bytes: Vec<u8> = (0..len).map(|i| (i * 13 + 5) as u8).collect();
            let steps = words_steps(string, &bytes);
            let mut runner = walk(&mut rng, string, &bytes, Fp2::ZERO);
            runner.run(&steps).expect("the walk accepts its window");
            let blob: Batch<Fp2> = runner.blob();
            let mut seen = [Fp2::ONE; 9];
            seen[1..].copy_from_slice(&digest2(&string_digest(tag, &bytes)));
            assert_eq!(blob.strings[string as usize], seen, "{len}: the digest");
            assert_eq!(blob.pending, [Fp2::ZERO; 8], "{len}: the walk ended");
            assert!(runner.pending.is_empty());

            let mut runner = walk(&mut rng, string, &bytes, Fp2::ONE);
            let fail = runner.run(&steps).unwrap_err();
            assert_eq!(fail.class, class, "{len}: a claim not the window's");
        }
    }
}

/// A word that is not the window's is refused at 10c: one moved, one at or
/// above `2^32`, and a last word with a byte past the string's last lane.
#[test]
fn a_word_not_the_windows_is_refused() {
    let mut rng = Rng::new(44);
    let bytes: Vec<u8> = (0..61u32).map(|i| (i * 3 + 1) as u8).collect();
    let steps = words_steps(INPUT_STRING, &bytes);
    let edits: [(&str, Edit); 3] = [
        ("a word moved", |w| w[0] += 1),
        ("a word of 33 bits", |w| w[1] += 1 << 32),
        ("a byte past the last lane", |w| {
            let last = w.len() - 1;
            w[last] |= 1 << 24;
        }),
    ];
    for (what, edit) in edits {
        let mut steps = steps.clone();
        let target = if what == "a byte past the last lane" {
            steps.len() - 1
        } else {
            0
        };
        if let Step::Words { words, .. } = &mut steps[target] {
            edit(words);
        }
        let mut runner = walk(&mut rng, INPUT_STRING, &bytes, Fp2::ZERO);
        let fail = runner.run(&steps).unwrap_err();
        assert_eq!(fail.class, INPUT, "{what}");
    }
}
