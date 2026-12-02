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
use recursion::programs::frame;
use recursion::programs::shard::run::{begin, claim_link, plan, shards, words_steps, Runner, Step};
use recursion::programs::shard::{
    self as sh, last_words, piece_words, Batch, Challenges, Literals, INPUT, INPUT_STRING, OUTPUT,
    OUTPUT_STRING, PUBLIC_VARS,
};
use recursion::{Builder, Lane, Ledger, Native, Saved, Tape};
use test_support::Rng;
use verifier_core::{
    batch_transcript, commitment_digest, derive_global_phase, identity_digest, public_io_words,
    record_link, shard_challenges, shard_transcript, statement_records, statement_shards,
    string_digest, verify_shard_local, Commitment, GlobalChallenges, Kind, PublicInputs, Setup,
    ShardProof, VerifyError, VerifyingKey, VmConfig, TRIVIAL_TS_WINDOW, ZERO_DIGEST,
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
/// prover in the shard's transcript; the statement's roots for its position
/// set to the proof's.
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
    let position = statement_shards(&vk.config, &public.shard_counts)
        .iter()
        .position(|s| *s == (f, index))
        .expect("a statement shard");
    public.memory_roots[position] = [outputs[0], outputs[1]];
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
    let node = shards(
        ledger(),
        vk,
        public,
        &glob,
        core::slice::from_ref(proof),
        position,
        &ZERO_DIGEST,
    )
    .map(|_| ())
    .map_err(|r| *r.class());
    (native, node)
}

fn digest2(d: &transcript::Digest) -> [Fp2; 8] {
    d.map(Fp2::from)
}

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
    let (batch, computed) = shards(
        ledger(),
        &vk,
        &public,
        &glob,
        core::slice::from_ref(&proof),
        0,
        &ZERO_DIGEST,
    )
    .expect("SHARD accepts");
    let s = &computed[0];
    assert_eq!(s.digest, digest2(&claims.digest), "S5");
    assert_eq!(s.point, claims.point, "u");
    assert_eq!(s.values, claims.values, "the values");

    let records = statement_records(&vk, &public);
    assert_eq!(
        batch.chain,
        digest2(&record_link(&ZERO_DIGEST, &records[0])),
        "h_1"
    );
    assert_eq!(batch.products, public.memory_roots[0], "the products");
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

    let t = batch_transcript(glob.digest, 0, 1, &[claims.digest], None);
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

/// **Step 10a is the record's.** A statement whose roots are not the proof's
/// is refused natively as `MemoryArgument`; `SHARD` accepts the shard, and its
/// record, which carries the proof's roots, is not the statement's: the chain
/// closing holds to `h_star` leaves it.
#[test]
fn step_10a_is_the_records() {
    let (vk, mut public, proof) = init();
    public.memory_roots[0][0] += Fp2::from(Fp::ONE);
    let glob = derive_global_phase(&vk, &public, 0).unwrap();
    assert_eq!(
        verify_shard_local(&vk, &glob, &proof, &public),
        Err(VerifyError::MemoryArgument(
            "the shard's roots are not the statement's"
        ))
    );
    let (batch, _) = shards(
        ledger(),
        &vk,
        &public,
        &glob,
        core::slice::from_ref(&proof),
        0,
        &ZERO_DIGEST,
    )
    .expect("SHARD defers 10a to the chain");
    let records = statement_records(&vk, &public);
    assert_ne!(
        batch.chain,
        digest2(&record_link(&ZERO_DIGEST, &records[0])),
        "the record is the proof's, not the statement's"
    );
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
    let steps = plan(&vk, &public, &glob, core::slice::from_ref(&proof), 0).unwrap();
    assert!(matches!(steps[..], [Step::Shard { .. }, Step::ShardEnd]));
    let mut runner = Runner::new(ledger(), begin(&vk.identity.0, &glob, [0, 1], &ZERO_DIGEST));
    assert_eq!(runner.at(), 6, "O1 is 6 lanes");
    let sponge = runner.blob().sponge;
    runner.step(&steps[0]).expect("SHARD");
    assert_eq!(runner.blob().sponge, sponge, "SHARD absorbs no O2");
    assert_eq!(
        runner.blob().stage,
        Fp2::from(Fp::from_u64(sh::stage::SHARD_END))
    );
    for at in [2, 4, 8] {
        let fail = runner.step_at(&steps[1], Some(at)).unwrap_err();
        assert_eq!(fail.class, frame::ORDER, "at {at}");
    }
    runner.step(&steps[1]).expect("the blob's own variant");
    assert_eq!(runner.at(), 8, "O2 is 10 lanes");
    assert!(
        runner.step(&steps[0]).is_err(),
        "a shard past the batch's end"
    );
}

/// `SHARD_END`'s order: a second `SHARD`, a `WORDS` or a `ROOT`-bound end
/// before the last `SHARD`'s O2 is refused, and a `SHARD_END` with no
/// `SHARD` before it; a pending state not its seal is refused as `BLOB`.
#[test]
fn shard_end_runs_after_each_shard_and_only_then() {
    let (vk, public, proof) = init();
    let glob = derive_global_phase(&vk, &public, 0).unwrap();
    let steps = plan(&vk, &public, &glob, core::slice::from_ref(&proof), 0).unwrap();
    let blob = begin(&vk.identity.0, &glob, [0, 2], &ZERO_DIGEST);

    // A SHARD_END with no SHARD before it: the stage is SHARDS.
    let mut runner = Runner::new(ledger(), blob.clone());
    let fail = runner.step(&steps[1]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "SHARD_END first");

    // Two SHARDs with no SHARD_END between: the stage is SHARD_END.
    let mut runner = Runner::new(ledger(), blob.clone());
    runner.step(&steps[0]).expect("SHARD");
    let fail = runner.step(&steps[0]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "SHARD twice");

    // A WORDS before the SHARD_END: the stage is SHARD_END.
    let words = words_steps(INPUT_STRING, b"seven b");
    let fail = runner.step(&words[0]).unwrap_err();
    assert_eq!(fail.class, frame::ORDER, "WORDS before SHARD_END");

    // A pending state not the one SHARD sealed.
    let mut tampered = Runner::new(ledger(), blob);
    tampered.step(&steps[0]).expect("SHARD");
    tampered.pending[3] += Fp::ONE;
    let fail = tampered.step(&steps[1]).unwrap_err();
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
        let mut blob = begin(&ZERO_DIGEST, &glob, [0, 4], &ZERO_DIGEST);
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
        // `B.pending`: after the head, `glob`, the two chains, the products,
        // the claims and the two strings.
        let at = 12 + 12 + 16 + 4 + 8 + 18;
        blob[at..at + 8].copy_from_slice(&verifier_core::seal(
            constants::recursion::seal::BATCH,
            &end,
        ));
        let mut runner = Runner::new(ledger(), blob.clone());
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
            let whole = batch_transcript(glob.digest, 0, 4, &digests, None);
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
            (after.a, after.b, after.s, after.chain, after.claims),
            (before.a, before.b, before.s, before.chain, before.claims),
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
    let mut batch = begin(&ZERO_DIGEST, &glob, [0, 1], &ZERO_DIGEST);
    // `B.pending`: after the head, `glob`, the two chains, the products,
    // the claims and the two strings.
    let at = 12 + 12 + 16 + 4 + 8 + 18;
    batch[at..at + 8].copy_from_slice(&verifier_core::seal(
        constants::recursion::seal::BATCH,
        &pending,
    ));
    let mut runner = Runner::new(ledger(), batch);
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
