//! W's statement check as an op list (`docs/spec/recursion.md` §6.7,
//! `recursion::ops::statement`): the node programs it runs under `Ops` are
//! the VM's unchanged, so the leaf's and the join's images, and so their
//! identities and `fam`, are main's.

use constants::K;
use recursion::class;
use recursion::classes::standard_pairs;
use recursion::programs::frame::{BASE, NODE};
use recursion::table::{join_table, Leaf};

/// **The leaf's and the join's images are main's.** Each image's length and
/// FNV-1a, as main (`222b04c`) builds them: what the RX back end emits of
/// every program W's statement check shares is unchanged.
#[test]
fn the_leaf_and_join_images_are_mains() {
    let pairs = standard_pairs();
    let leaf = Leaf::new(&pairs, K as usize).and_then(|l| recursion::table::table(&l));
    let nodes = Leaf::new(&class::config(), class::shape().unwrap().len()).unwrap();
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class::config().len()));
    let join = join_table(&nodes, &pairs, &configs);
    for (t, want) in [
        (leaf.unwrap(), (166_820_672, 0xf8e8_9c98_0151_996d)),
        (join.unwrap(), (155_969_736, 0x27a3_7caf_3756_7411)),
    ] {
        let image = recursion::image(&t);
        let fnv = image.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
            (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
        });
        assert_eq!((image.len(), fnv), want, "length and FNV-1a");
    }
}

// -- the statement check ---------------------------------------------------------------

#[path = "../../verifier-core/tests/common/mod.rs"]
mod vc;

use std::collections::BTreeSet;

use constants::memory::HALT_PC;
use constants::transcript_tags::{OPENING_BATCH, SETUP_COMMITMENT};
use constants::MAX_LAYER;
use constraints::PolyAddress;
use field::{Fp, Fp2};
use gkr::BaseLayer;
use gkr_verify::BoundaryFinals;
use poly::{MultilinearPoly, PolyBacking};
use recursion::ops::statement::{statement, Opening};
use recursion::ops::{self, Op, Ops};
use recursion::Builder;
use transcript::Suite;
use verifier_core::wrap::{IN_LANES, OUT_LANES};
use verifier_core::{
    batch_transcript, commitment_digest, derive_global_phase, identity_digest, key_path, key_root,
    shard_challenges, shard_transcript, verify_global_memory, verify_shard_local, BlockProof,
    ColumnClaims, OpeningBatch, PublicInputs, ShardProof, VerifyError, VerifyingKey,
};

/// Each shard's claims: its point and values.
type Claims = Vec<(Vec<Fp2>, Vec<Fp2>)>;

/// W's record, every lane zero: a record `Record::read` reads.
static RECORD: [u64; IN_LANES + OUT_LANES] = [0; IN_LANES + OUT_LANES];

/// `verify_block` at 256 up to its opening: B2, B3, B5, and B6's shards.
fn native(vk: &VerifyingKey, block: &BlockProof) -> Result<Claims, VerifyError> {
    let public = &block.statement;
    let glob = derive_global_phase(vk, public, MAX_LAYER)?;
    block.check(vk)?;
    verify_global_memory(vk, &glob, public, &block.shards)?;
    let claim = |c: ColumnClaims| (c.point, c.values);
    let local = |s| verify_shard_local(vk, &glob, s, public).map(claim);
    block.shards.iter().map(local).collect()
}

/// The list of `block`'s check, its data tape and what it hands Akita-G.
fn build(
    vk: &VerifyingKey,
    block: &BlockProof,
) -> Result<(Vec<Op>, Vec<u64>, Opening), VerifyError> {
    let mut o = Ops::new();
    let opening = statement(&mut o, vk, block)?;
    let data = o.data().to_vec();
    Ok((o.finish(), data, opening))
}

/// The list's claims' values, or where it refuses: at its plan or an op.
fn listed(vk: &VerifyingKey, block: &BlockProof) -> Result<Claims, String> {
    let (list, data, opening) = build(vk, block).map_err(|e| format!("plan: {e:?}"))?;
    let w = ops::eval(&list, &data, &RECORD).map_err(|r| format!("{r:?}"))?;
    let values = |xs: &[ops::X]| xs.iter().map(|&x| ops::value(&w, x)).collect();
    let claims = opening.shards.iter();
    Ok(claims
        .map(|s| (values(&s.point), values(&s.values)))
        .collect())
}

/// The fixture's key entered at `HALT_PC`, and a block of three padded
/// shards at 256 — the init window's and the two empty public windows' —
/// with zero finals: a run that halts at once, so the boundary reconciles,
/// but for what `moved` moves.
fn fixture(moved: fn(&mut PublicInputs)) -> (VerifyingKey, BlockProof) {
    let mut vk = vc::vk();
    vk.entry_pc = HALT_PC;
    let (code, c) = (vk.code_version, &vk.circuits);
    vk.identity = identity_digest(code, &vk.config, HALT_PC, &vk.setup_commitments, c);
    let mut public = vc::statement();
    public.input.clear();
    public.shard_counts[0] = 0;
    public.order.remove(1);
    public.memory_commitments.remove(1);
    public.boundary = BoundaryFinals {
        reg_ts: [0; 32],
        pc_ts: 0,
        reg_values: [0; 31],
    };
    moved(&mut public);
    let glob = derive_global_phase(&vk, &public, MAX_LAYER).expect("the fixture is a statement");
    let shard = |&f: &u32| {
        let c = vk.circuit(f).unwrap();
        let (a, witness) = (&c.artifact, vc::zeros(c, 1));
        let column = |(addr, &x)| {
            (
                addr,
                MultilinearPoly::new(PolyBacking::Fp(vec![x; 1 << a.trace_vars])),
            )
        };
        let base = BaseLayer::new(
            a.committed()
                .into_iter()
                .zip(&a.padding.row)
                .map(column)
                .collect(),
        );
        let (mut t, g, beta) = shard_transcript(Suite::P2BN254, glob.digest, f, 0, &witness);
        let challenges = shard_challenges(c, 0, &public.windows, &glob.memory, g, beta);
        let layers = gkr::forward(a, &base, &challenges);
        let gkr = gkr::prove(a, &layers, &challenges, &mut t);
        let top = layers.layers.last().unwrap();
        let outputs = a.outputs.iter().map(|o| match o {
            PolyAddress::Inner { offset, .. } => top[*offset as usize].get(0),
            other => panic!("{other}"),
        });
        let (outputs, global_digest) = (outputs.collect(), glob.digest);
        ShardProof {
            family: f,
            shard_index: 0,
            global_digest,
            witness_commitment: witness,
            outputs,
            gkr,
        }
    };
    let shards = public.order.iter().map(shard).collect();
    let openings = vec![OpeningBatch {
        start: 0,
        end: 3,
        opening: Default::default(),
    }];
    let config = vk.config.clone();
    (
        vk,
        BlockProof {
            config,
            statement: public,
            shards,
            openings,
        },
    )
}

/// **An honest block's check is `verify_block`'s up to its opening.** The
/// list accepts the block the native path accepts and hands Akita-G each
/// shard's claims as `verify_shard_local` makes them, and the batch
/// transcript `batch_transcript` makes after O1 and every O2.
#[test]
fn an_honest_check_is_verify_blocks_and_its_claims() {
    let (vk, block) = fixture(|_| {});
    let want = native(&vk, &block).expect("the native path accepts the fixture");
    assert_eq!(listed(&vk, &block), Ok(want));

    let public = &block.statement;
    let glob = derive_global_phase(&vk, public, MAX_LAYER).unwrap();
    let local = |s| verify_shard_local(&vk, &glob, s, public).unwrap().digest;
    let digests: Vec<_> = block.shards.iter().map(local).collect();
    let mut t = batch_transcript(Suite::P2BN254, glob.digest, 0, 3, &digests);
    let mut o = Ops::new();
    let mut opening = statement(&mut o, &vk, &block).unwrap();
    let c = o.challenge(&mut opening.sponge, OPENING_BATCH);
    let data = o.data().to_vec();
    let w = ops::eval(&o.finish(), &data, &RECORD).unwrap();
    assert_eq!(ops::value(&w, c), t.challenge(OPENING_BATCH));
}

type Twin = (&'static str, fn(&mut BlockProof));

/// **Tamper twins are refused alike.** Each twin of the honest block, a
/// lane of a proof or of the statement moved, is refused by the native path
/// and by the list, at its plan or at an op.
#[test]
fn tamper_twins_are_refused_by_both() {
    let (vk, honest) = fixture(|_| {});
    let twins: [Twin; 5] = [
        ("a GKR round", |b| {
            b.shards[0].gkr.layers[1].rounds[0][0] += Fp2::ONE
        }),
        ("a root", |b| b.shards[1].outputs[0] += Fp2::ONE),
        ("a final evaluation", |b| {
            b.shards[2].gkr.layers[0].final_evals[0] += Fp2::ONE
        }),
        ("a memory commitment", |b| {
            b.statement.memory_commitments[0].0[0][0] = Fp::ONE
        }),
        ("the exit status", |b| b.statement.exit_status = 1),
    ];
    for (name, tamper) in twins {
        let mut twin = honest.clone();
        tamper(&mut twin);
        let (native, listed) = (native(&vk, &twin), listed(&vk, &twin));
        assert!(
            native.is_err() && listed.is_err(),
            "{name}: {native:?}, {listed:?}"
        );
    }
    let (_, twin) = fixture(|p| p.boundary.reg_values[0] = 1);
    assert!(native(&vk, &twin).is_err(), "B5 alone, re-proved");
    assert!(listed(&vk, &twin).is_err(), "B5 alone, re-proved");
}

/// **The list holds every hint and every lane it takes.** The honest
/// witness with one hint — a quotient or an inverse — or one data lane moved
/// by one is refused: every seventh hint and fifth lane here, every one of
/// each in release.
#[test]
fn a_moved_hint_or_lane_is_refused() {
    let (vk, block) = fixture(|_| {});
    let (list, data, _) = build(&vk, &block).unwrap();
    let hints = (0..list.len()).filter(|&i| matches!(list[i], Op::Div(..) | Op::Inv(_)));
    for i in hints.step_by(7) {
        let moved = ops::eval_with(&list, &data, &RECORD, Some(i));
        assert!(moved.is_err(), "hint {i}, {:?}", list[i]);
    }
    for j in (0..data.len()).step_by(5) {
        let mut moved = data.clone();
        moved[j] += 1;
        assert!(ops::eval(&list, &moved, &RECORD).is_err(), "lane {j}");
    }
}

/// **W's key is the list's constants.** No lane of the data tape is one of
/// W's key's: its identity, its root `kt`, or a shard's setup digest or key
/// path. Closing's comparison of the identity and `kt` with `OPEN`'s, and
/// each `SHARD`'s check of its path's root against `kt`, fold away on them.
/// The list built for another key, a setup commitment no shard here reads
/// moved and so its root and identity, refuses the honest block.
#[test]
fn the_keys_lanes_are_constants_not_data() {
    let (vk, block) = fixture(|_| {});
    let (_, data, _) = build(&vk, &block).unwrap();
    let mut key: Vec<Fp> = vk.identity.0.to_vec();
    key.extend(key_root(&vk));
    for s in &block.shards {
        let j = (vk.config.families.iter()).position(|(f, _)| *f == s.family);
        let setup = &vk.setup_commitments[j.expect("a config family")];
        key.extend(commitment_digest(SETUP_COMMITMENT, setup));
        let path = key_path(&vk, s.family).expect("a key slot");
        key.extend(path.iter().flatten());
    }
    let tape: BTreeSet<u64> = data.iter().copied().collect();
    let taped: Vec<&Fp> = (key.iter())
        .filter(|x| **x != Fp::ZERO && tape.contains(&x.to_u64()))
        .collect();
    assert!(taped.is_empty(), "W's key's lanes on the tape: {taped:?}");

    let families = &vk.config.families;
    let unread = |j: &usize| block.shards.iter().all(|s| s.family != families[*j].0);
    let j = (0..families.len()).filter(unread).find(|&j| {
        let lanes = vk.setup_commitments[j].0.iter().flatten();
        lanes.count() > 0
    });
    let mut other = vk.clone();
    other.setup_commitments[j.expect("a family no shard here has")].0[0][0] += Fp::ONE;
    let (code, c, entry) = (other.code_version, &other.circuits, other.entry_pc);
    other.identity = identity_digest(code, &other.config, entry, &other.setup_commitments, c);
    assert!(key_root(&other) != key_root(&vk) && other.identity != vk.identity);
    assert!(native(&other, &block).is_err(), "the native path");
    let (list, data, _) = build(&other, &block).expect("the plan for another key");
    let refused = ops::eval(&list, &data, &RECORD).is_err();
    assert!(refused, "the list for another key");
}

/// **The list is the class's.** Two honest blocks, their memory commitments
/// apart and so every challenge, give one list file; their data tapes alone
/// differ.
#[test]
fn two_blocks_of_a_class_give_one_list() {
    let (vk, a) = fixture(|_| {});
    let (_, b) = fixture(|p| p.memory_commitments[2].0[0][0] = Fp::ONE);
    assert!(native(&vk, &b).is_ok(), "the second block is honest");
    let ((la, da, _), (lb, db, _)) = (build(&vk, &a).unwrap(), build(&vk, &b).unwrap());
    assert_eq!(ops::encode(&la), ops::encode(&lb));
    assert!(da.len() == db.len() && da != db);
    assert!(ops::eval(&lb, &db, &RECORD).is_ok());
}
