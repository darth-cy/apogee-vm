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
    batch_transcript, commitment_digest, derive_global_phase, identity_digest, key_root,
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
    let block = block(&vk, public, |c| vc::zeros(c, 1));
    (vk, block)
}

/// `public`'s block at 256 under `vk`: a padded shard a position, proved
/// honestly, its witness commitment `witness` of its circuit.
fn block(
    vk: &VerifyingKey,
    public: PublicInputs,
    witness: impl Fn(&FamilyCircuit) -> Commitment,
) -> BlockProof {
    let glob = derive_global_phase(vk, &public, MAX_LAYER).expect("the fixture is a statement");
    let shard = |&f: &u32| {
        let c = vk.circuit(f).unwrap();
        let (a, witness) = (&c.artifact, witness(c));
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
        end: public.order.len() as u32,
        opening: Default::default(),
    }];
    BlockProof {
        config: vk.config.clone(),
        statement: public,
        shards,
        openings,
    }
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
/// and by the list, at its plan or at an op, as W's whole list keeps it
/// (`read`) as well.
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
        assert!(whole(&vk, &twin).is_err(), "{name}: the whole list");
    }
    let (_, twin) = fixture(|p| p.boundary.reg_values[0] = 1);
    assert!(native(&vk, &twin).is_err(), "B5 alone, re-proved");
    assert!(listed(&vk, &twin).is_err(), "B5 alone, re-proved");
    assert!(whole(&vk, &twin).is_err(), "B5 alone, the whole list");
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
/// The identity and the setup digests are looked for on the tape by value.
/// `kt` and the paths cannot be: the list seals its key tree with its own
/// sponge, so their values differ from `key_root`'s and `key_path`'s. The
/// tape's length holds them off it instead: `kt` back on the tape adds its
/// 8 lanes, and a shard's path its 48. The list built for another key, a
/// setup commitment no shard here reads moved and so its root and
/// identity, refuses the honest block.
#[test]
fn the_keys_lanes_are_constants_not_data() {
    let (vk, block) = fixture(|_| {});
    let (_, data, _) = build(&vk, &block).unwrap();
    let mut key: Vec<Fp> = vk.identity.0.to_vec();
    for s in &block.shards {
        let j = (vk.config.families.iter()).position(|(f, _)| *f == s.family);
        let setup = &vk.setup_commitments[j.expect("a config family")];
        key.extend(commitment_digest(SETUP_COMMITMENT, setup));
    }
    let tape: BTreeSet<u64> = data.iter().copied().collect();
    let taped: Vec<&Fp> = (key.iter())
        .filter(|x| **x != Fp::ZERO && tape.contains(&x.to_u64()))
        .collect();
    assert!(taped.is_empty(), "W's key's lanes on the tape: {taped:?}");
    assert_eq!(data.len(), 2_908, "the data tape's lanes");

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

// -- W's whole list -----------------------------------------------------------------

mod canon;
mod whole;

use constants::family::POSEIDON2_ROUNDS as ROUNDS;
use constraints::family_circuit;
use recursion::ops::X;
use verifier_core::{Commitment, FamilyCircuit};

/// The list with what Akita-G reads of the statement in W's whole list
/// standing in as checks every value passes, each read held equal to
/// itself: the batch transcript's next challenge, each shard's claims and
/// commitment lanes, and the record's `ρ*` and `s*`; marked W's whole check
/// (`Ops::whole`) where `whole`. The list's builder, the list recorded.
fn reading(vk: &VerifyingKey, block: &BlockProof, whole: bool) -> Result<Ops, VerifyError> {
    let mut o = Ops::new();
    if whole {
        o.whole();
    }
    let mut opening = statement(&mut o, vk, block)?;
    let mut reads = vec![o.challenge(&mut opening.sponge, OPENING_BATCH)];
    for s in &opening.shards {
        reads.extend(s.point.iter().chain(&s.values));
        reads.extend(s.memory.iter().chain(&s.witness).map(|&w| X([w, 0])));
    }
    reads.extend(opening.record.rho.iter().chain([&opening.record.s]));
    for x in reads {
        let d = o.sub(x, x);
        o.assert_zero(d, VerifyError::Malformed("a read"));
    }
    Ok(o)
}

/// [`reading`]'s list as [`Ops::finish`] leaves it, and its data tape.
fn read(
    vk: &VerifyingKey,
    block: &BlockProof,
    whole: bool,
) -> Result<(Vec<Op>, Vec<u64>), VerifyError> {
    let o = reading(vk, block, whole)?;
    let data = o.data().to_vec();
    Ok((o.finish(), data))
}

/// `block`'s whole list over its own data tape: `()`, or where it refuses.
fn whole(vk: &VerifyingKey, block: &BlockProof) -> Result<(), String> {
    let (list, data) = read(vk, block, true).map_err(|e| format!("plan: {e:?}"))?;
    ops::eval(&list, &data, &RECORD)
        .map(|_| ())
        .map_err(|r| format!("{r:?}"))
}

/// **W's whole list drops only what no check needs** (`Ops::whole`). With
/// Akita-G's reads standing in, it keeps every equality and every lane, on
/// the same data tape; drops blob seals the node programs run again, whose
/// digests only the record the list holds takes, but holds every quotient
/// it reads; is its class's; and accepts the honest block, and refuses
/// every seventh hint and fifth lane moved by one.
#[test]
fn the_whole_list_drops_only_what_no_check_needs() {
    let (vk, block) = fixture(|_| {});
    let (list, data) = read(&vk, &block, false).unwrap();
    let (whole, wdata) = read(&vk, &block, true).unwrap();
    assert_eq!(data, wdata, "one data tape");
    let count = |l: &[Op], f: fn(&Op) -> bool| l.iter().filter(|&op| f(op)).count();
    let equal: fn(&Op) -> bool = |op| matches!(op, Op::Equal(..));
    let lane: fn(&Op) -> bool = |op| matches!(op, Op::Input(_) | Op::Record(_));
    let perm: fn(&Op) -> bool = |op| matches!(op, Op::Perm(..));
    assert_eq!(count(&whole, equal), count(&list, equal), "every equality");
    assert_eq!(count(&whole, lane), count(&list, lane), "every lane");
    assert!(count(&whole, perm) < count(&list, perm), "seals run again");
    let held = whole::quotients_held(&whole);
    assert!(held.as_ref().is_ok_and(|&n| n > 0), "{held:?}");
    assert_eq!(ops::decode(&ops::encode(&whole)).as_ref(), Some(&whole));
    assert!(ops::eval(&list, &data, &RECORD).is_ok());
    assert!(ops::eval(&whole, &data, &RECORD).is_ok());

    let (_, other) = fixture(|p| p.memory_commitments[2].0[0][0] = Fp::ONE);
    let (other, odata) = read(&vk, &other, true).unwrap();
    assert_eq!(ops::encode(&other), ops::encode(&whole), "the class's list");
    assert!(odata != data && ops::eval(&whole, &odata, &RECORD).is_ok());

    let hints = (0..whole.len()).filter(|&i| matches!(whole[i], Op::Div(..) | Op::Inv(_)));
    for i in hints.step_by(7) {
        let moved = ops::eval_with(&whole, &data, &RECORD, Some(i));
        assert!(moved.is_err(), "hint {i}, {:?}", whole[i]);
    }
    for j in (0..data.len()).step_by(5) {
        let mut moved = data.clone();
        moved[j] += 1;
        assert!(ops::eval(&whole, &moved, &RECORD).is_err(), "lane {j}");
    }
}

/// **The pruning pass drops a check below `p` only with its reduction.**
/// In the statement's list, Akita-G's reads standing in, the wrap step's
/// pruning pass (`Ops::whole`) drops what no check needs, the hashes
/// (seals) of blobs the node programs make again among it, and with it the
/// reductions no kept op reads: their quotients' and remainders' checks,
/// 582 of each, and 232 of the 339 checks below `p` tied to a reduction,
/// each on a value no kept op reads (`canon`). It drops no other check
/// below `p`. The wrap step's full-size list holds a statement's check as
/// well, and the heavy test (`tests/wrap.rs`) holds it to the same.
#[test]
fn the_pruning_pass_drops_a_check_below_p_only_with_its_reduction() {
    use canon::Kind::{BelowP, Quotient, Remainder};
    let (vk, block) = fixture(|_| {});
    let (c, _) = canon::Canon::of(reading(&vk, &block, true).unwrap());
    print!("{c}");
    assert_eq!(c.below_p, [3_437, 3_205], "checks below p");
    let tied = c.tied_below_p;
    assert_eq!(tied, [339, 107], "checks below p tied to a reduction");
    let dropped = [
        (BelowP, 232, 232),
        (Quotient, 582, 582),
        (Remainder, 582, 582),
    ];
    assert_eq!(
        c.dropped(),
        dropped,
        "range checks dropped: kind, all, tied"
    );
    c.hold();
}

/// A commitment of `shape`'s shape, its lanes `from`, `from + 1` and on.
fn counted(shape: &Commitment, from: u64) -> Commitment {
    let mut next = from..;
    let lanes = |s: &Vec<Fp>| {
        s.iter()
            .map(|_| Fp::from_u64(next.next().unwrap()))
            .collect()
    };
    Commitment(shape.0.iter().map(lanes).collect())
}

/// The fixture's statement with a shard of `POSEIDON2_ROUNDS` at `2^12`
/// rows, which has witness columns and no lookup: four padded shards, the
/// init window's, the rounds', whose `SHARD` reads witness lanes, and the
/// two empty public windows'; every memory and witness commitment's lanes
/// apart from each other and from the rest of the tape.
fn witnessed() -> (VerifyingKey, BlockProof) {
    let mut vk = vc::vk();
    let c = family_circuit(ROUNDS, 12).unwrap();
    vk.config.families.push((ROUNDS, 1 << 12));
    vk.setup_commitments.push(vc::zeros(&c, 2));
    vk.circuits.push(c);
    vk.entry_pc = HALT_PC;
    let (code, c) = (vk.code_version, &vk.circuits);
    vk.identity = identity_digest(code, &vk.config, HALT_PC, &vk.setup_commitments, c);
    let mut public = vc::statement();
    public.input.clear();
    public.shard_counts[0] = 0;
    public.shard_counts.push(1);
    public.order[1] = ROUNDS;
    public.memory_commitments[1] = vc::memory_zeros(ROUNDS, 12);
    for (i, m) in public.memory_commitments.iter_mut().enumerate() {
        *m = counted(m, (i as u64 + 1) << 40);
    }
    public.boundary = BoundaryFinals {
        reg_ts: [0; 32],
        pc_ts: 0,
        reg_values: [0; 31],
    };
    let witness = |c: &FamilyCircuit| counted(&vc::zeros(c, 1), u64::from(c.family + 9) << 40);
    let block = block(&vk, public, witness);
    (vk, block)
}

/// **The commitments' lanes are bound in W's whole list.** With a shard
/// whose `SHARD` absorbs its witness commitment's lanes before its
/// GKR pass draws its challenges, and whose digest of them only a seal the
/// whole list drops takes, Akita-G's reads standing in: the honest block is
/// accepted by the list and the whole list, which holds every quotient it
/// reads; and each lane of a witness or memory commitment moved by one is
/// refused by both.
#[test]
fn the_commitments_lanes_are_bound_in_the_whole_list() {
    let (vk, block) = witnessed();
    let native = native(&vk, &block);
    assert!(
        native.is_ok(),
        "the native path accepts the block: {native:?}"
    );
    let (list, data) = read(&vk, &block, false).unwrap();
    let (whole, wdata) = read(&vk, &block, true).unwrap();
    assert_eq!(data, wdata, "one data tape");
    assert!(ops::eval(&list, &data, &RECORD).is_ok());
    assert!(ops::eval(&whole, &data, &RECORD).is_ok());
    let held = whole::quotients_held(&whole);
    assert!(held.as_ref().is_ok_and(|&n| n > 0), "{held:?}");

    let at = |c: &Commitment| {
        let lanes: Vec<u64> = c.0.iter().flatten().map(|x| x.to_u64()).collect();
        match whole::find(&data, &lanes)[..] {
            [j] => Some(j..j + lanes.len()),
            _ => None,
        }
    };
    let mut moved = Vec::new();
    for s in &block.shards {
        if s.witness_commitment.0.iter().any(|c| !c.is_empty()) {
            moved.extend(at(&s.witness_commitment).expect("its witness lanes, once"));
        }
    }
    assert!(!moved.is_empty(), "the rounds shard's witness lanes");
    for c in &block.statement.memory_commitments {
        moved.extend(at(c).expect("its memory lanes, once"));
    }
    for j in moved {
        let mut data = data.clone();
        data[j] += 1;
        assert!(ops::eval(&list, &data, &RECORD).is_err(), "lane {j}");
        assert!(
            ops::eval(&whole, &data, &RECORD).is_err(),
            "lane {j}, the whole list"
        );
    }
}
