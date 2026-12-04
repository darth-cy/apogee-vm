//! The tree proved (`docs/spec/orchestration.md` §2–§4), `#[ignore]`d for
//! the dev server. Stage E's checks (the recursion design's §10): a block in
//! four batches closed by one join over their leaves, and 64 blocks
//! aggregated to one final proof by `host::prove_final`. Each a final proof
//! that `verify_final` accepts with every block's claim, in submission
//! order.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use emulator::GuestIo;
use prover::ProverSetup;
use recursion::class::Class;
use tree::{Closing, Deployment, FinalProof, Job, JobReport, Leaf, NodeSetup, Options};
use verifier_core::{BlockClaim, Profile, ProgramIdentity, VerifyError};

/// `setup`'s statement over `io` as a profile: every family of its config
/// at its count (`Profile::of`).
fn profile_of(setup: &ProverSetup, io: &GuestIo) -> Profile {
    let archive = common::archive_of(&setup.program, io);
    let counts = prover::statement_inputs(setup, &archive)
        .expect("the statement")
        .shard_counts;
    Profile::of(&setup.vk.config, &counts)
}

/// The claim a final proof lists for `io` under `setup`: its identity, and
/// the digest of the input and the journal its execution leaves.
fn claim_of(setup: &ProverSetup, io: &GuestIo) -> BlockClaim {
    let e = emulator::run(&setup.program.image, io).expect("the guest runs");
    assert_eq!(e.exit_code, 0);
    BlockClaim {
        identity: setup.vk.identity,
        io: transcript::io_digest(&e.io.input, &e.io.output),
    }
}

/// What every final proof here is held to: `verify_final` under
/// `admitted`, the deployment's list, accepts it with `claims`, and so it
/// does once written and read back. A caller's list is its own: one without
/// the top's identity refuses it (F1), and the deployment's in another
/// order too (F2), whatever list the prover ran under.
fn holds_the_final_proof(
    fin: &FinalProof,
    admitted: &[ProgramIdentity],
    claims: &[BlockClaim],
    stem: &str,
) {
    assert_eq!(fin.claims, claims, "every block's claim, in order");
    assert_eq!(fin.verify(admitted).as_deref(), Ok(claims), "verify_final");
    let others: Vec<ProgramIdentity> = admitted
        .iter()
        .copied()
        .filter(|&id| id != fin.vk.identity)
        .collect();
    assert!(
        matches!(fin.verify(&others), Err(VerifyError::Statement(_))),
        "a caller's list without the top's identity (F1)"
    );
    if admitted.len() > 1 {
        let reversed: Vec<ProgramIdentity> = admitted.iter().rev().copied().collect();
        assert!(
            matches!(fin.verify(&reversed), Err(VerifyError::Statement(_))),
            "the deployment's list in another order (F2)"
        );
    }
    let dir = std::env::temp_dir().join("apogee-tree-final");
    fin.write(&dir, stem).expect("written");
    let (vk, public, block, read) =
        verifier::proof_archive::read_final(&dir, stem).expect("read back");
    let mut accepted = Vec::new();
    let streamed = read.inspect(|c| {
        if let Ok(c) = c {
            accepted.push(*c);
        }
    });
    let n = verifier::verify_final(admitted, &vk, &block, &public, streamed)
        .unwrap_or_else(|e| panic!("the archive is a final proof: {e}"));
    assert_eq!(n as usize, claims.len());
    assert_eq!(accepted, claims);
}

/// What the report says, for the measurement (E8).
fn report(what: &str, fin: &FinalProof) {
    let count = |rank: u8| {
        let ended = |r: &&JobReport| r.job.rank() == rank && !r.requeued;
        fin.report.iter().filter(ended).count()
    };
    let top = fin
        .report
        .iter()
        .filter_map(|r| r.job.layer())
        .max()
        .unwrap_or(0);
    let wall = fin.report.iter().map(|r| r.end_ns).max().unwrap_or(0) as f64 / 1e9;
    println!(
        "{what}: {wall:.1} s; {} blocks, {} leaves, {} joins, top layer {top}",
        count(3),
        count(2),
        count(1)
    );
}

/// **A block in four batches closes** (the design's §10, stage E): the
/// add/sub statement in `N20` with its own profile on the menu, cut a shard
/// a batch (`ALONE` under the profile's shape) and proved by `tree::prove`
/// under the deployment's default, pinned planning at six: one block job, a
/// leaf a batch, each starting as its batch and the ones before it have
/// opened, and one join of the four, the level's end, which opens `ctx1`
/// before the first and closes the block after the last; its final proof
/// lists the block's claim.
#[test]
#[ignore = "K-shard stage 3/4: proves the add/sub statement (3.9 GB), sets up N20's image and proves five N20 nodes, an N20 node is about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn a_block_in_four_batches_closes() {
    let setup = common::setup();
    let io = common::empty_io();
    let deployment = Deployment::new(&[Class::N20], &[(profile_of(&setup, &io), Class::N20)])
        .unwrap_or_else(|e| panic!("{e}"));
    let nodes = NodeSetup::new(&deployment).unwrap_or_else(|e| panic!("{e}"));
    let options = Options::machine();
    let fin = tree::prove(&nodes, &[(&setup, &io)], &nodes.record(), &options)
        .unwrap_or_else(|e| panic!("{e}"));
    report("a block in four batches", &fin);

    let jobs: Vec<&Job> = fin.report.iter().map(|r| &r.job).collect();
    let leaves: Vec<&Job> = jobs
        .iter()
        .copied()
        .filter(|j| matches!(j, Job::Leaf { .. }))
        .collect();
    assert_eq!(leaves.len(), 4, "a leaf a batch");
    assert!(leaves.iter().all(|j| matches!(
        j,
        Job::Leaf {
            class: Class::N20,
            leaf: Leaf::Batch(_)
        }
    )));
    let joins: Vec<&Job> = jobs
        .iter()
        .copied()
        .filter(|j| matches!(j, Job::Join { .. }))
        .collect();
    assert_eq!(joins.len(), 1, "one join");
    let Job::Join {
        class,
        layer,
        children,
        closes,
    } = joins[0]
    else {
        unreachable!()
    };
    assert_eq!((*class, *layer, children.len()), (Class::N20, 2, 4));
    assert_eq!(
        closes,
        &[Closing {
            block: 0,
            first: 0,
            last: 3
        }]
    );
    let claims = [claim_of(&setup, &io)];
    holds_the_final_proof(&fin, &deployment.admitted(), &claims, "four-batches");
}

/// **64 blocks aggregate** (the design's §10, stage E): `guests/public-io`
/// over 64 distinct advices, each block one batch under its profile, proved
/// by `host::prove_final` in a deployment of `N20`, their profiles' leaf
/// class, and `N22`, at this machine's options and the deployment's
/// default, pinned planning: a leaf a block, joins of six over consecutive
/// proofs. Its final proof lists the 64 claims in submission order.
#[test]
#[ignore = "K-shard stage 3/4: proves guests/public-io 64 times (a 2^20 statement each), sets up N20's and N22's images and proves about 70 nodes: the dev server, hours, --test-threads=1"]
fn sixty_four_blocks_aggregate() {
    let setup = common::public_io_setup();
    let ios: Vec<GuestIo> = (0..64u8)
        .map(|i| {
            let advice: Vec<u8> = (0..64u8)
                .map(|j| j.wrapping_mul(37).wrapping_add(i))
                .collect();
            common::public_io_io(&advice)
        })
        .collect();
    let mut profiles: Vec<(Profile, Class)> = Vec::new();
    for io in &ios {
        let p = (profile_of(&setup, io), Class::N20);
        if !profiles.contains(&p) {
            profiles.push(p);
        }
    }
    let deployment =
        Deployment::new(&[Class::N20, Class::N22], &profiles).unwrap_or_else(|e| panic!("{e}"));
    let setups: Vec<&ProverSetup> = vec![&setup; ios.len()];
    let fin =
        host::prove_final(&setups, &ios, &deployment).unwrap_or_else(|e| panic!("64 blocks: {e}"));
    report("64 blocks", &fin);
    let claims: Vec<BlockClaim> = ios.iter().map(|io| claim_of(&setup, io)).collect();
    holds_the_final_proof(&fin, &deployment.admitted(), &claims, "sixty-four");
}
