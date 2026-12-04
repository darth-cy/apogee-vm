//! The K-shard pipeline end to end (`docs/spec/orchestration.md` §2–§4):
//! `#[ignore]`d for the dev server. A deployment at the standard pairs with
//! a small `K` and `F = 2`, so each block is several batches and the joins
//! nest; a server started over it; a workload of two `guests/addsub` blocks
//! proved by `host::prove_final` through both stages; and the final proof
//! verified under the deployment's admitted list, its count of blocks the
//! workload's.

use emulator::GuestIo;
use tree::{Deployment, Measured, Server, ServerParams, Sizes, LEAF_CLASS};

#[test]
#[ignore = "builds the standard deployment, starts a server and proves a two-block workload's whole tree: the dev server, --release --test-threads=1"]
fn a_small_workload_proves_and_verifies_end_to_end() {
    let pairs = recursion::classes::standard_pairs();
    let (k, f) = (4, 2);
    let threads = rayon::current_num_threads();
    // Placeholders: the run is one slot of each kind, whatever the
    // measured sizes would allow.
    let measured = Measured {
        threads,
        w1: 1,
        w: 1,
        h: 1,
        e: 1,
        d: 1,
        leaf_extra: 0,
        r_j: vec![1],
    };
    let sizes = Sizes::derive(&pairs, k, LEAF_CLASS, &measured)
        .unwrap_or_else(|e| panic!("the sizes: {e}"));
    let p = sizes.p;
    let deployment =
        Deployment::new(&pairs, k, f, sizes).unwrap_or_else(|e| panic!("the deployment: {e}"));
    let params = ServerParams {
        b: 1,
        s: 1,
        n_l: 1,
        s_l: 1,
        q: p,
        n_j: 1,
        s_j: 1,
        reserve: 1,
    };
    let server = Server::start(deployment, params).unwrap_or_else(|e| panic!("the server: {e}"));

    let elf = test_support::guest_elf("addsub");
    let setup = host::setup(&elf, &server.deployment().params())
        .unwrap_or_else(|e| panic!("addsub at the standard heights: {e}"));
    let io = GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    };
    let setups = [&setup, &setup];
    let ios = [io.clone(), io];
    let proof = host::prove_final(&server, &setups, &ios)
        .unwrap_or_else(|e| panic!("the final proof: {e}"));
    let blocks = proof
        .verify(&server.deployment().admitted())
        .unwrap_or_else(|e| panic!("verify_final: {e:?}"));
    assert_eq!(blocks, 2, "the final proof's count of blocks");
    for r in &proof.report {
        eprintln!("{r:?}");
    }
}
