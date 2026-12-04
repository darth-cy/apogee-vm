//! The server's parts on their own: the handover queue
//! (`docs/spec/orchestration.md` §4.2), the claims' one record (§3.1, §4.3),
//! the startup check (§4.4) and the deployment's parameters and record (§1.5,
//! §4.6).

use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use field::Fp;
use tree::{
    check, check_parameters, claims::Storage, Claims, ClaimsError, DeploymentError, Halt,
    JobRecord, Queue, RecordError, ServerParams, Sizes, StartError,
};
use verifier_core::{claim_link, BlockClaim, ProgramIdentity, ZERO_DIGEST};

const WAIT: Duration = Duration::from_secs(20);

fn claim(b: u64) -> BlockClaim {
    let mut id = ZERO_DIGEST;
    id[0] = Fp::from_u64(b + 1);
    let mut io = ZERO_DIGEST;
    io[1] = Fp::from_u64(3 * b + 7);
    BlockClaim {
        identity: ProgramIdentity(id),
        io,
    }
}

/// **A batch over `P` is refused as it is handed over**, a sizing error,
/// never a wait, even with the queue empty (§4.2).
#[test]
fn a_batch_over_p_is_refused_at_once() {
    let q: Queue<u32> = Queue::new(100, 40, 1, false);
    assert_eq!(
        q.hand_over((0, 0), 41, 1),
        Err(Halt::Sizing {
            size: 41,
            bound: 40
        })
    );
    assert_eq!(q.hand_over((0, 0), 40, 1), Ok(()));
}

/// **Freed bytes go to the oldest waiting batch first** (§4.2): with the
/// queue full, a younger batch that would fit waits behind an older one that
/// does not, and is admitted only after it; the queue never holds more than
/// `Q`; a leaf takes the oldest batch.
#[test]
fn the_oldest_waiting_batch_is_admitted_first() {
    let q: Arc<Queue<&'static str>> = Arc::new(Queue::new(10, 10, 3, true));
    q.hand_over((2, 0), 8, "young, in").unwrap();
    let (tx, rx) = mpsc::channel();
    // An older batch of 6 waits: 8 + 6 > 10.
    let older = {
        let (q, tx) = (Arc::clone(&q), tx.clone());
        thread::spawn(move || {
            q.hand_over((0, 0), 6, "old").unwrap();
            tx.send("old").unwrap();
        })
    };
    thread::sleep(Duration::from_millis(50));
    // A younger batch of 2 would fit beside the 8, but waits behind it.
    let younger = {
        let (q, tx) = (Arc::clone(&q), tx.clone());
        thread::spawn(move || {
            q.hand_over((1, 0), 2, "young, waiting").unwrap();
            tx.send("young").unwrap();
        })
    };
    thread::sleep(Duration::from_millis(50));
    assert!(
        rx.try_recv().is_err(),
        "nothing is admitted past the waiting old batch"
    );
    // A leaf takes the 8: the old batch is admitted, then the younger, as
    // the queue's log records; their threads may report in either order.
    assert_eq!(q.take().unwrap(), ((2, 0), "young, in"));
    let mut woke = [
        rx.recv_timeout(WAIT).unwrap(),
        rx.recv_timeout(WAIT).unwrap(),
    ];
    woke.sort_unstable();
    assert_eq!(woke, ["old", "young"]);
    older.join().unwrap();
    younger.join().unwrap();
    assert_eq!(q.log().unwrap(), vec![(2, 0), (0, 0), (1, 0)]);
    assert!(q.max_used() <= 10);
    // Oldest first out.
    assert_eq!(q.take().unwrap().0, (0, 0));
    assert_eq!(q.take().unwrap().0, (1, 0));
}

/// **No block slot takes a new block while a hand-over waits** (§4.2), and
/// a stop ends every wait: a hand-over's, a take's and a block slot's.
#[test]
fn a_waiting_hand_over_holds_new_blocks_and_a_stop_ends_every_wait() {
    let q: Arc<Queue<u8>> = Arc::new(Queue::new(4, 4, 5, false));
    assert_eq!(q.next_block(), Some(0));
    q.hand_over((0, 0), 4, 0).unwrap();
    let waiter = {
        let q = Arc::clone(&q);
        thread::spawn(move || q.hand_over((0, 1), 4, 1))
    };
    thread::sleep(Duration::from_millis(50));
    let (tx, rx) = mpsc::channel();
    let slot = {
        let q = Arc::clone(&q);
        thread::spawn(move || tx.send(q.next_block()).unwrap())
    };
    thread::sleep(Duration::from_millis(50));
    assert!(
        rx.try_recv().is_err(),
        "a new block waits while a hand-over does"
    );
    q.stop();
    assert_eq!(waiter.join().unwrap(), Err(Halt::Stopped));
    assert_eq!(rx.recv_timeout(WAIT).unwrap(), None);
    slot.join().unwrap();
    assert_eq!(q.take(), None);
}

/// **The leaves drain the queue and end once every block has** (§4.2).
#[test]
fn leaves_end_once_every_block_has_and_the_queue_is_empty() {
    let q: Arc<Queue<u8>> = Arc::new(Queue::new(8, 8, 1, false));
    let leaf = {
        let q = Arc::clone(&q);
        thread::spawn(move || {
            let mut n = 0;
            while q.take().is_some() {
                n += 1;
            }
            n
        })
    };
    assert_eq!(q.next_block(), Some(0));
    for j in 0..5 {
        q.hand_over((0, j), 8, 0).unwrap();
    }
    q.block_ended();
    assert_eq!(leaf.join().unwrap(), 5);
    assert_eq!(q.next_block(), None);
}

/// **Each claim is persisted once, at its place, and streamed in order**
/// (§3.1, §4.3): a second write refused, a missing one named, and the chain's
/// value before each block the one-pass recomputation. The run's own
/// temporary storage is gone once its last holder drops.
#[test]
fn the_claims_record_is_written_once_and_streamed() {
    let storage = Storage::temp().unwrap();
    let dir = storage.dir().to_path_buf();
    let claims = Claims::create(&storage, 5).unwrap();
    for b in [3, 0, 4, 1] {
        claims.write(b, &claim(b)).unwrap();
    }
    assert!(matches!(
        claims.write(3, &claim(3)),
        Err(ClaimsError::Twice { block: 3 })
    ));
    assert!(matches!(
        claims.write(5, &claim(5)),
        Err(ClaimsError::Outside { block: 5 })
    ));
    assert_eq!(claims.missing(), Some(2));
    assert!(matches!(
        claims.chain(),
        Err(ClaimsError::Missing { block: 2 })
    ));
    claims.write(2, &claim(2)).unwrap();
    assert_eq!(claims.missing(), None);
    let streamed: Vec<BlockClaim> = claims.stream().unwrap().map(Result::unwrap).collect();
    assert_eq!(streamed, (0..5).map(claim).collect::<Vec<_>>());
    let chain = claims.chain().unwrap();
    let mut h = ZERO_DIGEST;
    for b in 0..5 {
        assert_eq!(chain.before(b).unwrap(), h);
        h = claim_link(&h, &claim(b));
    }
    assert_eq!(chain.end(), h);
    drop((claims, chain));
    assert!(dir.exists());
    drop(storage);
    assert!(!dir.exists());
}

fn sizes() -> Sizes {
    Sizes {
        threads: 8,
        w1: 100,
        w: 200,
        h: 10,
        e: 1_000,
        o_k: 500,
        p: 300,
        r_l: vec![2_000, 2_500],
        r_j: vec![3_000, 3_500],
        d: 400,
    }
}

fn params() -> ServerParams {
    ServerParams {
        b: 2,
        s: 2,
        n_l: 2,
        s_l: 1,
        q: 600,
        n_j: 2,
        s_j: 2,
        reserve: 500,
    }
}

/// **The startup check** (§4.4): each stage held to the whole machine on its
/// own, `Q ≥ P`, `reserve ≥ D`, a size measured where the parameters read
/// one, a pool no larger than the sizes', and every count at least 1.
#[test]
fn the_startup_check_accepts_and_refuses() {
    let (s, p) = (sizes(), params());
    // RAM_slot = 1000 + max(2·100, 2·200 + 2·4·10 + 500) = 1980.
    assert_eq!(s.ram_slot(4, 2), Some(1_980));
    // Stage 1: 2·1980 + 600 + 2·2000 + 500 = 9060; stage 2: 2·3500 + 500.
    assert_eq!(check(&s, 4, &p, 9_060, 8), Ok(()));
    assert_eq!(
        check(&s, 4, &p, 9_059, 8),
        Err(StartError::Stage1 {
            need: Some(9_060),
            memory: 9_059
        })
    );
    let wide = ServerParams {
        n_j: 3,
        ..p.clone()
    };
    assert_eq!(
        check(&s, 4, &wide, 10_000, 8),
        Err(StartError::Stage2 {
            need: Some(11_000),
            memory: 10_000
        })
    );
    let short = ServerParams {
        q: 299,
        ..p.clone()
    };
    assert_eq!(
        check(&s, 4, &short, u64::MAX, 8),
        Err(StartError::Queue { q: 299, p: 300 })
    );
    let thin = ServerParams {
        reserve: 399,
        ..p.clone()
    };
    assert_eq!(
        check(&s, 4, &thin, u64::MAX, 8),
        Err(StartError::Reserve {
            reserve: 399,
            d: 400
        })
    );
    let far = ServerParams {
        s_l: 3,
        ..p.clone()
    };
    assert_eq!(
        check(&s, 4, &far, u64::MAX, 8),
        Err(StartError::Unmeasured { size: "R_L", s: 3 })
    );
    assert_eq!(
        check(&s, 4, &p, u64::MAX, 9),
        Err(StartError::Threads {
            pool: 9,
            measured: 8
        })
    );
    let none = ServerParams {
        n_l: 0,
        ..p.clone()
    };
    assert_eq!(
        check(&s, 4, &none, u64::MAX, 8),
        Err(StartError::Zero("n_L"))
    );
    // A slot past u64 does not fit.
    let huge = Sizes { e: u64::MAX, ..s };
    assert!(matches!(
        check(&huge, 4, &p, u64::MAX, 8),
        Err(StartError::Stage1 { need: None, .. })
    ));
}

/// **A deployment's parameters** (§1.5): a family named twice, a window
/// family missing, the public pair off `2^12`, `K` out of range and `F`
/// below 2 refused before any table; and **a job's record** held to the
/// deployment's list, `K` and `F`, in that order (§4.6).
#[test]
fn a_deployments_parameters_and_its_record() {
    let pairs = recursion::classes::standard_pairs();
    assert_eq!(check_parameters(&pairs, 32, 4), Ok(()));
    let mut twice = pairs.clone();
    twice.push(pairs[0]);
    assert_eq!(
        check_parameters(&twice, 32, 4),
        Err(DeploymentError::Twice { family: pairs[0].0 })
    );
    let no_window: Vec<_> = pairs
        .iter()
        .copied()
        .filter(|&(f, _)| f != constants::family::ZERO_WINDOWS)
        .collect();
    assert_eq!(
        check_parameters(&no_window, 32, 4),
        Err(DeploymentError::Window {
            family: constants::family::ZERO_WINDOWS
        })
    );
    let public: Vec<_> = pairs
        .iter()
        .map(|&(f, h)| match f == constants::family::PUBLIC_INPUT {
            true => (f, 1 << 16),
            false => (f, h),
        })
        .collect();
    assert_eq!(
        check_parameters(&public, 32, 4),
        Err(DeploymentError::Public {
            family: constants::family::PUBLIC_INPUT,
            height: 1 << 16
        })
    );
    assert_eq!(
        check_parameters(&pairs, 0, 4),
        Err(DeploymentError::Batch { k: 0 })
    );
    assert_eq!(
        check_parameters(&pairs, verifier_core::MAX_BATCH_SHARDS + 1, 4),
        Err(DeploymentError::Batch {
            k: verifier_core::MAX_BATCH_SHARDS + 1
        })
    );
    assert_eq!(
        check_parameters(&pairs, 32, 1),
        Err(DeploymentError::FanIn { f: 1 })
    );

    let id = ProgramIdentity(ZERO_DIGEST);
    let record = JobRecord {
        admitted: vec![id, id],
        k: 32,
        f: 4,
    };
    assert_eq!(record.check(&[id, id], 32, 4), Ok(()));
    assert_eq!(record.check(&[id], 32, 4), Err(RecordError::Admitted));
    assert_eq!(record.check(&[id, id], 16, 4), Err(RecordError::Batch));
    assert_eq!(record.check(&[id, id], 32, 6), Err(RecordError::FanIn));
}
