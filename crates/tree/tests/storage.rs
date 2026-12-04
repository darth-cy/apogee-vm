//! **Node proofs live in storage, not in memory** (`docs/spec/orchestration.md`
//! §4.3): each leaf and join writes its proof to the run's storage and frees
//! it, and a join loads its children's from there. So the node proofs
//! resident at once are bounded by the slots — a leaf slot's one, a join
//! slot's children and its own, `Final`'s top — whatever the workload's leaf
//! count; and storage is empty once the final proof is made.

use std::io::{self, Read, Write};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use field::Fp;
use prover::ProverError;
use tree::{
    run, BlockDone, Claims, Closing, Join, NodeError, Out, RunParams, Storage, Stored, TreeError,
    Work,
};
use verifier_core::{BlockClaim, ProgramIdentity, ZERO_DIGEST};

/// The node proofs' bytes alive now, and the most at once.
static LIVE: AtomicU64 = AtomicU64::new(0);
static MOST: AtomicU64 = AtomicU64::new(0);

/// A heavy stand-in node proof: its run and a payload, counted while it is
/// alive.
struct Heavy {
    covers: [u64; 2],
    payload: Vec<u8>,
}

impl Heavy {
    fn new(covers: [u64; 2], size: usize) -> Heavy {
        let now = LIVE.fetch_add(size as u64, Ordering::SeqCst) + size as u64;
        MOST.fetch_max(now, Ordering::SeqCst);
        Heavy {
            covers,
            payload: vec![7; size],
        }
    }
}

impl Drop for Heavy {
    fn drop(&mut self) {
        LIVE.fetch_sub(self.payload.len() as u64, Ordering::SeqCst);
    }
}

fn read_u64(input: &mut dyn Read) -> io::Result<u64> {
    let mut b = [0u8; 8];
    input.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

impl Stored for Heavy {
    fn store(&self, out: &mut dyn Write) -> io::Result<()> {
        out.write_all(&self.covers[0].to_le_bytes())?;
        out.write_all(&self.covers[1].to_le_bytes())?;
        out.write_all(&(self.payload.len() as u64).to_le_bytes())?;
        out.write_all(&self.payload)
    }

    fn restore(input: &mut dyn Read) -> io::Result<Heavy> {
        let covers = [read_u64(input)?, read_u64(input)?];
        let size = read_u64(input)? as usize;
        let mut h = Heavy::new(covers, size);
        input.read_exact(&mut h.payload)?;
        Ok(h)
    }
}

struct Unit;

impl Stored for Unit {
    fn store(&self, _: &mut dyn Write) -> io::Result<()> {
        Ok(())
    }

    fn restore(_: &mut dyn Read) -> io::Result<Unit> {
        Ok(Unit)
    }
}

/// Blocks of `batches` batches each; every node proof `size` bytes.
struct Many {
    batches: u64,
    size: usize,
}

fn claim(b: u64) -> BlockClaim {
    let mut id = ZERO_DIGEST;
    id[3] = Fp::from_u64(b + 1);
    BlockClaim {
        identity: ProgramIdentity(id),
        io: ZERO_DIGEST,
    }
}

impl Work for Many {
    type Batch = ();
    type Closing = Unit;
    type Proof = Heavy;
    type Final = u64;

    fn block(
        &self,
        b: u64,
        out: &mut (dyn Out<()> + Send),
    ) -> Result<BlockDone<Unit>, ProverError> {
        for j in 0..self.batches as usize {
            out.hand_over(j, 1, ())
                .map_err(|h| ProverError::Batch(format!("{h:?}")))?;
        }
        Ok(BlockDone {
            closing: Unit,
            claim: claim(b),
            batches: self.batches,
            paused: 0,
        })
    }

    fn leaf(&self, b: u64, j: usize, _: ()) -> Result<Heavy, NodeError> {
        let leaf = b * self.batches + j as u64;
        Ok(Heavy::new([leaf, leaf + 1], self.size))
    }

    fn join(
        &self,
        join: &Join,
        children: Vec<Heavy>,
        _: Vec<Closing<Unit>>,
    ) -> Result<Heavy, NodeError> {
        assert_eq!(children.first().unwrap().covers[0], join.covers[0]);
        assert_eq!(children.last().unwrap().covers[1], join.covers[1]);
        Ok(Heavy::new(join.covers, self.size))
    }

    fn finish(&self, top: Heavy, claims: &Arc<Claims>) -> Result<u64, TreeError> {
        assert_eq!(top.covers[0], 0);
        Ok(claims.stream()?.count() as u64)
    }
}

#[test]
fn resident_node_proofs_are_bounded_by_the_slots() {
    let size = 1 << 16;
    let (blocks, batches) = (60u64, 5u64);
    let params = RunParams {
        b: 3,
        n_l: 2,
        q: 4,
        p: 1,
        n_j: 2,
        f: 3,
        log: false,
    };
    let storage = Storage::temp().unwrap();
    let work = Many { batches, size };
    let done = run(&work, blocks, &params, &storage).unwrap();
    assert_eq!(done.output, blocks);
    let leaves = blocks * batches;
    // A leaf slot's proof as it is stored; a join slot's children and its
    // own; `Final`'s top.
    let bound =
        (params.n_l as u64 + params.n_j as u64 * (u64::from(params.f) + 1) + 1) * size as u64;
    let most = MOST.load(Ordering::SeqCst);
    assert!(
        most <= bound,
        "{most} node bytes resident at once, past the slots' {bound}"
    );
    assert!(
        bound < leaves * size as u64 / 10,
        "the bound is the slots', not the leaves'"
    );
    assert_eq!(LIVE.load(Ordering::SeqCst), 0);
    // Every stored proof and closing was taken by its reader.
    let nodes = storage.dir().join("nodes");
    assert_eq!(std::fs::read_dir(nodes).unwrap().count(), 0);
}
