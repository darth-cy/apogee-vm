//! A server (`docs/spec/orchestration.md` §4): one deployment on one
//! machine, its parameters held to the machine once as it starts, its
//! workloads run one stage at a time; the real jobs ([`Work`] over the block
//! prover and the node provers); and the final proof it answers with.

use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use emulator::GuestIo;
use std::io::{self, Read, Write};

use prover::{BatchReady, Handover, Limits, ProverError, ProverSetup, SizeOf, StreamingReport};
use recursion::NodeProof;
use verifier::proof_archive::{write_final, FinalPaths};
use verifier_core::{
    BlockClaim, BlockProof, ClosingInputs, NodeInput, ProgramIdentity, PublicInputs, VerifyError,
    VerifyingKey, ZERO_DIGEST,
};
use verifier_core::{NodeJournal, NodeLists};

use crate::claims::{get_bytes, put_bytes, ClaimStream, Claims, Storage, Stored};
use crate::deployment::{Deployment, JobRecord};
use crate::fixed::Join;
use crate::queue::Halt;
use crate::run::{
    run, BlockDone, Closing, JobReport, NodeError, Out, RunParams, TreeError, Work,
    MAX_WORKLOAD_BLOCKS,
};
use crate::sizes::{check, ServerParams, StartError};

/// A server's node setups (`docs/spec/orchestration.md` §2.1, §4.4): each
/// class's `recursion::NodeSetup`, built once as the server starts, and the
/// admitted list.
pub struct NodeSetup {
    pub leaf: recursion::NodeSetup,
    pub join: recursion::NodeSetup,
    pub admitted: Vec<ProgramIdentity>,
}

impl NodeSetup {
    /// The deployment's two node setups, each from its class's table: heavy.
    pub fn new(deployment: &Deployment) -> Result<NodeSetup, recursion::ProveError> {
        Ok(NodeSetup {
            leaf: recursion::NodeSetup::new(deployment.leaf.table.clone())?,
            join: recursion::NodeSetup::new(deployment.join.table.clone())?,
            admitted: deployment.admitted(),
        })
    }
}

/// A server: one deployment on one machine (`docs/spec/orchestration.md`
/// §4).
pub struct Server {
    deployment: Deployment,
    params: ServerParams,
    nodes: NodeSetup,
    /// Where its runs keep their storage: a temporary directory of each run's
    /// own where `None`.
    storage: Option<PathBuf>,
    /// Held for a workload's whole run: one stage at a time, across
    /// workloads as within one (§4.3).
    busy: Mutex<()>,
}

impl Server {
    /// Start a server of `deployment` under `params` (§4.4): the machine's
    /// memory read once, the startup check held at its pool's threads, then
    /// the two node setups built. Refused, [`StartError`], where a stage does
    /// not fit the machine on its own, `Q < P`, `reserve < D`, a size is not
    /// measured where the parameters read it, the pool is larger than the
    /// sizes', or the memory does not read.
    pub fn start(deployment: Deployment, params: ServerParams) -> Result<Server, StartError> {
        let memory = prover::machine_memory().ok_or(StartError::Memory)?;
        check(
            &deployment.sizes,
            deployment.k,
            &params,
            memory,
            rayon::current_num_threads(),
        )?;
        let nodes = NodeSetup::new(&deployment).map_err(|e| StartError::Nodes(e.to_string()))?;
        // Each setup's key's identity held to the deployment's (§2.1).
        for (setup, deployed) in [
            (&nodes.leaf, &deployment.leaf),
            (&nodes.join, &deployment.join),
        ] {
            if setup.identity() != deployed.identity {
                return Err(StartError::Nodes(format!(
                    "{}'s setup has another identity than the deployment's",
                    deployed.class.name()
                )));
            }
        }
        Ok(Server {
            deployment,
            params,
            nodes,
            storage: None,
            busy: Mutex::new(()),
        })
    }

    /// It, its runs keeping their storage under `dir`.
    pub fn with_storage(self, dir: &Path) -> Server {
        Server {
            storage: Some(dir.to_path_buf()),
            ..self
        }
    }

    pub fn deployment(&self) -> &Deployment {
        &self.deployment
    }

    pub fn params(&self) -> &ServerParams {
        &self.params
    }

    /// Prove `blocks` to one final proof under `record` (§4.6): the record
    /// held to the deployment first, [`TreeError::Record`]; then the
    /// workload's length, [`TreeError::Empty`] or [`TreeError::Workload`];
    /// then each block's config held to the supported pairs,
    /// [`TreeError::Unsupported`]; all before any job. Then the two stages
    /// and `Final` ([`run`]), the workload waiting, holding nothing, while
    /// another runs.
    pub fn prove(
        &self,
        blocks: &[(&ProverSetup, &GuestIo)],
        record: &JobRecord,
    ) -> Result<FinalProof, TreeError> {
        let d = &self.deployment;
        record
            .check(&d.admitted(), d.k, d.f)
            .map_err(TreeError::Record)?;
        let n = blocks.len() as u64;
        if n == 0 {
            return Err(TreeError::Empty);
        }
        if n > MAX_WORKLOAD_BLOCKS {
            return Err(TreeError::Workload { blocks: n });
        }
        for (b, (setup, _)) in blocks.iter().enumerate() {
            if let Err((family, height)) = d.supports(&setup.vk.config) {
                return Err(TreeError::Unsupported {
                    block: b as u64,
                    family,
                    height,
                });
            }
        }
        let _one_at_a_time = self.busy.lock().unwrap_or_else(|e| e.into_inner());
        let storage = match &self.storage {
            Some(dir) => Storage::at(dir),
            None => Storage::temp(),
        }
        .map_err(|e| TreeError::Storage(e.to_string()))?;
        let work = Proving {
            server: self,
            blocks,
            record,
        };
        let params = RunParams {
            b: self.params.b,
            n_l: self.params.n_l,
            q: self.params.q,
            p: d.sizes.p,
            n_j: self.params.n_j,
            f: d.f,
            log: false,
        };
        let done = run(&work, n, &params, &storage)?;
        let mut proof = done.output;
        proof.report = done.report;
        proof.begun = done.begun;
        Ok(proof)
    }
}

/// The real jobs of a server's run.
struct Proving<'a> {
    server: &'a Server,
    blocks: &'a [(&'a ProverSetup, &'a GuestIo)],
    record: &'a JobRecord,
}

/// The block prover's hook into the run (`docs/spec/orchestration.md` §2,
/// §4.2): it stamps each batch with its block's place, carries the
/// deployment's `O_K` and `P`, and hands the batch to the queue.
struct ServerHook<'o> {
    out: &'o mut (dyn Out<BatchReady> + Send),
    block: u64,
    limits: Limits,
}

impl Handover for ServerHook<'_> {
    fn limits(&self) -> Limits {
        self.limits
    }

    fn handover(&mut self, mut batch: BatchReady) -> Result<(), ProverError> {
        batch.block = self.block;
        let (j, bytes) = (batch.batch, batch.bytes());
        self.out
            .hand_over(j, bytes, batch)
            .map_err(|halt| match halt {
                Halt::Sizing { size, bound } => ProverError::Sizing {
                    batch: j,
                    of: SizeOf::Batch,
                    size,
                    bound,
                },
                // The run set this error aside for its cause.
                Halt::Stopped => {
                    ProverError::Batch("the run stopped: the batch is not handed over".into())
                }
            })
    }
}

impl Proving<'_> {
    /// A block's key by its handle, the key's identity: what a leaf and a
    /// join load within their own allowance (`docs/spec/orchestration.md`
    /// §2, "What is resident").
    fn key(&self, handle: ProgramIdentity) -> Result<&VerifyingKey, NodeError> {
        self.blocks
            .iter()
            .map(|(setup, _)| &setup.vk)
            .find(|vk| vk.identity == handle)
            .ok_or(NodeError::Key(handle.0))
    }
}

impl Work for Proving<'_> {
    type Batch = BatchReady;
    type Closing = (ClosingInputs, ProgramIdentity);
    type Proof = NodeProof;
    type Final = FinalProof;

    fn block(
        &self,
        block: u64,
        out: &mut (dyn Out<BatchReady> + Send),
    ) -> Result<BlockDone<Self::Closing>, ProverError> {
        let (setup, io) = self.blocks[block as usize];
        let d = &self.server.deployment;
        let mut hook = ServerHook {
            out,
            block,
            limits: Limits {
                opening: Some(d.sizes.o_k),
                batch: Some(d.sizes.p),
            },
        };
        let summary =
            prover::prove_block_streaming(setup, io, d.k, self.server.params.s, &mut hook, 0)?;
        // What a join's closing reads of the block once its positions are
        // gone (`docs/spec/orchestration.md` §2): its header, its config the
        // key's, and `z_n`.
        Ok(BlockDone {
            closing: (summary.closing, summary.key),
            claim: BlockClaim {
                identity: summary.claim.0,
                io: summary.claim.1,
            },
            batches: summary.batches as u64,
            paused: summary.report.paused,
        })
    }

    /// The leaf over one handed-over batch (`docs/spec/orchestration.md`
    /// §2.1): its block's key found by the batch's handle, the leaf proved
    /// over the batch at layer 1 and verified.
    fn leaf(&self, block: u64, _batch: usize, item: BatchReady) -> Result<NodeProof, NodeError> {
        let vk = self.key(item.key)?;
        let _ = block;
        let batch = recursion::node::run::LeafBatch::of_handoff(vk, &item);
        recursion::prove_leaf(
            &self.server.nodes.leaf,
            &self.server.nodes.admitted,
            &[recursion::node::run::Item::Batch(batch)],
            self.server.params.s_l,
        )
        .map_err(NodeError::Prove)
    }

    /// The join over its children (`docs/spec/orchestration.md` §2.1, §3.1):
    /// each child's block verified whole under its class's key, at its
    /// layer; its lists taken; and each block it closes closed from its
    /// closing inputs, its key found by its handle, after the claims chain's
    /// value before it.
    fn join(
        &self,
        join: &Join,
        children: Vec<NodeProof>,
        closings: Vec<Closing<Self::Closing>>,
    ) -> Result<NodeProof, NodeError> {
        use recursion::node::run::{Child, Closing as Closes, Item, LeafBatch};
        let nodes = &self.server.nodes;
        let mut items = Vec::with_capacity(children.len());
        for child in &children {
            let layer = child.journal.layer;
            let vk = match layer {
                1 => nodes.leaf.vk(),
                _ => nodes.join.vk(),
            };
            let refused = |e| NodeError::Prove(recursion::ProveError::Verify(e));
            let batch = LeafBatch::of_node(vk, &child.block, layer).map_err(refused)?;
            let public = child.public();
            let input = NodeInput::from_bytes(&public.input)
                .map_err(|why| refused(VerifyError::Statement(why)))?;
            items.push(Item::Child(Child {
                batch,
                closing: ClosingInputs::of(public),
                input,
                journal: child.journal.clone(),
                segments: child.lists.segments.clone(),
            }));
        }
        let mut closes = Vec::with_capacity(closings.len());
        for c in &closings {
            closes.push(Closes {
                vk: self.key(c.inputs.1)?,
                inputs: c.inputs.0.clone(),
                h_before: c.chain,
            });
        }
        let input = NodeInput {
            layer: join.layer,
            admitted: nodes.admitted.clone(),
        };
        recursion::prove_join(&nodes.join, &input, &items, &closes, self.server.params.s_j)
            .map_err(NodeError::Prove)
    }

    fn finish(&self, top: NodeProof, claims: &Arc<Claims>) -> Result<FinalProof, TreeError> {
        let vk = self.server.nodes.join.vk().clone();
        verifier::verify_final(
            &self.record.admitted,
            &vk,
            &top.block,
            top.public(),
            &first(claims)?,
        )
        .map_err(TreeError::Final)?;
        Ok(FinalProof {
            vk,
            block: top.block,
            claims: Arc::clone(claims),
            record: self.record.clone(),
            report: Vec::new(),
            begun: Instant::now(),
        })
    }
}

/// The claims' first, from their record: a final proof's one claim.
fn first(claims: &Claims) -> Result<BlockClaim, TreeError> {
    match claims.stream()?.next() {
        Some(Ok(claim)) => Ok(claim),
        _ => Err(TreeError::Storage(
            "the claims' record holds no claim".into(),
        )),
    }
}

fn invalid(why: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, why)
}

/// A node proof in storage: its block and its lists, its journal beside
/// them; what its readers, a join and `Final`, read. Its rows and report are
/// measurements, which storage does not keep.
impl Stored for NodeProof {
    fn store(&self, out: &mut dyn Write) -> io::Result<()> {
        put_bytes(out, &self.block.to_bytes())?;
        put_bytes(out, &self.lists.to_bytes())?;
        put_bytes(out, &self.journal.to_bytes())
    }

    fn restore(input: &mut dyn Read) -> io::Result<NodeProof> {
        let block = BlockProof::from_bytes(&get_bytes(input)?).map_err(invalid)?;
        let lists = NodeLists::from_bytes(&get_bytes(input)?).map_err(invalid)?;
        let journal = NodeJournal::from_bytes(&get_bytes(input)?).map_err(invalid)?;
        Ok(NodeProof {
            block,
            lists,
            journal,
            rows: Default::default(),
            report: StreamingReport::default(),
        })
    }
}

/// A block's closing inputs and its key's handle in storage.
impl Stored for (ClosingInputs, ProgramIdentity) {
    fn store(&self, out: &mut dyn Write) -> io::Result<()> {
        put_bytes(out, &self.0.to_bytes())?;
        let key = BlockClaim {
            identity: self.1,
            io: ZERO_DIGEST,
        };
        put_bytes(out, &key.to_bytes())
    }

    fn restore(input: &mut dyn Read) -> io::Result<(ClosingInputs, ProgramIdentity)> {
        let inputs = ClosingInputs::from_bytes(&get_bytes(input)?).map_err(invalid)?;
        let key = BlockClaim::from_bytes(&get_bytes(input)?).map_err(invalid)?;
        Ok((inputs, key.identity))
    }
}

/// A final proof (`docs/spec/proof.md` §10.4), as a server's run ends: the
/// top's key and block, and the claims by their record in storage, read in
/// order and never held whole; the record it was proved under and what each
/// job took.
///
/// It carries no admitted list to be verified under: whoever accepts it
/// verifies it under its own ([`FinalProof::verify`]).
pub struct FinalProof {
    pub vk: VerifyingKey,
    pub block: BlockProof,
    claims: Arc<Claims>,
    pub record: JobRecord,
    pub report: Vec<JobReport>,
    /// The instant its report's times count from.
    pub begun: Instant,
}

impl FinalProof {
    /// Its statement, the top block's own.
    pub fn public(&self) -> &PublicInputs {
        self.block.statement()
    }

    /// The claims, streamed from their record in submission order.
    pub fn claims(&self) -> Result<ClaimStream, TreeError> {
        Ok(self.claims.stream()?)
    }

    /// `verify_final` under `admitted`, the caller's trusted identities from a
    /// channel the prover does not control, over the first claim of their
    /// record, a final proof's one: 1 where it accepts.
    pub fn verify(&self, admitted: &[ProgramIdentity]) -> Result<u32, VerifyError> {
        let claim = first(&self.claims)
            .map_err(|_| VerifyError::Statement("the claims' record does not read"))?;
        verifier::verify_final(admitted, &self.vk, &self.block, self.public(), &claim).map(|()| 1)
    }

    /// Its four files under `dir` (`verifier::proof_archive::write_final`),
    /// the first claim of their record its `.claims`.
    pub fn write(&self, dir: &Path, stem: &str) -> Result<FinalPaths, String> {
        let claim = first(&self.claims).map_err(|e| e.to_string())?;
        write_final(dir, stem, &self.vk, &self.block, &claim)
    }
}
