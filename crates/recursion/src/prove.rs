//! A node's proof, `docs/spec/orchestration.md` §2.1: a class's node set up
//! once ([`NodeSetup`]: its table, its image read and derived, the prover's
//! setup), then each node of it planned and proved: the native run laid out
//! against the table (`docs/spec/recursion.md` §6.5), the image run over the
//! plan's advice padded to the class's `k` windows ([`io`]) and proved as
//! one batch under the class's node shape at the node's layer, its journal
//! read back from the proved statement, then verified at its layer: a
//! leaf's at layer 1 ([`prove_leaf`]), a join's above ([`prove_join`]).
//!
//! A node proof is what its parent takes over (`docs/spec/proof.md` §10.5):
//! its block, whose statement's input is the node's `NodeInput` and whose
//! output is its `NodeJournal`, and the lists beside it ([`NodeProof`]).
//!
//! [`prove_final`] is one block's final proof (`docs/spec/proof.md` §10.4),
//! proved step by step: the block, a leaf a batch, the joins of the fixed
//! tree ([`crate::fixed`]) level by level, then the final check.

use std::fmt;
use std::sync::OnceLock;

use constants::{K, MAX_LAYER};
use emulator::GuestIo;
use loader::LoaderError;
use program::ProgramError;
use prover::{Program, ProverError, ProverSetup, StreamingReport};
use verifier_core::wrap::Record;
use verifier_core::{
    BlockClaim, BlockProof, ClosingInputs, Kind, NodeInput, ProgramIdentity, PublicInputs,
    SetupClaim, VerifyError, VerifyingKey, ZERO_DIGEST,
};
use verifier_core::{NodeJournal, NodeLists};

use crate::class::{self, Rows};
use crate::classes::standard_pairs;
use crate::fixed::{FixedTree, Proof};
use crate::node::run::{Child, Closing, Item, LeafBatch};
use crate::plan::{plan, plan_wrap, Plan, PlanError};
use crate::programs::frame::{BASE, NODE};
use crate::table::{join_table, wrap_table, Leaf, Table};

/// A class's node as it is proved (`docs/spec/orchestration.md` §2.1 step
/// 2), built once a class: its table at its menu, where the plan finds each
/// call's program; the class's node shape; and its image's prover setup,
/// whose key's identity is the class's in an admitted list.
pub struct NodeSetup {
    pub table: Table,
    /// `𝔫`, the class's node shape ([`class::shape`]), which every node of it
    /// is proved under (`docs/spec/orchestration.md` §1.1).
    pub shape: Vec<Kind>,
    pub setup: ProverSetup,
}

impl NodeSetup {
    /// `table`'s node: its image ([`crate::image::image`]) read, derived at
    /// its class's heights, its config held to the class's R-profile
    /// (`docs/spec/recursion.md` §2.1), and set up for proving. Heavy: the key
    /// commits every setup column of the image.
    pub fn new(table: Table) -> Result<NodeSetup, ProveError> {
        let image = loader::load_elf(&crate::image::image(&table)).map_err(ProveError::Load)?;
        let class = table.class;
        let (tables, config) =
            program::decode_program(&image, &class.params()).map_err(ProveError::Derive)?;
        if config.families != class.config() {
            return Err(ProveError::Config);
        }
        let shape = class.profile().shape().ok_or(ProveError::Config)?;
        let setup = ProverSetup::new(Program {
            image,
            tables,
            config,
        })
        .map_err(ProveError::Prover)?;
        Ok(NodeSetup {
            table,
            shape,
            setup,
        })
    }

    /// Its key, which a parent verifies its proofs under.
    pub fn vk(&self) -> &VerifyingKey {
        &self.setup.vk
    }

    /// Its identity (`docs/spec/program.md` §8): what an admitted list holds
    /// for the class.
    pub fn identity(&self) -> ProgramIdentity {
        self.setup.vk.identity
    }
}

/// A node's proof (`docs/spec/orchestration.md` §2.1 step 4,
/// `docs/spec/proof.md` §10.5): its block, the lists beside it, its journal
/// as the proved statement holds it, and what proving it took.
#[derive(Clone, Debug)]
pub struct NodeProof {
    /// The node's block, proved at its layer as one batch under its class's
    /// node shape: its statement's input the node's `NodeInput`, its output
    /// the journal.
    pub block: BlockProof,
    /// Its block claims and open segments, in item order
    /// (`docs/spec/recursion.md` §1.2): the native run's, which the journal's
    /// counts and chains hold.
    pub lists: NodeLists,
    /// The journal, read back from the statement's output: the native run's.
    pub journal: NodeJournal,
    /// The RX rows its calls took, every slot's frame row among `RX_IO`'s
    /// (`crate::plan::Plan::rows`).
    pub rows: Rows,
    /// What the prover measured of the node's block: a measurement, never an
    /// input.
    pub report: StreamingReport,
}

impl NodeProof {
    /// Its statement, the block's own.
    pub fn public(&self) -> &PublicInputs {
        self.block.statement()
    }

    /// `verify_block` of its block under `vk`, its class's key, at the
    /// journal's layer, which is its input's (`docs/spec/proof.md` §6): its
    /// own opening's setup claims, each held to the key's setup there.
    pub fn verify(&self, vk: &VerifyingKey) -> Result<Vec<SetupClaim>, VerifyError> {
        verifier::verify_block(vk, &self.block, self.block.statement(), self.journal.layer)
    }
}

/// Why a node was not proved, or a final proof ([`prove_final`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The class's image does not load.
    Load(LoaderError),
    /// It does not derive: among the refusals, an RX family's table at or
    /// above its height (`RxTableTooShort`).
    Derive(ProgramError),
    /// It derives another config than the class's R-profile, or the class
    /// has no node shape.
    Config,
    /// No plan of the items (`docs/spec/recursion.md` §6.5): the native run
    /// refused them, a batch off the class's menu among them, or they are
    /// beyond the class's capacity, or a call's program is not in its table.
    /// No VM ran.
    Plan(PlanError),
    /// The prover refused: the image's registration, or the node's block, or
    /// a final proof's block.
    Prover(ProverError),
    /// The proved statement's output is not the native run's journal: the
    /// node's RX programs and the native back end disagree
    /// (`docs/spec/recursion.md` §6.6 item 2).
    Journal,
    /// The node's block is refused at its layer, or a child's as its join
    /// reads it, or a final proof by `verifier::verify_final`.
    Verify(VerifyError),
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            ProveError::Load(e) => write!(f, "the node's image does not load: {e:?}"),
            ProveError::Derive(e) => write!(f, "the node's image does not derive: {e}"),
            ProveError::Config => write!(
                f,
                "the node's image derives another config than its R-profile"
            ),
            ProveError::Plan(e) => write!(f, "no plan of the node's items: {e:?}"),
            ProveError::Prover(e) => write!(f, "the block does not prove: {e:?}"),
            ProveError::Journal => write!(f, "the node's proved journal is not its native run's"),
            ProveError::Verify(e) => write!(f, "the proof is refused: {e}"),
        }
    }
}

impl std::error::Error for ProveError {}

/// What the host hands the executor for a node over `plan`
/// (`docs/spec/orchestration.md` §1.1, `docs/spec/recursion.md` §2.4): the
/// bytes of its public input, `input`, and the plan's payload padded with
/// zeros to exactly the class's `k` windows, [`class::ADVICE_BYTES`], so that
/// its statement counts `k` `ADVICE_WINDOWS` shards whatever the node reads.
/// The executor writes word 0, the payload's length, itself.
pub fn io(input: &NodeInput, plan: &Plan) -> GuestIo {
    GuestIo {
        input: input.to_bytes(),
        advice: padded(plan, class::ADVICE_BYTES),
    }
}

/// `plan`'s advice padded to `bytes`, its class's windows.
fn padded(plan: &Plan, bytes: u64) -> Vec<u8> {
    let full = usize::try_from(bytes).expect("the advice fits memory");
    assert!(
        plan.advice.len() <= full,
        "a plan's advice is within the class's windows"
    );
    let mut advice = Vec::with_capacity(full);
    advice.extend_from_slice(&plan.advice);
    advice.resize(full, 0);
    advice
}

/// The node of `node`'s class under `input` over `items`, proved
/// (`docs/spec/orchestration.md` §2.1): the plan, `crate::plan`, refused
/// before any VM runs as the plan refuses; the class's image over [`io`],
/// proved by `prove_block_streaming` at `max_in_flight` in one batch, its
/// node shape `𝔫` being at most `K` positions, at `input.layer`; and the
/// journal read back from the proved statement, held to the native run's.
///
/// The proof is not verified here: a caller that hands it on unverified
/// trusts the RX programs to be the native back end's, which the journal's
/// equality checks only at the journal. [`prove_leaf`] verifies.
fn prove_node(
    node: &NodeSetup,
    input: &NodeInput,
    items: &[Item],
    max_in_flight: usize,
) -> Result<NodeProof, ProveError> {
    let plan = plan(&node.table, input, items).map_err(ProveError::Plan)?;
    prove_planned(node, input, plan, max_in_flight)
}

/// A join (`docs/spec/orchestration.md` §2.1, §3.1): the node of `node`'s
/// class, a join's table (`table::join_table`), at `input`'s layer over its
/// children `items`, closing the blocks of `closings` in block order
/// (`docs/spec/recursion.md` §4.4); proved by the one proving path, then its
/// block verified at its layer, so that a join that does not verify is
/// [`ProveError::Verify`] and never handed on.
pub fn prove_join(
    node: &NodeSetup,
    input: &NodeInput,
    items: &[Item],
    closings: &[crate::node::run::Closing],
    max_in_flight: usize,
) -> Result<NodeProof, ProveError> {
    let plan =
        crate::plan::plan_join(&node.table, input, items, closings).map_err(ProveError::Plan)?;
    let proof = prove_planned(node, input, plan, max_in_flight)?;
    proof.verify(node.vk()).map_err(ProveError::Verify)?;
    Ok(proof)
}

/// A node proved over its `plan`, its advice padded to the class's windows,
/// its journal read back from the proved statement and held to the native
/// run's.
fn prove_planned(
    node: &NodeSetup,
    input: &NodeInput,
    plan: crate::plan::Plan,
    max_in_flight: usize,
) -> Result<NodeProof, ProveError> {
    let io = io(input, &plan);
    let mut batches = prover::Collect::default();
    let summary =
        prover::prove_block_streaming(&node.setup, &io, max_in_flight, &mut batches, input.layer)
            .map_err(ProveError::Prover)?;
    let block = batches.into_block(&summary);
    let report = summary.report;
    let journal =
        NodeJournal::from_bytes(&block.statement().output).map_err(|_| ProveError::Journal)?;
    if Some(&journal) != plan.run.journal.as_ref() {
        return Err(ProveError::Journal);
    }
    Ok(NodeProof {
        block,
        lists: plan.run.lists,
        journal,
        rows: plan.rows,
        report,
    })
}

/// A leaf (`docs/spec/orchestration.md` §2.1, §3.1): the node of `node`'s
/// class at layer 1 admitting `admitted`, over `items` — base blocks whole
/// and opening batches of them, a closing's `Open` and `Close` — proved by
/// `prove_node`, then its block verified at layer 1 (`verify_block`, which
/// holds its own opening's setup claims), so that a leaf that does not
/// verify is [`ProveError::Verify`] and never handed on. Its journal's
/// claims, segments and setup claim are its items', which a caller holds to
/// theirs (`verifier_core::close_segments`, `check_setup_claim`).
pub fn prove_leaf(
    node: &NodeSetup,
    admitted: &[ProgramIdentity],
    items: &[Item],
    max_in_flight: usize,
) -> Result<NodeProof, ProveError> {
    let input = NodeInput {
        layer: 1,
        admitted: admitted.to_vec(),
    };
    let proof = prove_node(node, &input, items, max_in_flight)?;
    proof.verify(node.vk()).map_err(ProveError::Verify)?;
    Ok(proof)
}

/// A final proof (`docs/spec/proof.md` §10.4): the top node's key and block,
/// and the one block claim it covers. It carries no admitted list: whoever
/// accepts it verifies it under its own (`verifier::verify_final`).
#[derive(Clone, Debug)]
pub struct FinalProof {
    pub vk: VerifyingKey,
    pub block: BlockProof,
    pub claim: BlockClaim,
}

/// One block's **final proof** (`docs/spec/proof.md` §10.4), proved step by
/// step: the leaf's and the join's setups (`node_setups`, heavy at a
/// process's first call only); `setup`'s guest run over `io` and its block
/// proved at layer 0 in the runs of `K`; a leaf over each batch
/// ([`prove_leaf`]); the joins of the fixed tree over the leaves at fan-in 3
/// ([`FixedTree`], [`crate::fixed::F`]), level by level, the block closed in
/// the lowest join covering its leaves ([`prove_join`]); and the top held to
/// `verifier::verify_final` under the two setups' identities, the leaf's
/// then the join's.
///
/// The block, each leaf and each join are proved at `max_in_flight` shards
/// in flight, the caller's for its machine, `prover::DEFAULT_MAX_IN_FLIGHT`
/// for one without its own: no byte of the final proof depends on it
/// (`docs/spec/orchestration.md` §6).
///
/// Refused, [`ProveError`]: a node setup's refusal, the block's prover's
/// ([`ProveError::Prover`]), a `max_in_flight` of 0 among them, a leaf's or
/// a join's, or the final check's ([`ProveError::Verify`]).
pub fn prove_final(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
) -> Result<FinalProof, ProveError> {
    let (leaf, join) = node_setups()?;
    let admitted = [leaf.identity(), join.identity()];
    let mut batches = prover::Collect::default();
    let summary = prover::prove_block_streaming(setup, io, max_in_flight, &mut batches, 0)
        .map_err(ProveError::Prover)?;
    let mut leaves = Vec::with_capacity(batches.batches().len());
    for batch in batches.batches() {
        let item = Item::Batch(LeafBatch::of_handoff(&setup.vk, batch));
        leaves.push(Some(prove_leaf(leaf, &admitted, &[item], max_in_flight)?));
    }
    drop(batches);

    let tree =
        FixedTree::new(&[leaves.len() as u64]).expect("a block of at least one batch forms a tree");
    let mut joins: Vec<Option<NodeProof>> = Vec::with_capacity(tree.joins().len());
    for node in tree.joins() {
        let children: Vec<NodeProof> = node
            .children
            .iter()
            .map(|c| {
                match *c {
                    Proof::Leaf(l) => leaves[l as usize].take(),
                    Proof::Join(j) => joins[j].take(),
                }
                .expect("each proof is one join's child")
            })
            .collect();
        let items = children
            .iter()
            .map(|c| child(c, leaf, join))
            .collect::<Result<Vec<_>, _>>()?;
        // The one block, closed in the lowest join covering its leaves.
        let closings: Vec<Closing> = node
            .closes
            .iter()
            .map(|_| Closing {
                vk: &setup.vk,
                inputs: summary.closing.clone(),
                h_before: ZERO_DIGEST,
            })
            .collect();
        let input = NodeInput {
            layer: node.layer,
            admitted: admitted.to_vec(),
        };
        let proof = prove_join(join, &input, &items, &closings, max_in_flight)?;
        joins.push(Some(proof));
    }
    let top = joins
        .pop()
        .flatten()
        .expect("a tree's top is its last join");
    let claim = BlockClaim {
        identity: summary.claim.0,
        io: summary.claim.1,
    };
    verifier::verify_final(&admitted, join.vk(), &top.block, top.public(), &claim)
        .map_err(ProveError::Verify)?;
    Ok(FinalProof {
        vk: join.vk().clone(),
        block: top.block,
        claim,
    })
}

/// W's setup (`docs/spec/recursion.md` §4.8): its table over the node
/// statement, its image derived at W's class, its key's prefix group
/// committed. Heavy.
pub fn wrap_setup() -> Result<NodeSetup, ProveError> {
    let shape = class::shape().ok_or(ProveError::Config)?;
    let nodes = Leaf::new(&class::config(), shape.len()).expect("the node statement's leaf");
    let w = NodeSetup::new(wrap_table(&nodes).expect("W's table"))?;
    Ok(NodeSetup {
        setup: w.setup.with_prefix(),
        ..w
    })
}

/// W's proof of the final proof `top` for its claim's strings `input` and
/// `journal` (`docs/spec/proof.md` §10.5): W planned over the top as its one
/// child, its image run over the record's windows and the plan's advice,
/// proved at layer 256, then held to `verifier::verify_wrap`. Its block and
/// its record.
pub fn prove_wrap(
    w: &NodeSetup,
    top: &FinalProof,
    input: &[u8],
    journal: &[u8],
    max_in_flight: usize,
) -> Result<(BlockProof, Record), ProveError> {
    let refused = |why| ProveError::Verify(VerifyError::Statement(why));
    let public = top.block.statement();
    let node = NodeJournal::from_bytes(&public.output).map_err(|_| ProveError::Journal)?;
    let item = Item::Child(Child {
        batch: LeafBatch::of_node(&top.vk, &top.block, node.layer).map_err(ProveError::Verify)?,
        closing: ClosingInputs::of(public),
        input: NodeInput::from_bytes(&public.input).map_err(refused)?,
        journal: node.clone(),
        segments: Vec::new(),
    });
    let record = Record {
        fam: node.fam,
        identity: top.claim.identity,
        claim: node.setup,
        input: input.to_vec(),
        journal: journal.to_vec(),
    };
    let (plan, record) = plan_wrap(&w.table, &record, &item).map_err(ProveError::Plan)?;
    let [input, output] = record
        .windows()
        .ok_or(refused("a string runs past W's record"))?;
    let io = GuestIo {
        input,
        advice: padded(&plan, w.table.class.advice_bytes()),
    };
    let mut batches = prover::Collect::default();
    let summary =
        prover::prove_block_streaming(&w.setup, &io, max_in_flight, &mut batches, MAX_LAYER)
            .map_err(ProveError::Prover)?;
    let block = batches.into_block(&summary);
    if block.statement().output != output {
        return Err(ProveError::Journal);
    }
    verifier::verify_wrap(w.vk(), &block, block.statement()).map_err(ProveError::Verify)?;
    Ok((block, record))
}

/// `fam`, the admitted digest (`verifier_core::fam_digest`) of the list
/// [`prove_final`] admits, the leaf's identity and then the join's
/// (`docs/spec/orchestration.md` §1.5): the `fam` a final proof's journal
/// and the wrap step's record carry, which a release's `wrap/verifier.json`
/// names (`docs/tools.md` §11). Heavy: the two setups are built as
/// [`prove_final`] builds them.
pub fn fam() -> Result<transcript::Digest, ProveError> {
    let (leaf, join) = node_setups()?;
    let admitted = [leaf.identity(), join.identity()];
    Ok(verifier_core::fam_digest(&admitted))
}

/// The leaf's and the join's tables, which [`prove_final`] sets up
/// (`docs/spec/recursion.md` §6.4): the leaf's over the standard pairs at
/// `K`; the join's, the batch programs over the node statement's pairs at its
/// shard count, then the closing programs over the standard pairs with the
/// headers they open, a base block's at every family count from the five
/// window families to every pair, and the node config's. No image is derived.
fn node_tables() -> (Table, Table) {
    let pairs = standard_pairs();
    let leaf = Leaf::new(&pairs, K as usize)
        .and_then(|leaf| crate::table::table(&leaf))
        .expect("the standard pairs' leaf table at K");
    let shape = class::shape().expect("the node shape");
    let nodes = Leaf::new(&class::config(), shape.len()).expect("the node statement's leaf");
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class::config().len()));
    let join = join_table(&nodes, &pairs, &configs).expect("the standard pairs' join table");
    (leaf, join)
}

/// The leaf's and the join's setups ([`build_node_setups`]), built at the
/// process's first call and kept for the process, as `host::eth::setup`
/// keeps the wrap step's: the same in every block, since neither the
/// tables nor the setups take an input. A refusal is kept as well, the same
/// at every call.
fn node_setups() -> Result<&'static (NodeSetup, NodeSetup), ProveError> {
    static NODES: OnceLock<Result<(NodeSetup, NodeSetup), ProveError>> = OnceLock::new();
    NODES
        .get_or_init(build_node_setups)
        .as_ref()
        .map_err(Clone::clone)
}

/// The leaf's and the join's setups, over [`node_tables`], built anew.
/// Heavy: each setup commits its image's setup columns.
fn build_node_setups() -> Result<(NodeSetup, NodeSetup), ProveError> {
    let (leaf, join) = node_tables();
    Ok((NodeSetup::new(leaf)?, NodeSetup::new(join)?))
}

/// A join's child (`docs/spec/orchestration.md` §2.1): its node proof as one
/// batch under its class's key at its layer, a leaf's at 1 and a join's
/// above, with its closing inputs, its input, its journal and its open
/// segments.
fn child<'a>(
    proof: &'a NodeProof,
    leaf: &'a NodeSetup,
    join: &'a NodeSetup,
) -> Result<Item<'a>, ProveError> {
    let layer = proof.journal.layer;
    let vk = if layer == 1 { leaf.vk() } else { join.vk() };
    let batch = LeafBatch::of_node(vk, &proof.block, layer).map_err(ProveError::Verify)?;
    let public = proof.public();
    let input = NodeInput::from_bytes(&public.input)
        .map_err(|why| ProveError::Verify(VerifyError::Statement(why)))?;
    Ok(Item::Child(Child {
        batch,
        closing: ClosingInputs::of(public),
        input,
        journal: proof.journal.clone(),
        segments: proof.lists.segments.clone(),
    }))
}

#[cfg(test)]
mod tests {
    /// **`prove_final`'s two setups build, once a process**: the leaf's
    /// table, which `tests/capacity.rs` holds to `N22`, and the join's, each
    /// image read and derived and its setup committed. A second call answers
    /// the setups the first built, not new ones, and setups built anew have
    /// the same identities, so the admitted list a kept pair gives is the
    /// list each block's own pair would. Nothing is proved.
    #[test]
    fn the_node_setups_build() {
        let first = super::node_setups().expect("the leaf's and the join's setups");
        let second = super::node_setups().expect("the setups, again");
        assert!(std::ptr::eq(first, second), "the setups are kept");
        let (leaf, join) = super::build_node_setups().expect("the setups, built anew");
        assert_eq!(
            [second.0.identity(), second.1.identity()],
            [leaf.identity(), join.identity()],
            "the kept setups' identities are a new build's"
        );
    }
}
