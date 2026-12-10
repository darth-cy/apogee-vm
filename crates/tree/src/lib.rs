//! The proof tree, `docs/spec/orchestration.md`: how a list of blocks
//! becomes one final proof on a server.
//!
//! - The [`Deployment`] (§1): its supported pairs, `K`, `F`, its two node
//!   classes and its [`Sizes`]; the [`JobRecord`] a job keeps of it (§4.6);
//!   the guest diagnostics it names before any setup ([`check_guest`]).
//! - The fixed tree ([`fixed`], §3.1): a function of the blocks' batch counts
//!   and `F`.
//! - The handover queue ([`queue`], §4.2) and the claims' one record
//!   ([`claims`], §3.1, §4.3).
//! - A workload's run ([`run`], §4): stage 1's block and leaf slots around
//!   the queue, the barrier, stage 2's join slots and `Final`, over any
//!   [`Work`].
//! - The [`Server`] (§4.4): its startup check ([`check`]) and its real jobs.

pub mod claims;
pub mod deployment;
pub mod derive;
pub use recursion::fixed;
pub mod queue;
pub mod run;
pub mod server;
pub mod sizes;

pub use claims::{
    get_bytes, put_bytes, Chain, ClaimStream, Claims, ClaimsError, NodeStore, Storage, Stored,
};
pub use deployment::{
    check_fan_in, check_guest, check_parameters, configs, node_batch, node_pairs, standard_params,
    supports, tables, Deployed, Deployment, DeploymentError, GuestLimit, JobRecord, RecordError,
    JOIN_CLASS, LEAF_CLASS, WINDOW_FAMILIES,
};
pub use fixed::{join_count, level_counts, FixedError, FixedTree, Join, Proof};
pub use queue::{Age, Halt, Queue};
pub use run::{
    run, BlockDone, Closing, Job, JobReport, NodeError, Out, Run, RunParams, TreeError, Work,
    MAX_WORKLOAD_BLOCKS,
};
pub use server::{FinalProof, NodeSetup, Server};
pub use sizes::{check, stage_needs, DeriveError, Measured, ServerParams, Sizes, StartError};
