#![no_std]
//! The verifier core: everything a shard's and a block's verification does.
//! `#![no_std]` + `alloc`.
//!
//! `docs/spec/proof.md` specifies it. The core holds statement binding
//! (the `VmConfig`, its descriptor and window rules, the identity digest, the
//! global transcript), the shard transcript's replay, the GKR claim chain
//! through `gkr-verify`, the LogUp root checks, the memory argument's
//! reconciliation, the block and its opening batches, and the opening of
//! every committed column, a batch at a time, through `pcs-verify`, and the
//! setup claim each opening leaves held to the key's setup;
//! [`reduce_shard`] runs them in order for one shard. [`node`] holds a
//! recursion node's formats and the digests its records and lists are chained
//! by (`docs/spec/recursion.md` §1, `docs/spec/proof.md` §10), and a batch's
//! segment and a block's closing, natively ([`segment_of_batch`],
//! [`close_segments`]).

extern crate alloc;

mod block;
pub mod node;
mod reduce;
mod shape;
mod statement;
mod types;
pub mod wire;

pub use block::{
    check_ts_windows, read_openings, runs_of, write_openings, BlockProof, BlockReconciliation,
    OpeningBatch, ShardRecord, MAX_BATCH_SHARDS,
};
pub use node::{
    blocks_chain, blocks_link, close_segments, commitment_digest, fam_digest, read_claims,
    read_segment, record_chain, record_link, seal, segment_link, segment_of_batch, segments_chain,
    statement_records, write_claims, write_segment, BlockClaim, NodeInput, NodeJournal, NodeLists,
    Record, Segment, ZERO_DIGEST,
};
pub use reduce::{
    check_setup_claim, derive_global_phase, reduce_shard, verify_global_memory,
    verify_global_memory_roots, verify_opening_batch, verify_shard_local, ColumnClaims,
    GlobalChallenges,
};
pub use shape::{BatchShape, Kind, Padding, Profile, MAX_KIND_COLUMNS};
pub use statement::{
    absorb_commitment, absorb_statement_descriptor, advice_first_window, batch_transcript,
    boundary_scalars, check_memory_windows, check_order, check_statement_rows, global_commit,
    global_commit_bounded, identity_digest, memory_slots, order_shards, position_window,
    public_io_words, shard_challenges, shard_position, shard_transcript, shard_window,
    statement_rows, statement_shards, window_height, Boundaries, BoundaryState, Cursor,
    GlobalSponge, GlobalTranscript, ProgramIdentity, VmConfig, MAX_STATEMENT_ROWS,
    MEMORY_CHALLENGES, TRIVIAL_TS_WINDOW,
};
// A public string's digest and the statement's I/O digest of the two
// (`docs/spec/proof.md` §2), the transcript crate's.
pub use transcript::{io_digest, io_digest_of, string_digest};
pub use types::{
    circuit_bytes, circuit_digest, committed_groups, opening_shape, read_commitment, read_gkr,
    read_opening, write_commitment, write_gkr, write_opening, Opening, PublicInputs, ShardProof,
    VerifyError, VerifyingKey,
};

// The types a key and a proof are built from, so a caller needs no second
// dependency to name them.
pub use constraints::FamilyCircuit;
pub use gkr_verify::{BoundaryFinals, GkrProof};
pub use pcs_verify::proof::Response;
pub use pcs_verify::{Commitment, Setup, SetupClaim, SETUP_VARS};
