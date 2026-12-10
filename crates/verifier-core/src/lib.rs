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
//! setup claim each opening leaves held to the key's setup. [`node`] holds a
//! recursion node's formats and the digests its seals and chains are made of
//! (`docs/spec/recursion.md` §1, `docs/spec/proof.md` §10), the key root and
//! the claims chain, and a batch's segment, merging and a block's closing,
//! natively.
//!
//! **Nothing here is a public acceptance**: the one proof publicly accepted is
//! a final proof (`verifier::verify_final`). The checks of one shard, of one
//! opening batch, merging, closing and F6 are `pub` only for the crates of
//! this workspace that call them, and hidden from these docs.

extern crate alloc;

mod block;
pub mod node;
mod reduce;
mod shape;
mod statement;
mod types;
pub mod wire;

pub use block::{
    read_openings, runs_of, write_openings, BlockProof, BlockReconciliation, OpeningBatch,
    ShardRecord,
};
pub use node::{
    check_claims, claim_link, claims_chain, close_segments, commitment_digest, fam_digest,
    key_entry, key_leaves, key_path, key_root, key_root_of_path, merge_segments, read_claims,
    read_segment, seal, segment_link, segments_chain, walk_positions, write_claims, write_segment,
    BlockClaim, ClaimsChain, ClosingInputs, NodeInput, NodeJournal, NodeLists, Segment,
    CLAIM_BYTES, KEY_DEPTH, KEY_SLOTS, MAX_OPEN_SEGMENTS, ZERO_DIGEST,
};
pub use reduce::{
    check_setup_claim, derive_global_phase, reduce_shard, verify_global_memory,
    verify_global_memory_roots, verify_opening_batch, verify_shard_local, ColumnClaims,
    GlobalChallenges,
};
pub use shape::{Kind, Profile, MAX_KIND_COLUMNS};
pub use statement::{
    absorb_commitment, absorb_statement_descriptor, advice_first_window, batch_transcript,
    boundary_scalars, check_memory_windows, check_order, check_statement_rows, check_window_counts,
    global_commit, global_commit_bounded, identity_digest, memory_slots, order_shards,
    position_window, public_io_words, shard_challenges, shard_position, shard_transcript,
    shard_window, statement_rows, statement_shards, window_height, Boundaries, BoundaryState,
    Cursor, GlobalSponge, GlobalTranscript, ProgramIdentity, VmConfig, MAX_STATEMENT_ROWS,
    MEMORY_CHALLENGES,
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
