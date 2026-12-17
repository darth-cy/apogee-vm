//! The prover half of Akita: commitments and openings. `docs/spec/pcs.md`
//! specifies it; `crates/pcs-verify` is the verifier half, re-exported here.

pub mod commit;
mod ntt;
mod prove;
pub mod setup;
mod sumcheck;

pub use commit::{commit, Opener, Source};
pub use pcs_verify::*;
pub use prove::{open, open_g, prefix_columns, terminal, terminal_images, ShardOpener};
