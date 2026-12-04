//! The prover half of Akita: commitments and openings. `docs/spec/pcs.md`
//! specifies it; `crates/pcs-verify` is the verifier half, re-exported here.

pub mod commit;
mod ntt;
mod prove;
pub mod setup;
mod sumcheck;

pub use commit::{commit, Opener, Source};
pub use pcs_verify::*;
pub use prove::{
    open, open_bytes, open_bytes_bound, open_grouped, open_moments, terminal, terminal_images,
    Moment, RootBound, ShardOpener,
};

use rayon::prelude::*;

/// [`Setup::expand`] on every core: the same coefficients, block-parallel.
pub fn expand_setup(len: usize) -> Setup {
    let blocks = len.div_ceil(transcript::RATE) as u64;
    let mut v: Vec<field::Fp> = (0..blocks)
        .into_par_iter()
        .flat_map_iter(sample::setup_block)
        .collect();
    v.truncate(len);
    Setup(v.into())
}

/// The setup every key carries ([`Setup::shared`]), expanded on every core
/// unless this process already has it.
pub fn shared_setup() -> Setup {
    Setup::shared(expand_setup)
}
