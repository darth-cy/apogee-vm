#![no_std]
//! The verifier half of Akita, the lattice polynomial commitment scheme of
//! Dao, Bodaghi, Khajehpour, Vitto, Badakhshan, Georghiades, Liu, Zhang and
//! Thaler (ePrint 2026/1983), over A64-C5 with evaluations in `F_{p^2}`.
//! `docs/spec/pcs.md` specifies it; section and equation numbers in the code
//! are the paper's.
//!
//! - [`ring`]: `R_d = F_q[X]/(X^d + 1)`, digits, the field embedding, trace
//!   packing;
//! - [`sample`]: lane streams, the public setup, folding challenges;
//! - [`params`]: shapes and schedules, from the shapes of a batch's shards;
//! - [`budget`]: a schedule's Fiat–Shamir budget, `ε_int` and the extraction
//!   tree, which every schedule the planner returns meets;
//! - [`relation`]: a fold's witness layout and its quotient-lifted rows, each
//!   term local or the setup's;
//! - [`contract`]: the local terms contracted against `eq(r₂, ·)` run by run;
//! - [`local`]: the same, `m_local(r₂)`, from its run families' factors (R9);
//! - [`setup`]: the setup's part, its weight, its scan, the setup claim, the
//!   merge of a proof's claims and a claim's check;
//! - [`proof`]: the messages;
//! - [`verify`]: the verifier of an opening batch.
//!
//! `#![no_std]` + `alloc`, and on a hosted target `std`'s `OnceLock`, which
//! holds the one setup a process expands ([`Setup::shared`]). `crates/pcs` is
//! the prover half and re-exports everything here.

extern crate alloc;
// A bare-metal target, which has no `std`, expands the setup each time it is
// asked for it.
#[cfg(not(target_os = "none"))]
extern crate std;

pub mod budget;
pub mod contract;
pub mod local;
pub mod params;
pub mod proof;
pub mod relation;
pub mod ring;
pub mod sample;
pub mod setup;
mod table;
pub mod verify;

pub use budget::{Ledger, Refusal};
pub use params::{Grouping, Schedule, Shape, GROUPING, SETUP_LEN, SETUP_VARS};
pub use proof::{Commitment, Proof};
pub use sample::Setup;
pub use setup::{check_claim, setup_eval, SetupClaim};
pub use verify::{setup_need, verify, verify_grouped, Error, Shard};
