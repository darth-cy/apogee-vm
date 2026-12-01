//! The verifier compiler, `docs/spec/recursion.md` §6.
//!
//! A node's verification is RX programs (`docs/spec/rx.md`), each a Rust
//! function over one interface, the [`Builder`] (§6.1), which a back end
//! gives a meaning:
//!
//! - [`Native`] evaluates a program on values, reading the advice from a
//!   [`Tape`], and fails at the first false assertion with the class of the
//!   native step it mirrors ([`Fail`], §6.2);
//! - [`Emit`] records it as `.apogee.rx` records through the same trait and
//!   refuses, as a compiler error, a program that breaks rx.md §3.3 or the
//!   ledger's rules L3–L5 ([`EmitError`], §6.3).
//!
//! Here: the builder ([`builder`]), its native and RX back ends ([`native`],
//! [`emit`]), the programs over the builder ([`programs`]: the phase
//! programs' frame, `OPEN`, `SHARD`, the opening's folds, its terminal, the
//! response's walk and the merges), and the node they make ([`node`]: `START`, `FINISH`,
//! `FLIP`, the batch's phase programs, `CLOSE`, a child's takeover, and the
//! node's native run, §3, §4). The tables, the image and the plan (§2, §6.4, §6.5) build on
//! them.

pub mod builder;
pub mod emit;
pub mod native;
pub mod node;
pub mod programs;

pub use builder::{At, Builder, Class, Lane, Ledger, Saved};
pub use emit::{Emit, EmitError, Limits, Program, Spec, Stores, Target};
pub use native::{Duplex, Fail, Native, Powers, Tape};
