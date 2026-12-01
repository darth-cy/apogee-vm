//! The verifier compiler, `docs/spec/recursion.md` §6.
//!
//! A node's verification is RX programs (`docs/spec/rx.md`), each a Rust
//! function over one interface, the [`Builder`] (§6.1), which a back end
//! gives a meaning:
//!
//! - [`Native`] evaluates a program on values, reading the advice from a
//!   [`Tape`], and fails at the first false assertion with the class of the
//!   native step it mirrors ([`Fail`], §6.2);
//! - the RX back end, to come, records it as `.apogee.rx` records (§6.3)
//!   through the same trait.
//!
//! Here: the builder ([`builder`]), the native back end ([`native`]) and the
//! programs written so far ([`programs`]: the phase programs' frame and
//! `OPEN`, §4.2). The other programs (§5), the node and its run (§3, §4), the
//! tables, the image and the plan (§2, §6.4, §6.5) build on them.

pub mod builder;
pub mod native;
pub mod programs;

pub use builder::{At, Builder, Class, Lane, Ledger, Saved};
pub use native::{Duplex, Fail, Native, Powers, Tape};
