//! The node's programs, `docs/spec/recursion.md` §5: each a Rust function over
//! a [`crate::Builder`], so that one description runs natively and is emitted
//! as RX (§6).
//!
//! - [`frame`]: what every phase program shares, the ledger's record `R`, the
//!   node blob, the block context and how a program enters and leaves the
//!   ledger (§3);
//! - [`open`]: `OPEN`, a statement opened into a block context (§4.2), and
//!   its native run.

pub mod frame;
pub mod open;
