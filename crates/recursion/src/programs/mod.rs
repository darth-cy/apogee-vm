//! The node's programs, `docs/spec/recursion.md` §5: each a Rust function over
//! a [`crate::Builder`], so that one description runs natively and is emitted
//! as RX (§6).
//!
//! - [`frame`]: what every phase program shares, the ledger's record `R`, the
//!   node blob, the block context and how a program enters and leaves the
//!   ledger (§3);
//! - [`open`]: `OPEN`, a statement opened into a block context (§4.2), and
//!   its native run;
//! - [`shard`]: `SHARD` and `WORDS`, a batch's shards verified, their GKR
//!   passes driven by the circuits' artifacts (§4.3), and their native run;
//! - [`opening`]: an opening batch's generic root, `OPENINGS`, `ROOT(μ)`,
//!   `PROFILE`, `GROUP(κ)`, `OPENSLICE` and `ROOT_END(μ)`, and its folds,
//!   `FOLD` (§4.3 item 3), and their data's layout;
//! - [`terminal`]: its terminal and the merge of its claims, `TERMINAL`
//!   (§4.3 item 3), the node's `MERGE` of a claim into its running one
//!   (§4.5), and their native run;
//! - [`response`]: the walk of the terminal's response, `RESPONSE` and
//!   `RESPONSE_END`, which every tail of its lanes' shape shares (§6.4).

pub mod frame;
pub mod open;
pub mod opening;
pub mod response;
pub mod shard;
pub mod terminal;
