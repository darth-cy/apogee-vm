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
//! node's native run, §3, §4); and what makes a node of them: its classes
//! ([`class`]), a class's table of programs ([`table`], §6.4), its
//! image ([`image`], §2), the plan of a run ([`plan`], §6.5), what a node
//! costs ([`cost`], `docs/spec/orchestration.md` §1.4) and a node proved
//! over its plan ([`prove`], `docs/spec/orchestration.md` §2.1). And one
//! block's final proof, [`prove_final`]: its leaves, then the joins of the
//! fixed tree over them ([`fixed`], `docs/spec/orchestration.md` §3.1).

pub mod builder;
pub mod class;
pub mod classes;
pub mod cost;
pub mod emit;
pub mod fixed;
pub mod image;
pub mod native;
pub mod node;
pub mod plan;
pub mod programs;
pub mod prove;
pub mod table;

pub use builder::{At, Builder, Class, Lane, Ledger, Saved};
pub use cost::{cost, Cost, Price};
pub use emit::{Emit, EmitError, Limits, Program, Spec, Stores, Target};
pub use image::image;
pub use native::{Duplex, Fail, Native, Powers, Tape};
pub use plan::{lay, plan, Plan, PlanError};
pub use prove::{
    prove_final, prove_join, prove_leaf, prove_node, FinalProof, NodeProof, NodeSetup, ProveError,
};
pub use table::{table, Table, TableError};
