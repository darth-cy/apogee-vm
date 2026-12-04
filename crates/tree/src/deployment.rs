//! A deployment (`docs/spec/orchestration.md` §1): its supported pairs, `K`,
//! `F`, its two node classes and its sizes; the job's record of it; and the
//! guest diagnostics it names before any setup.

use std::fmt;

use constants::family;
use loader::LoaderError;
use program::{ProgramError, ProgramParams};
use prover::Program;
use recursion::class::Class;
use recursion::cost::fan_in;
use recursion::plan::PlanError;
use recursion::programs::frame::{BASE, NODE};
use recursion::table::{join_table, Leaf};
use recursion::{Table, TableError};
use verifier_core::{NodeInput, ProgramIdentity, VmConfig, MAX_BATCH_SHARDS};

use crate::sizes::Sizes;

/// The window families, which every config has (`docs/spec/program.md` §7):
/// a deployment supports each.
pub const WINDOW_FAMILIES: [u32; 5] = [
    family::INIT_TEARDOWN,
    family::ZERO_WINDOWS,
    family::PUBLIC_INPUT,
    family::PUBLIC_OUTPUT,
    family::ADVICE_WINDOWS,
];

/// The leaf's class (`docs/spec/orchestration.md` §1.5): `N22`, whose
/// `RX_ARITH` height the leaf's table and its worst run are measured against
/// (`docs/spec/recursion.md` §6.4).
pub const LEAF_CLASS: Class = Class::N22;

/// The join's class: `N22`, as the leaf's.
pub const JOIN_CLASS: Class = Class::N22;

/// A node class as a deployment runs it (`docs/spec/orchestration.md` §1.5):
/// its table, the program its image derives and its identity.
#[derive(Clone, Debug)]
pub struct Deployed {
    pub class: Class,
    pub table: Table,
    pub program: Program,
    pub identity: ProgramIdentity,
}

/// A deployment (`docs/spec/orchestration.md` §1.5).
#[derive(Clone, Debug)]
pub struct Deployment {
    /// Its supported pairs, `(family, standard height)`, ascending by family,
    /// each family once.
    pub pairs: Vec<(u32, u32)>,
    /// `K`, the most shards in a batch.
    pub k: u32,
    /// `F`, the join's fan-in.
    pub f: u32,
    /// The leaf, which verifies one batch, and the join, which verifies at
    /// most `F` node proofs and closes the blocks they complete.
    pub leaf: Deployed,
    pub join: Deployed,
    /// Its sizes, recorded as it is frozen (§7.1).
    pub sizes: Sizes,
}

/// Why a deployment cannot be built (`docs/spec/orchestration.md` §1.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeploymentError {
    /// A family named twice.
    Twice { family: u32 },
    /// A window family missing.
    Window { family: u32 },
    /// The public pair at another height than its pinned `2^12`.
    Public { family: u32, height: u32 },
    /// `K` outside `[1, MAX_BATCH_SHARDS]`.
    Batch { k: u32 },
    /// `F` below 2.
    FanIn { f: u32 },
    /// `F` above the most children the join holds ([`check_fan_in`]).
    Join { f: u32, most: usize },
    /// A class's table lacks a program its capacity bound calls.
    Cost { class: Class, error: PlanError },
    /// A class's table could not be emitted.
    Table { class: Class, error: TableError },
    /// A class's image does not load.
    Load { class: Class, error: LoaderError },
    /// A class's image does not derive.
    Derive { class: Class, error: ProgramError },
    /// A class's image derives another config than its R-profile.
    Config { class: Class },
    /// A class's identity could not be computed.
    Identity { class: Class, error: ProgramError },
}

impl fmt::Display for DeploymentError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            DeploymentError::Twice { family } => write!(f, "family {family} is named twice"),
            DeploymentError::Window { family } => {
                write!(f, "window family {family} is not supported")
            }
            DeploymentError::Public { family, height } => {
                write!(f, "public family {family} at {height}, not its pinned 2^12")
            }
            DeploymentError::Batch { k } => {
                write!(f, "K is from 1 to {MAX_BATCH_SHARDS}, not {k}")
            }
            DeploymentError::FanIn { f: n } => write!(f, "F is at least 2, not {n}"),
            DeploymentError::Join { f: n, most } => {
                write!(
                    f,
                    "F = {n} passes the join, which holds at most {most} children"
                )
            }
            DeploymentError::Cost { class, error } => {
                write!(f, "{}'s capacity bound: {error:?}", class.name())
            }
            DeploymentError::Table { class, error } => {
                write!(f, "{}'s table: {error}", class.name())
            }
            DeploymentError::Load { class, error } => {
                write!(f, "{}'s image does not load: {error:?}", class.name())
            }
            DeploymentError::Derive { class, error } => {
                write!(f, "{}'s image does not derive: {error}", class.name())
            }
            DeploymentError::Config { class } => write!(
                f,
                "{}'s image derives another config than its R-profile",
                class.name()
            ),
            DeploymentError::Identity { class, error } => {
                write!(f, "{}'s identity: {error}", class.name())
            }
        }
    }
}

impl std::error::Error for DeploymentError {}

/// `pairs`, `k` and `f` held to a deployment's rules before any table is
/// made (`docs/spec/orchestration.md` §1.5): no family named twice, every
/// window family supported, the public pair at `2^12`, `K` in
/// `[1, MAX_BATCH_SHARDS]` and `F` at least 2.
pub fn check_parameters(pairs: &[(u32, u32)], k: u32, f: u32) -> Result<(), DeploymentError> {
    let mut seen = Vec::with_capacity(pairs.len());
    for &(fam, _) in pairs {
        if seen.contains(&fam) {
            return Err(DeploymentError::Twice { family: fam });
        }
        seen.push(fam);
    }
    for w in WINDOW_FAMILIES {
        if !seen.contains(&w) {
            return Err(DeploymentError::Window { family: w });
        }
    }
    for &(fam, height) in pairs {
        if (fam == family::PUBLIC_INPUT || fam == family::PUBLIC_OUTPUT) && height != 1 << 12 {
            return Err(DeploymentError::Public {
                family: fam,
                height,
            });
        }
    }
    if !(1..=MAX_BATCH_SHARDS).contains(&k) {
        return Err(DeploymentError::Batch { k });
    }
    if f < 2 {
        return Err(DeploymentError::FanIn { f });
    }
    Ok(())
}

/// Whether a block of `config` is supported (`docs/spec/orchestration.md`
/// §1.2): every family of its config a supported pair, at its standard
/// height. The first that is not, `(family, height)`, otherwise.
pub fn supports(pairs: &[(u32, u32)], config: &VmConfig) -> Result<(), (u32, u32)> {
    match config.families.iter().find(|fh| !pairs.contains(fh)) {
        Some(&(family, height)) => Err((family, height)),
        None => Ok(()),
    }
}

/// The pairs of the node statements a join verifies
/// (`docs/spec/orchestration.md` §1.1): the leaf's class's config and the
/// join's, ascending, each pair once.
pub fn node_pairs() -> Vec<(u32, u32)> {
    let mut pairs = LEAF_CLASS.config();
    pairs.extend(JOIN_CLASS.config());
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

/// The join's batch bound (`docs/spec/recursion.md` §6.4): the larger node
/// statement's shard count.
pub fn node_batch() -> usize {
    [LEAF_CLASS, JOIN_CLASS]
        .iter()
        .map(|c| c.shape().map_or(0, |s| s.len()))
        .max()
        .unwrap_or(0)
}

/// The configs whose headers the join opens (`docs/spec/recursion.md` §4.2,
/// §6.4): a base block's at every family count a config of `pairs` can have,
/// from the window families alone (every config has them,
/// `docs/spec/program.md` §7) to every supported family; and each node
/// class's config.
pub fn configs(pairs: &[(u32, u32)]) -> Vec<(u64, usize)> {
    let mut configs: Vec<(u64, usize)> = (WINDOW_FAMILIES.len()..=pairs.len())
        .map(|m| (BASE, m))
        .collect();
    let mut nodes: Vec<usize> = [LEAF_CLASS, JOIN_CLASS]
        .iter()
        .map(|c| c.config().len())
        .collect();
    nodes.sort_unstable();
    nodes.dedup();
    configs.extend(nodes.into_iter().map(|m| (NODE, m)));
    configs
}

/// The two classes' tables (`docs/spec/orchestration.md` §1.3,
/// `docs/spec/recursion.md` §6.4), without their images or setups: the
/// leaf's, of `pairs` and `K`; and the join's, the batch programs over the
/// node statements' pairs at the join's batch bound, then the closing
/// programs over `pairs` and every config's header ([`configs`]).
pub fn tables(pairs: &[(u32, u32)], k: u32) -> Result<(Table, Table), DeploymentError> {
    let leaf_error = |error| DeploymentError::Table {
        class: LEAF_CLASS,
        error,
    };
    let join_error = |error| DeploymentError::Table {
        class: JOIN_CLASS,
        error,
    };
    let leaf = Leaf::new(LEAF_CLASS, pairs, k as usize).map_err(leaf_error)?;
    let leaf = recursion::table(&leaf).map_err(leaf_error)?;
    let nodes = Leaf::new(JOIN_CLASS, &node_pairs(), node_batch()).map_err(join_error)?;
    let join = join_table(&nodes, pairs, &configs(pairs)).map_err(join_error)?;
    Ok((leaf, join))
}

/// `F` held to the join (`docs/spec/orchestration.md` §1.4, "The join holds
/// `F`"): at most [`recursion::cost::fan_in`] of the join's table, the most
/// children of their most its class holds. That most, or the refusal.
pub fn check_fan_in(join: &Table, f: u32) -> Result<usize, DeploymentError> {
    let most = fan_in(join).map_err(|error| DeploymentError::Cost {
        class: join.class,
        error,
    })?;
    if f as usize > most {
        return Err(DeploymentError::Join { f, most });
    }
    Ok(most)
}

/// `table`'s class as a deployment runs it: its image read and derived at
/// its class's heights, its config held to the class's R-profile
/// (`docs/spec/recursion.md` §2.1), and its identity. Heavy: the identity
/// commits every setup column of the image.
fn deploy(table: Table) -> Result<Deployed, DeploymentError> {
    let class = table.class;
    let image = loader::load_elf(&recursion::image(&table))
        .map_err(|error| DeploymentError::Load { class, error })?;
    let (tables, config) = program::decode_program(&image, &class.params())
        .map_err(|error| DeploymentError::Derive { class, error })?;
    if config.families != class.config() {
        return Err(DeploymentError::Config { class });
    }
    let identity = program::program_identity(&image, &tables, &config)
        .map_err(|error| DeploymentError::Identity { class, error })?;
    Ok(Deployed {
        class,
        table,
        program: Program {
            image,
            tables,
            config,
        },
        identity,
    })
}

/// A standard height a guest cannot meet (`docs/spec/orchestration.md`
/// §1.2, "Diagnostics"): a compatibility limit of the deployment, never of a
/// workload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuestLimit {
    /// The ELF does not load.
    Load(String),
    /// The guest declares `family` at `height`, not a supported pair.
    Unsupported { family: u32, height: u32 },
    /// An instruction family's code is past its standard height.
    Code { family: u32, height: u32 },
    /// The image's file bytes end at `end`, past window 0 at the standard
    /// window height `height` (`ImageOutsideWindow`).
    Image { end: u64, height: u32 },
    /// Any other refusal of its decoding at the standard heights.
    Decode(String),
}

/// The parameters a guest of `pairs` is set up at
/// (`docs/spec/orchestration.md` §1.2): each supported family at its
/// standard height, every other at its default.
pub fn standard_params(pairs: &[(u32, u32)]) -> ProgramParams {
    let mut params = ProgramParams::defaults();
    for &(fam, height) in pairs {
        if let Some(h) = params.heights.get_mut(fam as usize) {
            *h = height;
        }
    }
    params
}

/// Each standard height of `pairs` the guest `elf` cannot meet, before any
/// setup (`docs/spec/orchestration.md` §1.2, "Diagnostics"): its image
/// decoded at the standard heights, then its config held to the pairs.
pub fn check_guest(pairs: &[(u32, u32)], elf: &[u8]) -> Vec<GuestLimit> {
    let image = match loader::load_elf(elf) {
        Ok(image) => image,
        Err(e) => return vec![GuestLimit::Load(format!("{e:?}"))],
    };
    match program::decode_program(&image, &standard_params(pairs)) {
        Ok((_, config)) => config
            .families
            .iter()
            .filter(|fh| !pairs.contains(fh))
            .map(|&(family, height)| GuestLimit::Unsupported { family, height })
            .collect(),
        Err(ProgramError::ImageOutsideWindow { end, height }) => {
            vec![GuestLimit::Image { end, height }]
        }
        Err(ProgramError::TableTooShort { family, height, .. }) => {
            vec![GuestLimit::Code { family, height }]
        }
        Err(e) => vec![GuestLimit::Decode(e.to_string())],
    }
}

impl Deployment {
    /// The deployment of `pairs` at `K = k` and `F = f`, with `sizes`
    /// (`docs/spec/orchestration.md` §1.5): its parameters held first
    /// ([`check_parameters`]), then its two classes' tables ([`tables`]),
    /// then `F` held to the join ([`check_fan_in`]), all before anything
    /// heavy; then each class's image derived at its class's heights, its config
    /// held to the class's R-profile, and its identity. Heavy: an identity
    /// commits every setup column of its image (`docs/spec/program.md` §8).
    pub fn new(
        pairs: &[(u32, u32)],
        k: u32,
        f: u32,
        sizes: Sizes,
    ) -> Result<Deployment, DeploymentError> {
        check_parameters(pairs, k, f)?;
        let mut pairs = pairs.to_vec();
        pairs.sort_unstable();
        let (leaf, join) = tables(&pairs, k)?;
        check_fan_in(&join, f)?;
        Ok(Deployment {
            pairs,
            k,
            f,
            leaf: deploy(leaf)?,
            join: deploy(join)?,
            sizes,
        })
    }

    /// The admitted list: the leaf's identity, then the join's (§1.5).
    pub fn admitted(&self) -> Vec<ProgramIdentity> {
        vec![self.leaf.identity, self.join.identity]
    }

    /// The `NodeInput` every node of the deployment takes at `layer`.
    pub fn input(&self, layer: u32) -> NodeInput {
        NodeInput {
            layer,
            admitted: self.admitted(),
        }
    }

    /// A new job's record: its admitted list, `K` and `F` (§4.6).
    pub fn record(&self) -> JobRecord {
        JobRecord {
            admitted: self.admitted(),
            k: self.k,
            f: self.f,
        }
    }

    /// Whether a block of `config` is supported ([`supports`]).
    pub fn supports(&self, config: &VmConfig) -> Result<(), (u32, u32)> {
        supports(&self.pairs, config)
    }

    /// The parameters its guests are set up at ([`standard_params`]).
    pub fn params(&self) -> ProgramParams {
        standard_params(&self.pairs)
    }

    /// Each standard height the guest `elf` cannot meet ([`check_guest`]).
    pub fn check_guest(&self, elf: &[u8]) -> Vec<GuestLimit> {
        check_guest(&self.pairs, elf)
    }
}

/// What a proving job keeps of the deployment it began in
/// (`docs/spec/orchestration.md` §4.6, "The job's record"): its admitted
/// list, `K` and `F`. A block's batches are functions of `K` and the tree of
/// `F`, so a retry passes the record its job began with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobRecord {
    pub admitted: Vec<ProgramIdentity>,
    pub k: u32,
    pub f: u32,
}

impl JobRecord {
    /// It held to a deployment of `admitted`, `k` and `f`: refused, in that
    /// order, where its list, its `K` or its `F` is not the deployment's —
    /// the job began in another deployment.
    pub fn check(&self, admitted: &[ProgramIdentity], k: u32, f: u32) -> Result<(), RecordError> {
        if self.admitted != admitted {
            return Err(RecordError::Admitted);
        }
        if self.k != k {
            return Err(RecordError::Batch);
        }
        if self.f != f {
            return Err(RecordError::FanIn);
        }
        Ok(())
    }
}

/// Why a job's record is refused (`docs/spec/orchestration.md` §4.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordError {
    /// Its admitted list is not the deployment's.
    Admitted,
    /// Its `K` is not the deployment's.
    Batch,
    /// Its `F` is not the deployment's.
    FanIn,
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let what = match self {
            RecordError::Admitted => "admitted list",
            RecordError::Batch => "K",
            RecordError::FanIn => "F",
        };
        write!(
            f,
            "the job's record has another {what} than the deployment's: it began in another \
             deployment"
        )
    }
}

impl std::error::Error for RecordError {}
