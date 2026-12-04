//! The proof tree, `docs/spec/orchestration.md`: how a list of blocks
//! becomes one final proof.
//!
//! - The [`Deployment`] (§1.5): the classes it runs, each [`Deployed`] with
//!   its menu, its table, the program its image derives and its identity;
//!   the admitted list those identities make, the `NodeInput` every node of
//!   the deployment takes, and its [`Planning`] policy; the [`JobRecord`] a
//!   job keeps of it (§4).
//! - Its nodes as they are proved, [`NodeSetup`] (§2.1, [`node`]).
//! - The jobs and the order they keep ([`job`], §2, §3.1), the
//!   [`JobGraph`] (§3, [`graph`]) and the [`Scheduler`] (§3.1, §4, §6,
//!   [`schedule`]), which decides and runs nothing.
//! - [`prove`] (§4): the scheduler driven by real jobs on one machine, to a
//!   [`FinalProof`].

pub mod graph;
pub mod job;
pub mod node;
pub mod prove;
pub mod schedule;

pub use graph::{JobGraph, Node, State};
pub use job::{Closing, Content, Edge, Job, JobId, Leaf, Open, Unit};
pub use node::{opening_allowance, routes, NodeSetup, NodeSetupError, Route};
pub use prove::{prove, FinalProof, JobReport, Options, RoutedBatch, TreeError};
pub use schedule::{ClassPolicy, Fit, Policy, ScheduleError, Scheduler, Started, Unbounded};

use std::fmt;

use loader::LoaderError;
use program::ProgramError;
use prover::Program;
use recursion::class::{Class, Menu};
use recursion::native::Item;
use recursion::{Cost, PlanError, Table, TableError};
use verifier_core::{NodeInput, Profile, ProgramIdentity, MAX_BATCH_SHARDS};

/// A class as a deployment runs it (`docs/spec/orchestration.md` §1.5).
#[derive(Clone, Debug)]
pub struct Deployed {
    pub class: Class,
    /// Its table: what its image holds, and where a plan finds each call's
    /// program.
    pub table: Table,
    /// Its image, read and derived: the class's R-profile at its heights,
    /// which its prover setup is built from.
    pub program: Program,
    /// Its identity (`docs/spec/program.md` §8), a function of its table.
    pub identity: ProgramIdentity,
}

impl Deployed {
    /// `recursion::cost` of a node of it under `input`, over `items`.
    pub fn cost(&self, input: &NodeInput, items: &[Item]) -> Result<Cost, PlanError> {
        recursion::cost(&self.table, input, items)
    }
}

/// A deployment's planning policy (`docs/spec/orchestration.md` §1.5): what
/// decides a block's batches and the tree over them, versioned so that a job
/// records the one it began under ([`JobRecord`]). Neither reaches a table,
/// an identity, the proof format or the verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Planning {
    /// Version 1: a block cut by the machine's cut, from the worker's memory,
    /// cores and the statement's in-flight window; the eager joins, in the
    /// classes the worker affords (§3.1, §4).
    Eager,
    /// Version 2: a block cut by its routes' shapes alone, under
    /// `BatchCut::WHOLE`, and the tree `Scheduler::pinned`'s at
    /// `max_children`, at least 2, in the deployment's classes (§4, §6):
    /// every batch and node the same on every worker, which decides only
    /// when each job starts and with how many shards in flight.
    Pinned { max_children: usize },
}

impl Planning {
    /// The reference deployment's policy, and every new job's by default:
    /// pinned, joins of six (§1).
    pub const REFERENCE: Planning = Planning::Pinned { max_children: 6 };

    /// Its version: `Eager`'s 1, `Pinned`'s 2.
    pub fn version(&self) -> u32 {
        match self {
            Planning::Eager => 1,
            Planning::Pinned { .. } => 2,
        }
    }

    /// Whether it forms a tree (`docs/spec/orchestration.md` §1.5, §4):
    /// `Eager` always, `Pinned` where `max_children` is at least 2, the
    /// fewest children a join takes. [`Deployment::with_planning`] panics at
    /// one that does not, a programmer's error; a record restored from
    /// storage may hold one, which [`JobRecord::check`] refuses before
    /// anything is set up.
    pub fn is_valid(&self) -> bool {
        match self {
            Planning::Eager => true,
            Planning::Pinned { max_children } => *max_children >= 2,
        }
    }
}

/// The policy a deployment's new jobs take unless it sets another
/// (`docs/spec/orchestration.md` §1.5): [`Planning::REFERENCE`], pinned at
/// six, version 2. `Eager`, version 1, stays a deployment's to choose,
/// [`Deployment::with_planning`]: rolling back is choosing it for new jobs.
impl Default for Planning {
    fn default() -> Planning {
        Planning::REFERENCE
    }
}

/// What a proving job keeps of the deployment it began in
/// (`docs/spec/orchestration.md` §4, "The job's record"): its admitted list,
/// its routing and its planning policy. A retry passes it back, so the job
/// finishes under the policy it began under; `tree::prove` refuses one that
/// does not hold in its nodes' deployment ([`JobRecord::check`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobRecord {
    pub admitted: Vec<ProgramIdentity>,
    /// The deployment's profiles, each with its leaf class, in the order it
    /// names them: what routes a block's batches to their leaves' class, the
    /// first profile naming a shape winning ([`routes`]). No identity holds
    /// it: a class's commits to its menu's shapes, not to this order, so two
    /// deployments a reordering apart admit one list and may route one block
    /// to two classes.
    pub routing: Vec<(Profile, Class)>,
    pub planning: Planning,
}

impl JobRecord {
    /// It held to a deployment of `admitted` and `routing`, its profiles in
    /// order (`docs/spec/orchestration.md` §4, "The job's record"), before
    /// anything is set up: refused where its admitted list is not the
    /// deployment's, [`RecordError::Admitted`], or its routing,
    /// [`RecordError::Routing`], and where its planning policy forms no tree,
    /// [`RecordError::Planning`], in that order. A record is data a retry
    /// restores from storage: what it holds is refused here, never a panic
    /// later.
    pub fn check(
        &self,
        admitted: &[ProgramIdentity],
        routing: &[(Profile, Class)],
    ) -> Result<(), RecordError> {
        if self.admitted != admitted {
            return Err(RecordError::Admitted);
        }
        if self.routing != routing {
            return Err(RecordError::Routing);
        }
        if !self.planning.is_valid() {
            return Err(RecordError::Planning);
        }
        Ok(())
    }
}

/// Why a job's record is refused (`docs/spec/orchestration.md` §4, "The
/// job's record"): the reason `TreeError::Record` carries. Each is a record
/// no worker runs, which a caller tells apart from `TreeError::Capacity`, a
/// job a larger worker may take: one variant of `TreeError` with a reason,
/// rather than one variant a reason.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordError {
    /// Its admitted list is not the deployment's: the job began in another
    /// deployment.
    Admitted,
    /// Its routing is not the deployment's — other profiles, other leaf
    /// classes or another order: the job began in another deployment, whose
    /// blocks may route to other leaves even where it admits the same list.
    Routing,
    /// Its planning policy forms no tree ([`Planning::is_valid`]): `Pinned`
    /// of fewer than two children a join, which no deployment sets and a
    /// record restored from storage may hold.
    Planning,
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            RecordError::Admitted => write!(
                f,
                "the job's record admits another list than the deployment's nodes: it began in \
                 another deployment"
            ),
            RecordError::Routing => write!(
                f,
                "the job's record routes other profiles, leaf classes or order than the \
                 deployment's nodes: it began in another deployment"
            ),
            RecordError::Planning => write!(
                f,
                "the job's record's planning policy forms no tree: a pinned join of fewer than \
                 two children"
            ),
        }
    }
}

impl std::error::Error for RecordError {}

/// A deployment (`docs/spec/orchestration.md` §1.5): its classes, as it
/// runs them, its profiles, each with its leaf class, and the planning
/// policy its new jobs take.
#[derive(Clone, Debug)]
pub struct Deployment {
    /// Smallest first, each once: their identities in this order are the
    /// admitted list.
    pub classes: Vec<Deployed>,
    /// In the order the deployment names them, which routes a block's
    /// batches ([`routes`]) and a job's record keeps ([`JobRecord::routing`]).
    pub profiles: Vec<(Profile, Class)>,
    /// What a new job of it is planned by: [`Planning::default`], pinned at
    /// six, unless [`Deployment::with_planning`] says otherwise.
    pub planning: Planning,
}

/// Why a deployment cannot be built.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeploymentError {
    /// It names no class.
    NoClass,
    /// The leaf class of its `profile`-th profile is not one of its classes.
    LeafNotDeployed { profile: usize, class: Class },
    /// Its `profile`-th profile has `positions` shards, more than
    /// `MAX_BATCH_SHARDS` (`docs/spec/proof.md` §5.1): no batch is opened
    /// under its shape, the prover refuses a cut whose menu holds it, and so
    /// every block of a config it serves would be refused. Refused before
    /// any menu is made, so a shape that long is never built.
    ShapeTooLong { profile: usize, positions: u64 },
    /// A class's table could not be emitted.
    Table { class: Class, error: TableError },
    /// A class's image does not load.
    Load { class: Class, error: LoaderError },
    /// A class's image does not derive: among the refusals, a table at or
    /// above a height (`RxTableTooShort`).
    Derive { class: Class, error: ProgramError },
    /// A class's image derives another config than its R-profile.
    Config { class: Class },
    /// A class's identity could not be computed.
    Identity { class: Class, error: ProgramError },
}

impl fmt::Display for DeploymentError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            DeploymentError::NoClass => write!(f, "a deployment names no class"),
            DeploymentError::LeafNotDeployed { profile, class } => write!(
                f,
                "profile {profile}'s leaf class {} is not deployed",
                class.name()
            ),
            DeploymentError::ShapeTooLong { profile, positions } => write!(
                f,
                "profile {profile}'s shape has {positions} positions, more than \
                 MAX_BATCH_SHARDS, {MAX_BATCH_SHARDS}: no batch opens under it"
            ),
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

impl Deployment {
    /// The deployment of `classes` and `profiles`, each profile with its
    /// leaf class (`docs/spec/orchestration.md` §1.2, §1.5): each class,
    /// once and smallest first, at its menu — its table, its image read and
    /// derived, the derived config held to its R-profile, its identity — and
    /// [`Planning::default`]. Heavy: an identity commits every setup column
    /// of its class's image. What it refuses of `classes` and `profiles`
    /// alone — no class, a leaf class it does not run, a profile of more
    /// than `MAX_BATCH_SHARDS` shards — it refuses before any menu is made
    /// or any class derived.
    pub fn new(
        classes: &[Class],
        profiles: &[(Profile, Class)],
    ) -> Result<Deployment, DeploymentError> {
        let mut named = classes.to_vec();
        named.sort_unstable();
        named.dedup();
        if named.is_empty() {
            return Err(DeploymentError::NoClass);
        }
        if let Some((profile, &(_, class))) = profiles
            .iter()
            .enumerate()
            .find(|(_, (_, c))| !named.contains(c))
        {
            return Err(DeploymentError::LeafNotDeployed { profile, class });
        }
        // Its shard count, the length of its shape, which is not built.
        if let Some((profile, positions)) = profiles
            .iter()
            .map(|(p, _)| p.shards())
            .enumerate()
            .find(|&(_, n)| n > u64::from(MAX_BATCH_SHARDS))
        {
            return Err(DeploymentError::ShapeTooLong { profile, positions });
        }
        let classes = named
            .iter()
            .map(|&c| deploy(c, &Deployment::menu(&named, profiles, c)))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Deployment {
            classes,
            profiles: profiles.to_vec(),
            planning: Planning::default(),
        })
    }

    /// The reference deployment (`docs/spec/orchestration.md` §1.2): `N20`
    /// and `N22`, and the reference block's profile, whose leaf class is
    /// `N20`; its new jobs planned by [`Planning::REFERENCE`], the default.
    pub fn reference() -> Result<Deployment, DeploymentError> {
        Deployment::new(
            &[Class::N20, Class::N22],
            &[(Profile::reference(), Class::N20)],
        )
    }

    /// It, its new jobs planned by `planning` (`docs/spec/orchestration.md`
    /// §1.5). Panics for a policy that forms no tree
    /// ([`Planning::is_valid`]), a pinned tree of fewer than two children a
    /// join, which no join forms: a programmer's error here, where a record
    /// restored with one is refused ([`RecordError::Planning`]).
    pub fn with_planning(self, planning: Planning) -> Deployment {
        assert!(planning.is_valid(), "a join takes two proofs at least");
        Deployment { planning, ..self }
    }

    /// A new job's record (`docs/spec/orchestration.md` §4): its admitted
    /// list, its profiles in order as its routing, and its planning policy.
    pub fn record(&self) -> JobRecord {
        JobRecord {
            admitted: self.admitted(),
            routing: self.profiles.clone(),
            planning: self.planning,
        }
    }

    /// The menu of `class` in a deployment of `classes` and `profiles`
    /// (`docs/spec/orchestration.md` §1.2): every class's node shape, then
    /// the shapes of the profiles whose leaf class it is.
    pub fn menu(classes: &[Class], profiles: &[(Profile, Class)], class: Class) -> Menu {
        let leaves: Vec<Profile> = profiles
            .iter()
            .filter(|(_, c)| *c == class)
            .map(|(p, _)| p.clone())
            .collect();
        Menu::new(classes, &leaves)
    }

    /// The deployed `class`, or `None` for one it does not run.
    pub fn get(&self, class: Class) -> Option<&Deployed> {
        self.classes.iter().find(|d| d.class == class)
    }

    /// The admitted list: its classes' identities, smallest class first.
    pub fn admitted(&self) -> Vec<ProgramIdentity> {
        self.classes.iter().map(|d| d.identity).collect()
    }

    /// The public input of every node of the deployment at `layer`
    /// (`docs/spec/recursion.md` §1.1): the admitted list.
    pub fn input(&self, layer: u32) -> NodeInput {
        NodeInput {
            layer,
            admitted: self.admitted(),
        }
    }

    /// `recursion::cost` of a node of `class` at `layer` over `items`, at
    /// the class's table and the deployment's input; `None` for a class it
    /// does not run.
    pub fn cost(
        &self,
        class: Class,
        layer: u32,
        items: &[Item],
    ) -> Option<Result<Cost, PlanError>> {
        self.get(class).map(|d| d.cost(&self.input(layer), items))
    }
}

/// The leaf batch bound the deployment's tables are emitted at until stage
/// 5b's deployment carries its own `K` (`docs/spec/orchestration.md` §1).
pub const LEAF_K: usize = 8;

/// `class`'s table, its image read and derived, its identity: the leaf's
/// table over the standard pairs at [`LEAF_K`] until stage 5b's deployment
/// carries its supported pairs, `K` and `F`, and stage 4b a join's table.
fn deploy(class: Class, _menu: &Menu) -> Result<Deployed, DeploymentError> {
    let leaf = recursion::table::Leaf::new(class, &recursion::classes::standard_pairs(), LEAF_K)
        .map_err(|error| DeploymentError::Table { class, error })?;
    let table = recursion::table(&leaf).map_err(|error| DeploymentError::Table { class, error })?;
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
