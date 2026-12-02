//! The proof tree, `docs/spec/orchestration.md`: how a list of blocks
//! becomes one final proof.
//!
//! - The [`Deployment`] (§1.5): the classes it runs, each [`Deployed`] with
//!   its menu, its table, the program its image derives and its identity;
//!   the admitted list those identities make, and the `NodeInput` every
//!   node of the deployment takes.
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
pub use node::{fan_in, routes, NodeSetup, NodeSetupError, Route};
pub use prove::{prove, FinalProof, JobReport, Options, TreeError};
pub use schedule::{ClassPolicy, Fit, Policy, ScheduleError, Scheduler, Started, Unbounded};

use std::fmt;

use loader::LoaderError;
use program::ProgramError;
use prover::Program;
use recursion::class::{Class, Menu};
use recursion::native::Item;
use recursion::{Cost, PlanError, Table, TableError};
use verifier_core::{NodeInput, Profile, ProgramIdentity};

/// A class as a deployment runs it (`docs/spec/orchestration.md` §1.5).
#[derive(Clone, Debug)]
pub struct Deployed {
    pub class: Class,
    /// Its table at its menu, `table.menu`: what its image holds, and where
    /// a plan finds each call's program.
    pub table: Table,
    /// Its image, read and derived: the class's R-profile at its heights,
    /// which its prover setup is built from.
    pub program: Program,
    /// Its identity (`docs/spec/program.md` §8), a function of its table.
    pub identity: ProgramIdentity,
}

impl Deployed {
    /// Its menu (`docs/spec/orchestration.md` §1.2).
    pub fn menu(&self) -> &Menu {
        &self.table.menu
    }

    /// `recursion::cost` of a node of it under `input`, over `items`.
    pub fn cost(&self, input: &NodeInput, items: &[Item]) -> Result<Cost, PlanError> {
        recursion::cost(&self.table, input, items)
    }
}

/// A deployment (`docs/spec/orchestration.md` §1.5): its classes, as it
/// runs them, and its profiles, each with its leaf class.
#[derive(Clone, Debug)]
pub struct Deployment {
    /// Smallest first, each once: their identities in this order are the
    /// admitted list.
    pub classes: Vec<Deployed>,
    /// In the order the deployment names them.
    pub profiles: Vec<(Profile, Class)>,
}

/// Why a deployment cannot be built.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeploymentError {
    /// It names no class.
    NoClass,
    /// The leaf class of its `profile`-th profile is not one of its classes.
    LeafNotDeployed { profile: usize, class: Class },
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
    /// derived, the derived config held to its R-profile, its identity. Heavy:
    /// an identity commits every setup column of its class's image.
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
        let classes = named
            .iter()
            .map(|&c| deploy(c, &Deployment::menu(&named, profiles, c)))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Deployment {
            classes,
            profiles: profiles.to_vec(),
        })
    }

    /// The reference deployment (`docs/spec/orchestration.md` §1.2): `N20`
    /// and `N22`, and the reference block's profile, whose leaf class is
    /// `N20`.
    pub fn reference() -> Result<Deployment, DeploymentError> {
        Deployment::new(
            &[Class::N20, Class::N22],
            &[(Profile::reference(), Class::N20)],
        )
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

/// `class` at `menu`: its table, its image read and derived, its identity.
fn deploy(class: Class, menu: &Menu) -> Result<Deployed, DeploymentError> {
    let table =
        recursion::table(class, menu).map_err(|error| DeploymentError::Table { class, error })?;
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
