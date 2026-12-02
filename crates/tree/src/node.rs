//! A deployment's nodes as they are proved (`docs/spec/orchestration.md`
//! §2.1, §4): each class's `recursion::NodeSetup`, built once from its
//! deployed table and program; a node of a class proved at a layer
//! ([`NodeSetup::prove`]); what a batch's or a node's job is to the
//! scheduler: its leaf class, its memory estimate, a class's fan-in.

use std::fmt;

use prover::{ProverError, ProverSetup};
use recursion::class::{class_of, Class};
use recursion::native::Item;
use recursion::{NodeProof, ProveError};
use verifier_core::{Kind, NodeInput, Profile, ProgramIdentity, VmConfig};

use crate::Deployment;

/// The bytes an entry of a batch's root successor class costs while it is
/// held and opened (`docs/spec/streaming.md` §2): 16 for the opening's
/// tables and 16 for the held shards' columns and openers, as the prover's
/// own cut counts them.
pub const BYTES_PER_ENTRY: u64 = 32;

/// `class`'s fan-in: the most children a join of it takes, the recursion
/// design's estimates in `docs/spec/orchestration.md` §1's table. What a
/// join's capacity holds is `recursion::cost`'s, asked as each join forms.
pub fn fan_in(class: Class) -> usize {
    match class {
        Class::N18 => 1,
        Class::N20 => 7,
        Class::N22 => 28,
    }
}

/// A deployment's nodes as they are proved (`docs/spec/orchestration.md`
/// §2.1 step 2): each class's table, its image derived and its prover
/// setup, whose key's identity is the deployment's for the class; the
/// deployment's profiles, which cut its blocks; and its admitted list.
pub struct NodeSetup {
    /// Smallest first, as the deployment runs them.
    pub classes: Vec<recursion::NodeSetup>,
    pub profiles: Vec<(Profile, Class)>,
    pub admitted: Vec<ProgramIdentity>,
}

/// Why a deployment's nodes cannot be set up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeSetupError {
    /// A class's program does not register.
    Prover { class: Class, error: ProverError },
    /// A class's key's identity is not the deployment's.
    Identity { class: Class },
    /// A class has no node shape.
    Shape { class: Class },
}

impl fmt::Display for NodeSetupError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            NodeSetupError::Prover { class, error } => {
                write!(f, "{}'s program does not register: {error:?}", class.name())
            }
            NodeSetupError::Identity { class } => write!(
                f,
                "{}'s key's identity is not the deployment's",
                class.name()
            ),
            NodeSetupError::Shape { class } => write!(f, "{} has no node shape", class.name()),
        }
    }
}

impl std::error::Error for NodeSetupError {}

impl NodeSetup {
    /// `deployment`'s nodes: each class's prover setup over its deployed
    /// program, its identity held to the deployment's. Heavy: each key
    /// commits every setup column of its class's image.
    pub fn new(deployment: &Deployment) -> Result<NodeSetup, NodeSetupError> {
        let mut classes = Vec::with_capacity(deployment.classes.len());
        for d in &deployment.classes {
            let class = d.class;
            let shape = class.shape().ok_or(NodeSetupError::Shape { class })?;
            let setup = ProverSetup::new(d.program.clone())
                .map_err(|error| NodeSetupError::Prover { class, error })?;
            if setup.vk.identity != d.identity {
                return Err(NodeSetupError::Identity { class });
            }
            classes.push(recursion::NodeSetup {
                table: d.table.clone(),
                shape,
                setup,
            });
        }
        Ok(NodeSetup {
            classes,
            profiles: deployment.profiles.clone(),
            admitted: deployment.admitted(),
        })
    }

    /// `class`'s, or `None` for one the deployment does not run.
    pub fn get(&self, class: Class) -> Option<&recursion::NodeSetup> {
        self.classes.iter().find(|n| n.class() == class)
    }

    /// The input of every node at `layer`: the admitted list.
    pub fn input(&self, layer: u32) -> NodeInput {
        NodeInput {
            layer,
            admitted: self.admitted.clone(),
        }
    }

    /// A node of `class` at `layer` over `items`, proved
    /// (`docs/spec/orchestration.md` §2.1): a leaf, at layer 1, by
    /// `recursion::prove_leaf`, which verifies it there; a join by
    /// `recursion::prove_node` under the deployment's input at its layer,
    /// verified by the parent that takes it, or by `Final`. Panics for a
    /// class the deployment does not run, which the scheduler never names.
    pub fn prove(
        &self,
        class: Class,
        layer: u32,
        items: &[Item],
        max_in_flight: usize,
    ) -> Result<NodeProof, ProveError> {
        let node = self.get(class).expect("a class of the deployment");
        if layer == 1 {
            recursion::prove_leaf(node, &self.admitted, items, max_in_flight)
        } else {
            recursion::prove_node(node, &self.input(layer), items, max_in_flight)
        }
    }

    /// The shapes a block of `config` is cut by (`docs/spec/orchestration.md`
    /// §1.2, §4): the shapes of the profiles that serve its config.
    pub fn shapes(&self, config: &VmConfig) -> Vec<Vec<Kind>> {
        self.profiles
            .iter()
            .filter(|(p, _)| p.serves(config))
            .filter_map(|(p, _)| p.shape())
            .collect()
    }

    /// The leaf class of a batch opened under `kinds`: the class whose menu
    /// holds that shape, its profile's leaf class.
    pub fn leaf_class(&self, kinds: &[Kind]) -> Option<Class> {
        self.profiles
            .iter()
            .find(|(p, _)| p.shape().as_deref() == Some(kinds))
            .map(|&(_, c)| c)
    }

    /// A node job's memory estimate (`docs/spec/orchestration.md` §4): its
    /// class's statement's in-flight window at `max_in_flight`, and its one
    /// batch's opening, [`BYTES_PER_ENTRY`] an entry of `𝔫(c)`'s root class.
    pub fn memory(&self, class: Class, max_in_flight: usize) -> Option<u64> {
        let node = self.get(class)?;
        let counts: Vec<u32> = class.profile().families.iter().map(|f| f.2).collect();
        let window = node.setup.window_bytes(&counts, max_in_flight);
        let opening = BYTES_PER_ENTRY.saturating_mul(class_of(&node.shape) as u64);
        Some(window.saturating_add(opening))
    }
}
