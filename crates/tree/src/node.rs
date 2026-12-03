//! A deployment's nodes as they are proved (`docs/spec/orchestration.md`
//! §2.1, §4): each class's `recursion::NodeSetup`, built once from its
//! deployed table and program; a node of a class proved at a layer
//! ([`NodeSetup::prove`]); what a block's, a batch's or a node's job is to
//! the scheduler: a block's [`routes`], each a shape and its batches' leaf
//! class, a node job's memory estimate, a class's fan-in.

use std::fmt;

use prover::{FamilyRegistration, ProverError, ProverSetup};
use recursion::class::Class;
use recursion::native::Item;
use recursion::{NodeProof, ProveError, Table};
use verifier_core::{Kind, NodeInput, Profile, ProgramIdentity, VmConfig};

use crate::{Deployment, JobRecord, Planning};

/// The bytes an entry of a batch's root successor class costs while it is
/// held and opened (`docs/spec/streaming.md` §2): 16 for the opening's
/// tables and 16 for the held shards' columns and openers, as the prover's
/// own cut counts them.
pub const BYTES_PER_ENTRY: u64 = 32;

/// The **opening allowance** of a batch opened under `shape`
/// (`docs/spec/orchestration.md` §4, "The opening allowance"): what its
/// opening holds at once beside its held shards, the one figure the tree
/// prices an opening at — a pinned block's before pass 1 and in its plan,
/// and a node job's own: `prover::opening_bytes_of(shape)`, the opening's
/// peak from its simultaneous allocations, its padded positions included
/// (`docs/spec/streaming.md` §2), 15.09 GiB for the reference shape.
pub fn opening_allowance(shape: &[Kind]) -> u64 {
    prover::opening_bytes_of(shape)
}

/// A deployed class's fan-in (`docs/spec/orchestration.md` §1, §1.4): the
/// most children a join of it takes, as its table at its menu estimates
/// them, `recursion::cost::fan_in`. What a join's capacity holds is
/// `recursion::cost`'s, asked as each join forms.
pub fn fan_in(table: &Table) -> usize {
    recursion::cost::fan_in(table)
}

/// A route of a block bound for recursion (`docs/spec/orchestration.md` §4,
/// "The cut for recursion"): a shape its batches may be cut by; the shard
/// counts, in the config's order, of the profile that names it, the
/// statement the shape is of, whose held total is a full batch's under it
/// ("Admission under `Pinned`"); and the class of the leaf of a batch cut by
/// it, chosen as the block is routed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Route {
    pub shape: Vec<Kind>,
    pub counts: Vec<u32>,
    pub class: Class,
}

/// The routes of a block of `config` (`docs/spec/orchestration.md` §4): of
/// `profiles`, a deployment's in its order, those that serve `config`
/// (`Profile::serves`) and whose leaf class is `affordable`, each shape
/// once, with the counts, in the config's order, and the class of the first
/// profile that names it. None where no profile serves the config, or none
/// of an affordable class: the block is refused before any job. A profile
/// whose class is not affordable drops out and refuses no block another
/// serves. Under `Planning::Eager` a class is affordable where the machine
/// affords it; `Planning::Pinned` asks no class to be, `|_| true`, so its
/// routes are the deployment's alone.
///
/// A batch's class is its block's route for the shape it was cut under,
/// never a class looked up by shape among every profile: two profiles may
/// name one shape and different classes, of one config or of two.
pub fn routes(
    profiles: &[(Profile, Class)],
    config: &VmConfig,
    affordable: impl Fn(Class) -> bool,
) -> Vec<Route> {
    let mut routes: Vec<Route> = Vec::new();
    for (profile, class) in profiles {
        if !profile.serves(config) || !affordable(*class) {
            continue;
        }
        let Some(shape) = profile.shape() else {
            continue;
        };
        if routes.iter().all(|r| r.shape != shape) {
            // A profile that serves the config names each of its families.
            let count = |f: u32| {
                profile
                    .families
                    .iter()
                    .find(|p| p.0 == f)
                    .map_or(0, |p| p.2)
            };
            routes.push(Route {
                shape,
                counts: config.families.iter().map(|&(f, _)| count(f)).collect(),
                class: *class,
            });
        }
    }
    routes
}

/// A deployment's nodes as they are proved (`docs/spec/orchestration.md`
/// §2.1 step 2): each class's table, its image derived and its prover
/// setup, whose key's identity is the deployment's for the class; the
/// deployment's profiles, which cut its blocks; its admitted list; and the
/// planning policy its new jobs take.
pub struct NodeSetup {
    /// Smallest first, as the deployment runs them.
    pub classes: Vec<recursion::NodeSetup>,
    pub profiles: Vec<(Profile, Class)>,
    pub admitted: Vec<ProgramIdentity>,
    /// The deployment's, for a new job ([`NodeSetup::record`]); a retry runs
    /// under its own record's.
    pub planning: Planning,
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
            planning: deployment.planning,
        })
    }

    /// A new job's record in the deployment (`docs/spec/orchestration.md`
    /// §4): its admitted list, its profiles in order as its routing, and its
    /// planning policy, as `Deployment::record` makes it.
    pub fn record(&self) -> JobRecord {
        JobRecord {
            admitted: self.admitted.clone(),
            routing: self.profiles.clone(),
            planning: self.planning,
        }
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

    /// The routes of a block of `config` in the deployment, its classes that
    /// are `affordable` ([`routes`]).
    pub fn routes(&self, config: &VmConfig, affordable: impl Fn(Class) -> bool) -> Vec<Route> {
        routes(&self.profiles, config, affordable)
    }

    /// A node job's memory estimate (`docs/spec/orchestration.md` §4): its
    /// class's statement's in-flight window beside the held shards at
    /// `max_in_flight` (`ProverSetup::window_beside_held`), its one batch's
    /// [`opening_allowance`] under `𝔫(c)`, and its statement's held total,
    /// every shard held at its family's bound (`ProverSetup::held_bytes`):
    /// the statement is one batch, which closes at exit, so each shard proved
    /// is held until then.
    pub fn memory(&self, class: Class, max_in_flight: usize) -> Option<u64> {
        let node = self.get(class)?;
        let counts: Vec<u32> = class.profile().families.iter().map(|f| f.2).collect();
        let (families, config) = (&node.setup.families, &node.setup.vk.config);
        Some(node_memory_of(
            families,
            config,
            &counts,
            &node.shape,
            max_in_flight,
        ))
    }
}

/// [`NodeSetup::memory`] of a node statement of `config` and shard counts
/// `counts`, its families registered as `families` (`prover::register`),
/// opened under `shape`, at `max_in_flight`:
/// `prover::window_beside_held_of`, [`opening_allowance`] and
/// `prover::held_bytes_of`. It needs no key.
///
/// What was [`BYTES_PER_ENTRY`] an entry of the shape's root class splits:
/// its 16 for the opening's tables is the opening allowance, the opening's
/// own peak; and its 16 for the held shards is their own bound, every shard
/// of the one batch held. A shard in flight holds its held part within that
/// total, so the window is the shards in flight beside it.
fn node_memory_of(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    shape: &[Kind],
    max_in_flight: usize,
) -> u64 {
    let window = prover::window_beside_held_of(families, config, counts, max_in_flight);
    let held = prover::held_bytes_of(families, config, counts);
    window
        .saturating_add(opening_allowance(shape))
        .saturating_add(held)
}

#[cfg(test)]
mod tests {
    use super::*;
    use constants::family;

    /// The config whose families are `profile`'s, at its heights.
    fn config_of(profile: &Profile) -> VmConfig {
        let mut families: Vec<(u32, u32)> =
            profile.families.iter().map(|&(f, h, _)| (f, h)).collect();
        families.sort_unstable();
        VmConfig {
            families,
            bytecode_size_words: 0,
        }
    }

    /// `profile`'s shard counts in `config`'s order, one for each of its
    /// families.
    fn counts_of(profile: &Profile, config: &VmConfig) -> Vec<u32> {
        let count = |f: u32| profile.families.iter().find(|p| p.0 == f).map(|p| p.2);
        let counts = config.families.iter().map(|&(f, _)| count(f));
        counts
            .collect::<Option<_>>()
            .expect("the profile serves the config")
    }

    /// The reference profile with `ATOMICS` at `2^20` and no shard: another
    /// config, the reference's shape.
    fn with_atomics() -> Profile {
        let mut p = Profile::reference();
        p.families.push((family::ATOMICS, 1 << 20, 0));
        p
    }

    /// **A batch's class is its own block's route** (`docs/spec/orchestration.md`
    /// §3.1, §4): two configs' profiles of one shape, the other config's named
    /// first with `N22`. A block of the reference config routes the shape to
    /// `N20`, its own profile's class, where a lookup by shape among every
    /// profile found `N22`; a block of the other config routes it to `N22`.
    #[test]
    fn a_batch_class_is_its_own_blocks_route() {
        let reference = Profile::reference();
        let other = with_atomics();
        let shape = reference.shape().expect("the reference shape");
        assert_eq!(
            other.shape().as_ref(),
            Some(&shape),
            "one shape, two configs"
        );
        let profiles = [(other.clone(), Class::N22), (reference.clone(), Class::N20)];
        let all = |_: Class| true;
        let (config, others) = (config_of(&reference), config_of(&other));
        assert_eq!(
            routes(&profiles, &config, all),
            [Route {
                shape: shape.clone(),
                counts: counts_of(&reference, &config),
                class: Class::N20
            }]
        );
        assert_eq!(
            routes(&profiles, &others, all),
            [Route {
                shape,
                counts: counts_of(&other, &others),
                class: Class::N22
            }]
        );
    }

    /// **Routes keep affordable classes, each shape once**
    /// (`docs/spec/orchestration.md` §4): one config's two profiles of one
    /// shape route it to the first one's class; one whose class is not
    /// affordable drops out and the other routes the block, where the block
    /// used to be refused; and none affordable, or a config no profile
    /// serves, one without a family the profiles name, leaves no route,
    /// which refuses the block.
    #[test]
    fn routes_keep_affordable_classes_each_shape_once() {
        let reference = Profile::reference();
        let config = config_of(&reference);
        let shape = reference.shape().expect("the reference shape");
        let counts = counts_of(&reference, &config);
        let profiles = [(reference.clone(), Class::N22), (reference, Class::N20)];
        let route = |class| Route {
            shape: shape.clone(),
            counts: counts.clone(),
            class,
        };
        assert_eq!(routes(&profiles, &config, |_| true), [route(Class::N22)]);
        assert_eq!(
            routes(&profiles, &config, |c| c != Class::N22),
            [route(Class::N20)],
            "an unaffordable class refuses no block another serves"
        );
        assert!(routes(&profiles, &config, |_| false).is_empty());
        let mut fewer = config;
        fewer.families.retain(|&(f, _)| f != family::MPT_ROUNDS);
        assert!(
            routes(&profiles, &fewer, |_| true).is_empty(),
            "a config no profile serves"
        );
    }

    /// **A node job's estimate holds every shard of its one batch**
    /// (`docs/spec/orchestration.md` §4, "Resources"), key-free over each
    /// class's node statement, its profile's counts at its config's heights:
    /// `BatchCut::for_node` cuts it as one batch, every position, which
    /// closes at exit, so every shard proved is held until then. Its estimate
    /// at `k` is the window beside the held shards at `k`, a shard in flight
    /// holding its held part within that total, the opening allowance of
    /// `𝔫(c)` and the held total. `N20`'s 14 shards hold 5.97 GiB and its
    /// opening 5.36 GiB, at eight shards in flight an estimate of 28.00 GiB;
    /// `N22`'s 24 hold 8.83 GiB and its opening 7.67, at eight 51.85 GiB.
    #[test]
    fn a_node_jobs_estimate_holds_every_shard_of_its_one_batch() {
        let gib = |bytes: u64| format!("{:.2}", bytes as f64 / (1u64 << 30) as f64);
        for (class, figures) in [
            (Class::N20, ["5.97", "5.36", "28.00"]),
            (Class::N22, ["8.83", "7.67", "51.85"]),
        ] {
            let config = VmConfig {
                families: class.config(),
                bytecode_size_words: 0,
            };
            let registered = prover::register(&config).expect("every family registers");
            let profile = class.profile();
            let counts: Vec<u32> = profile.families.iter().map(|f| f.2).collect();
            let shape = class.shape().expect("its node shape");
            let lead = profile
                .families
                .iter()
                .filter(|f| [family::INIT_TEARDOWN, family::ZERO_WINDOWS].contains(&f.0))
                .map(|f| f.2 as usize)
                .sum();
            let cut = prover::BatchCut::for_node(shape.clone());
            let batches = prover::opening_batches(&shape, lead, &cut).expect("its own shape");
            let shards = shape.len() as u32;
            assert_eq!(prover::PlannedBatch::ranges(&batches), [[0, shards]]);
            let held = prover::held_bytes_of(&registered, &config, &counts);
            let opening = opening_allowance(&shape);
            for k in 1..=8 {
                let window = prover::window_beside_held_of(&registered, &config, &counts, k);
                let estimate = node_memory_of(&registered, &config, &counts, &shape, k);
                assert_eq!(estimate, window + opening + held, "{}", class.name());
            }
            let estimate = node_memory_of(&registered, &config, &counts, &shape, 8);
            let shown = [held, opening, estimate].map(gib);
            println!(
                "{}: {shards} shards, held {}, opening allowance {}, at eight {}",
                class.name(),
                shown[0],
                shown[1],
                shown[2]
            );
            assert_eq!(shown, figures, "{}", class.name());
        }
    }
}
