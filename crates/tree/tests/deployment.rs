//! A deployment (`docs/spec/orchestration.md` §1.2, §1.5): each class's menu
//! its classes' node shapes, then its own profiles'; what it refuses before
//! it builds anything, a profile longer than a batch among it; and, heavy, each class's image deriving its config,
//! two classes two identities, the reference deployment's admitted list and
//! the input every node takes, and its cost at a class it runs.

use constants::family;
use loader::load_elf;
use recursion::class::{Class, Menu};
use recursion::native::Refusal;
use recursion::node::NOTHING;
use recursion::{PlanError, TableError};
use tree::{Deployment, DeploymentError, JobRecord, Planning};
use verifier_core::{fam_digest, NodeInput, Profile, MAX_BATCH_SHARDS};

/// **A class's menu is every class's node shape, then its own profiles'**
/// (`docs/spec/orchestration.md` §1.2): the reference deployment's are
/// `Menu::reference`'s, whatever order the classes are named in; with every
/// class, every class joins every class and `N20` alone verifies the
/// reference profile.
#[test]
fn each_class_menu_is_the_node_shapes_then_its_own_profiles() {
    let reference = [(Profile::reference(), Class::N20)];
    let classes = [Class::N20, Class::N22];
    for class in classes {
        assert_eq!(
            Deployment::menu(&classes, &reference, class),
            Menu::reference(class),
            "{}",
            class.name()
        );
    }
    assert_eq!(
        Deployment::menu(
            &[Class::N22, Class::N20, Class::N22],
            &reference,
            Class::N20
        ),
        Menu::reference(Class::N20),
        "each class once, smallest first"
    );

    let nodes: Vec<_> = Class::ALL
        .iter()
        .map(|c| c.shape().expect("a node shape"))
        .collect();
    let shape = Profile::reference().shape().expect("the reference shape");
    for class in Class::ALL {
        let mut want = nodes.clone();
        if class == Class::N20 {
            want.push(shape.clone());
        }
        assert_eq!(
            Deployment::menu(&Class::ALL, &reference, class).shapes(),
            want,
            "{}",
            class.name()
        );
    }
}

/// **A deployment refuses** naming no class, and a profile whose leaf class
/// it does not run, before it builds any table.
#[test]
fn a_deployment_refuses_no_class_and_a_leaf_class_it_does_not_run() {
    assert_eq!(
        Deployment::new(&[], &[]).err(),
        Some(DeploymentError::NoClass)
    );
    let leaf = |class: Class| (Profile::reference(), class);
    assert_eq!(
        Deployment::new(&[Class::N22], &[leaf(Class::N20)]).err(),
        Some(DeploymentError::LeafNotDeployed {
            profile: 0,
            class: Class::N20
        })
    );
    assert_eq!(
        Deployment::new(&[Class::N20], &[leaf(Class::N20), leaf(Class::N22)]).err(),
        Some(DeploymentError::LeafNotDeployed {
            profile: 1,
            class: Class::N22
        })
    );
}

/// The reference profile with `family`'s `(family, height, count)` made
/// what `change` makes it.
fn reference_with(family: u32, change: impl Fn(&mut (u32, u32, u32))) -> Profile {
    let mut profile = Profile::reference();
    profile
        .families
        .iter_mut()
        .filter(|f| f.0 == family)
        .for_each(change);
    profile
}

/// **A deployment refuses a profile longer than a batch before it derives a
/// class** (`docs/spec/orchestration.md` §1.5): the reference profile with
/// 223 `POSEIDON2_ROUNDS` shards, 257 positions, one past
/// `MAX_BATCH_SHARDS`, can open no batch, and the prover refuses a cut
/// whose menu holds its shape: `ShapeTooLong`, naming it and its
/// positions. Beside it, first, a canary: the reference profile with
/// `MPT_ROUNDS` at a height no circuit has, which nothing but `N20`'s table
/// refuses. The refusal names the long profile and not the canary's table,
/// so it came before any table was emitted or image derived. At 256
/// positions the profile passes, and the deployment goes on to emit `N20`'s
/// table, which the canary stops, `Table`, before any image: emitting it
/// takes a second or two, and nothing heavier runs.
#[test]
#[ignore = "K-shard stage 5b: a deployment's tables are the leaf's over the standard pairs until its deployment carries its supported pairs, K and F"]
fn a_deployment_refuses_a_profile_longer_than_a_batch_before_it_derives_a_class() {
    let canary = reference_with(family::MPT_ROUNDS, |f| f.1 = (1 << 16) + 1);
    let rounds = |count: u32| reference_with(family::POSEIDON2_ROUNDS, move |f| f.2 = count);
    let (long, edge) = (rounds(223), rounds(222));
    assert_eq!(edge.shards(), u64::from(MAX_BATCH_SHARDS));
    assert_eq!(long.shards(), u64::from(MAX_BATCH_SHARDS) + 1);
    let deploy = |profile: Profile| {
        let profiles = [(canary.clone(), Class::N20), (profile, Class::N20)];
        Deployment::new(&[Class::N20], &profiles).err()
    };
    assert_eq!(
        deploy(long),
        Some(DeploymentError::ShapeTooLong {
            profile: 1,
            positions: 257
        })
    );
    match deploy(edge) {
        Some(DeploymentError::Table {
            class: Class::N20,
            error: TableError::NoCircuit { family: f, .. },
        }) => assert_eq!(f, family::MPT_ROUNDS),
        other => panic!("256 positions pass, to N20's table and the canary: {other:?}"),
    }
}

/// **Each class's image derives its config, and two classes have two
/// identities** (`docs/spec/orchestration.md` §1.5, `docs/spec/program.md`
/// §8): each class deployed alone, its menu its own node shape; its image,
/// emitted again from its table, loads and derives the class's R-profile, the
/// deployment's program, and the deployment's identity; its admitted list
/// that identity, and its input at layer 1 that list, round-tripping its
/// 1,032 bytes, its `fam` the list's digest.
#[test]
#[ignore = "heavy: commits every setup column of two node images, twice"]
fn each_class_derives_its_config_and_two_classes_two_identities() {
    let mut ids = Vec::new();
    for class in Class::ALL {
        let name = class.name();
        let d = Deployment::new(&[class], &[]).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(d.classes.len(), 1);
        let node = d.get(class).expect("its one class");

        let img = load_elf(&recursion::image(&node.table)).expect("the image loads");
        let (tables, config) =
            program::decode_program(&img, &class.params()).expect("the image derives");
        assert_eq!(config.families, class.config(), "{name}: its R-profile");
        assert_eq!(config, node.program.config, "{name}: the deployment's");
        let id = program::program_identity(&img, &tables, &config).expect("an identity");
        assert_eq!(id, node.identity, "{name}: one identity");

        assert_eq!(d.admitted(), [id]);
        let input = d.input(1);
        assert_eq!(
            input,
            NodeInput {
                layer: 1,
                admitted: vec![id]
            }
        );
        assert_eq!(NodeInput::from_bytes(&input.to_bytes()), Ok(input.clone()));
        assert_eq!(input.fam(), fam_digest(&[id]));
        ids.push(id);
    }
    assert_ne!(ids[0], ids[1], "two classes, two identities");
}

/// **The reference deployment admits `N20` and `N22`**
/// (`docs/spec/orchestration.md` §1.2, §1.5): its classes in order at
/// `Menu::reference`'s menus, each deriving its R-profile; its admitted list
/// their two identities, `N22`'s not that of `N22` deployed alone, whose menu
/// differs; the input at any layer that list and its digest; no cost at a
/// class a deployment does not run, `N20` beside `N22` alone, and a node of
/// no item refused at `FINISH`. Its new jobs are planned by
/// `Planning::REFERENCE`, version 2, the default, and its record is its
/// list, its one profile as its routing and that policy, or the one it is
/// given: `Eager`, to roll back.
#[test]
#[ignore = "heavy: commits every setup column of three node images"]
fn the_reference_deployment_admits_n20_and_n22() {
    let d = Deployment::reference().unwrap_or_else(|e| panic!("{e}"));
    let classes: Vec<Class> = d.classes.iter().map(|n| n.class).collect();
    assert_eq!(classes, [Class::N20, Class::N22]);
    assert_eq!(d.profiles, [(Profile::reference(), Class::N20)]);
    for node in &d.classes {
        assert_eq!(node.program.config.families, node.class.config());
    }
    let admitted = d.admitted();
    assert_eq!(admitted, [d.classes[0].identity, d.classes[1].identity]);
    assert_ne!(admitted[0], admitted[1]);
    assert_eq!(d.planning, Planning::REFERENCE, "the default");
    let record = JobRecord {
        admitted: admitted.clone(),
        routing: vec![(Profile::reference(), Class::N20)],
        planning: Planning::REFERENCE,
    };
    assert_eq!(d.record(), record);
    let eager = d.clone().with_planning(Planning::Eager).record();
    assert_eq!(
        eager,
        JobRecord {
            planning: Planning::Eager,
            ..record
        }
    );
    let alone = Deployment::new(&[Class::N22], &[]).unwrap_or_else(|e| panic!("{e}"));
    assert_ne!(
        alone.admitted(),
        [admitted[1]],
        "a class's identity is its menu's"
    );
    for layer in [1, 2, 255] {
        let input = d.input(layer);
        assert_eq!((input.layer, &input.admitted), (layer, &admitted));
        assert_eq!(input.fam(), fam_digest(&admitted));
        assert_eq!(NodeInput::from_bytes(&input.to_bytes()), Ok(input.clone()));
    }

    assert!(alone.get(Class::N20).is_none());
    assert!(alone.cost(Class::N20, 1, &[]).is_none());
    match d.cost(Class::N20, 1, &[]) {
        Some(Err(PlanError::Refused(Refusal::Call(f)))) => assert_eq!(f.class, NOTHING),
        other => panic!("a node of nothing: {other:?}"),
    }
}
