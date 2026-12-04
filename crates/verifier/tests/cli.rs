//! The `verifier` CLI's one form, `verifier final <admitted> <dir> <stem>`
//! (`docs/tools.md` §6): a final proof's four files, which
//! `verifier::proof_archive::write_final` writes, and the verifier's admitted
//! list, which `write_admitted` writes. Accepted, exit 0 and the claims on
//! stdout, a line each; refused, exit 1 and nothing on stdout, the file or
//! the check named; a usage error, exit 2 and the usage line naming `final`,
//! before any file of the proof is read.
//!
//! **Light**, in every workspace run, proving nothing:
//! - the retired `block` form, as it was invoked, and the verb-less form
//!   before it are usage errors naming `final`, as is every other invocation
//!   but `final` and three operands;
//! - an `<admitted>` not of its form is a usage error, whatever the proof;
//! - a final proof with a file missing or cut short is refused, the file
//!   named, and so is a block's archive, which has no `.claims`;
//! - a synthetic final proof — a key over the registry's circuits, a block of
//!   shells whose statement is a top node's — is refused at F1 and F2 by
//!   verifiers admitting other lists, at F2 when its statement is not a top
//!   node's, and at F3: exited 7, its shells, a `.public` not its block's.
//!   F4 to F6 read a journal that only a verified block proves.
//!
//! **Heavy**, `#[ignore]`d for the dev server:
//! - a real final proof, `guests/public-io`'s block in batches of `K = 4`, a
//!   leaf of `N22` a batch and the join closing them, the top of a tree of
//!   one join: accepted
//!   from its files with its one claim on stdout; refused altered at F1, F2,
//!   F3 and F6; and the block's own files refused as no final proof, its
//!   key's identity admitted or not;
//! - `guests/echo` standing in for a top node, as `tests/final_proof.rs` uses
//!   it, proved over a journal listing an open segment, F4, and over one whose
//!   setup claim is false, F5: what no honest node proves.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

use constants::family;
use constants::recursion::FAM_MAX;
use field::{Fp, Fp2};
use verifier::proof_archive::{write_admitted, write_final, write_proof, FinalPaths};
use verifier::{
    BlockClaim, BlockProof, NodeInput, NodeJournal, ProgramIdentity, PublicInputs, SetupClaim,
    VerifyingKey,
};
use verifier_core::wire::Writer;
use verifier_core::{
    claims_chain, write_claims, BoundaryFinals, Commitment, GkrProof, Opening, OpeningBatch,
    ShardProof, SETUP_VARS, ZERO_DIGEST,
};

/// The usage line, which names the one form.
const USAGE: &str = "usage: verifier final <admitted> <dir> <stem>";

/// `verify_final`'s refusals as the CLI prints them, `VerifyError`'s display
/// (`docs/spec/proof.md` §10.4).
const F1: &str = "statement: the key's identity is not an admitted one";
const F2: &str = "statement: the node's admitted identities are not the verifier's";
const F4: &str = "statement: the journal lists an open segment";
const F5: &str = "opening: the setup claim does not hold";
const F6_COUNT: &str = "statement: the claims are not as many as the journal's";
const F6_CHAIN: &str = "statement: the claims are not the journal's chain";

// ---------------------------------------------------------------------------
// Running the binary
// ---------------------------------------------------------------------------

/// One run of the binary: its exit code and its two streams.
struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Run {
    /// Refused: exit 1, nothing on stdout, `why` on stderr.
    fn refused(&self, why: &str) {
        assert_eq!(self.code, 1, "refused for {why:?}: {}", self.stderr);
        assert!(self.stdout.is_empty(), "nothing on stdout: {}", self.stdout);
        assert!(
            self.stderr.contains(why),
            "{why:?} on stderr: {}",
            self.stderr
        );
    }

    /// A usage error: exit 2, nothing on stdout, `why` and the usage line
    /// naming `final` on stderr.
    fn usage(&self, why: &str) {
        assert_eq!(self.code, 2, "a usage error for {why:?}: {}", self.stderr);
        assert!(self.stdout.is_empty(), "nothing on stdout: {}", self.stdout);
        assert!(
            self.stderr.contains(why),
            "{why:?} on stderr: {}",
            self.stderr
        );
        assert!(
            self.stderr.contains(USAGE),
            "the usage line: {}",
            self.stderr
        );
    }
}

/// `verifier` with `args`.
fn cli<S: AsRef<OsStr>>(args: &[S]) -> Run {
    let out = Command::new(env!("CARGO_BIN_EXE_verifier"))
        .args(args)
        .output()
        .expect("running the verifier");
    Run {
        code: out.status.code().expect("an exit code"),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// `verifier final <admitted> <dir> <stem>`.
fn final_form(admitted: &Path, dir: &Path, stem: &str) -> Run {
    cli(&[
        OsStr::new("final"),
        admitted.as_os_str(),
        dir.as_os_str(),
        OsStr::new(stem),
    ])
}

/// A directory of the test `name`'s own: the tests of one binary share a
/// pid.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("cli-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

/// `ids` as an `<admitted>` file in `dir`, `<name>.admitted`.
fn admitted_file(dir: &Path, name: &str, ids: &[ProgramIdentity]) -> PathBuf {
    let path = dir.join(format!("{name}.admitted"));
    write_admitted(&path, ids).expect("the admitted list writes");
    path
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A claim as the CLI prints it: `<identity> <io>`, each digest's lanes'
/// canonical bytes in order as lowercase hex, then a newline.
fn claim_line(claim: &BlockClaim) -> String {
    let io: Vec<u8> = claim.io.iter().flat_map(|lane| lane.to_bytes()).collect();
    format!("{} {}\n", hex(&claim.identity.to_bytes()), hex(&io))
}

/// Eight distinct nonzero lanes, apart for every seed.
fn identity(seed: u64) -> ProgramIdentity {
    ProgramIdentity(core::array::from_fn(|i| {
        Fp::from_u64(100 * seed + i as u64 + 1)
    }))
}

// ---------------------------------------------------------------------------
// The forms
// ---------------------------------------------------------------------------

/// **`block` is retired** (`docs/tools.md` §6): invoked as it was, with its
/// key, identity, statement and block, or with fewer operands, it is a usage
/// error naming `final`; so is the form before it, a key, an identity and
/// loose shard proofs with no verb. None of the files named exists, so a form
/// that read one would be refused, exit 1, not a usage error.
#[test]
fn the_block_form_is_retired() {
    let identity = "0".repeat(128);
    for args in [
        vec![
            "block",
            "top.vk",
            identity.as_str(),
            "top.public",
            "top.block",
        ],
        vec!["block"],
        vec!["block", "top.block"],
    ] {
        let run = cli(&args);
        run.usage("`block` is retired");
        assert!(run.stderr.contains("only a final proof"), "{}", run.stderr);
    }
    cli(&[
        "top.vk",
        identity.as_str(),
        "top.public",
        "0.proof",
        "1.proof",
    ])
    .usage("expected the verb `final`");
}

/// **Every other invocation is a usage error, before any file of the proof
/// is read**: no argument, another verb, `final` with other than three
/// operands, and an `<admitted>` that is not there or not of its form — empty,
/// its last line unterminated, a blank line, a line a digit short or long,
/// uppercase, a carriage return, a space, a lane at or above `p`, `FAM_MAX + 1`
/// lines — each named. The proof named, `<dir>/absent`, does not exist: a
/// list of 1 or of `FAM_MAX` identities passes to it, and it is refused,
/// exit 1, at its key.
#[test]
fn bad_arguments_are_usage_errors_before_any_file_of_the_proof_is_read() {
    let dir = scratch("usage");
    let admitted = admitted_file(&dir, "deployment", &[identity(1)]);
    let list = admitted.as_os_str();
    let d = dir.as_os_str();
    let absent = OsStr::new("absent");

    cli::<&str>(&[]).usage("expected the verb `final`");
    for verb in ["verify", "FINAL", "--final"] {
        cli(&[OsStr::new(verb), list, d, absent]).usage("expected the verb `final`");
    }
    let operands = "`final` takes the admitted list, a directory and a stem";
    for args in [
        vec![OsStr::new("final")],
        vec![OsStr::new("final"), list],
        vec![OsStr::new("final"), list, d],
        vec![OsStr::new("final"), list, d, absent, absent],
    ] {
        cli(&args).usage(operands);
    }

    let line = format!("{}\n", hex(&identity(1).to_bytes()));
    assert_eq!(line.len(), 129);
    let not_its_form = [
        ("empty", String::new()),
        ("unterminated", line.trim_end().to_string()),
        ("blank-line", format!("{line}\n{line}")),
        ("short-line", format!("{}\n", &line[..127])),
        ("long-line", format!("{}0\n", line.trim_end())),
        ("uppercase", line.to_uppercase()),
        ("carriage-return", line.replace('\n', "\r\n")),
        ("space", format!(" {line}")),
        (
            "non-canonical",
            format!("{}{}\n", "f".repeat(16), "0".repeat(112)),
        ),
        ("too-many", line.repeat(FAM_MAX + 1)),
    ];
    for (name, text) in not_its_form {
        let path = dir.join(format!("{name}.admitted"));
        std::fs::write(&path, &text).expect("the file writes");
        final_form(&path, &dir, "absent").usage(&path.display().to_string());
    }
    let missing = dir.join("missing.admitted");
    final_form(&missing, &dir, "absent").usage(&missing.display().to_string());

    for n in [1, FAM_MAX] {
        let ids: Vec<ProgramIdentity> = (0..n as u64).map(identity).collect();
        let path = admitted_file(&dir, &format!("of-{n}"), &ids);
        final_form(&path, &dir, "absent").refused("absent.vk");
    }
    std::fs::remove_dir_all(&dir).ok();
}

// ---------------------------------------------------------------------------
// A synthetic final proof
// ---------------------------------------------------------------------------

/// A commitment of group `g` — 0, 1, 2 for `M`, `W`, `S` — of family `f`'s
/// columns' shape at `2^vars` rows, every lane zero.
fn zeros(f: u32, vars: u32, g: usize) -> Commitment {
    let circuit = constraints::family_circuit(f, vars).expect("a registered circuit");
    let columns = verifier_core::committed_groups(&circuit.artifact)[g];
    let (slices, len) = verifier_core::opening_shape(&circuit.artifact).commitment_shape(columns);
    Commitment(vec![vec![Fp::ZERO; len]; slices])
}

/// A key over the registry's circuits, as the crate's unit tests build one:
/// `JUMP_BRANCH_SLT` at `2^20`, the two RAM window families at `2^16`, and
/// the public pair and advice; its setup commitments of their shape, every
/// lane zero. It loads (`load_verifying_key`), and none of its shards reaches
/// an opening.
fn key() -> VerifyingKey {
    use verifier_core::{identity_digest, Setup, VmConfig};

    let config = VmConfig {
        families: vec![
            (family::JUMP_BRANCH_SLT, 1 << 20),
            (family::INIT_TEARDOWN, 1 << 16),
            (family::ZERO_WINDOWS, 1 << 16),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, 1 << 16),
        ],
        bytecode_size_words: 1 << 20,
    };
    let setup_commitments: Vec<Commitment> = config
        .families
        .iter()
        .map(|(f, h)| zeros(*f, h.trailing_zeros(), 2))
        .collect();
    let circuits: Vec<_> = config
        .families
        .iter()
        .map(|(f, h)| {
            constraints::family_circuit(*f, h.trailing_zeros()).expect("a registered circuit")
        })
        .collect();
    VerifyingKey {
        code_version: family::CODE_VERSION,
        entry_pc: 0x1_0000,
        identity: identity_digest(
            family::CODE_VERSION,
            &config,
            0x1_0000,
            &setup_commitments,
            &circuits,
        ),
        config: config.clone(),
        setup_commitments,
        circuits,
        pcs: Setup::default(),
    }
}

/// A shard proof that is a shell: a digest of zero, its two roots, both 1,
/// and no other output, no GKR pass.
fn shell(family: u32) -> ShardProof {
    ShardProof {
        family,
        shard_index: 0,
        ts_window: [0, 0],
        global_digest: Fp2::ZERO,
        witness_commitment: Commitment(vec![]),
        outputs: vec![Fp2::ONE; 2],
        gkr: GkrProof { layers: vec![] },
    }
}

/// A block of shells under [`key`]'s config whose statement has `input` and
/// `output`: the window-0 shard the window rules require and one shard for
/// each public value family, in one batch, its boundary in range. It decodes,
/// and it verifies at no layer.
fn shell_block(vk: &VerifyingKey, input: Vec<u8>, output: Vec<u8>) -> BlockProof {
    let public = family::PUBLIC_WINDOW_HEIGHT.trailing_zeros();
    let statement = PublicInputs {
        input,
        output,
        exit_status: 0,
        shard_counts: vec![0, 1, 0, 1, 1, 0],
        order: vec![
            family::INIT_TEARDOWN,
            family::PUBLIC_INPUT,
            family::PUBLIC_OUTPUT,
        ],
        windows: vec![],
        boundary: BoundaryFinals {
            reg_ts: [0; 32],
            pc_ts: 0,
            reg_values: [0; 31],
        },
        memory_commitments: vec![
            zeros(family::INIT_TEARDOWN, 16, 0),
            zeros(family::PUBLIC_INPUT, public, 0),
            zeros(family::PUBLIC_OUTPUT, public, 0),
        ],
    };
    BlockProof {
        config: vk.config.clone(),
        statement,
        shards: vec![
            shell(family::INIT_TEARDOWN),
            shell(family::PUBLIC_INPUT),
            shell(family::PUBLIC_OUTPUT),
        ],
        openings: vec![OpeningBatch {
            start: 0,
            end: 3,
            opening: Opening::default(),
        }],
    }
}

/// A synthetic final proof: [`key`], a top node's input at layer 2 admitting
/// its identity, that input's journal listing two claims and no open
/// segment, and a block of shells whose statement is theirs.
struct Synthetic {
    vk: VerifyingKey,
    input: NodeInput,
    journal: NodeJournal,
    claims: Vec<BlockClaim>,
    block: BlockProof,
}

fn synthetic() -> Synthetic {
    let vk = key();
    let input = NodeInput {
        layer: 2,
        admitted: vec![vk.identity],
    };
    let claims: Vec<BlockClaim> = (1..=2)
        .map(|i| BlockClaim {
            identity: identity(10 + i),
            io: identity(20 + i).0,
        })
        .collect();
    let journal = NodeJournal {
        fam: input.fam(),
        layer: 2,
        setup: SetupClaim {
            rho: [Fp2::ZERO; SETUP_VARS],
            s: Fp2::ZERO,
        },
        nblocks: 2,
        nsegs: 0,
        h_start: ZERO_DIGEST,
        h_end: claims_chain(ZERO_DIGEST, &claims).unwrap().end(),
        segs: ZERO_DIGEST,
    };
    let block = shell_block(&vk, input.to_bytes(), journal.to_bytes());
    Synthetic {
        vk,
        input,
        journal,
        claims,
        block,
    }
}

/// **A final proof's files are read before any check, and one missing or
/// cut short is refused by name** (`verifier::proof_archive::read_final`):
/// each of the synthetic final proof's four, removed and then a byte short.
/// A block's archive (`write_proof`'s) is no final proof: it has no
/// `.claims`.
#[test]
fn a_final_proof_with_a_file_missing_or_cut_short_is_refused_by_name() {
    let s = synthetic();
    let dir = scratch("files");
    let admitted = admitted_file(&dir, "own", &[s.vk.identity]);
    let paths = write_final(&dir, "top", &s.vk, &s.block, s.claims.iter().copied())
        .expect("the proof writes");
    assert_eq!(paths, FinalPaths::new(&dir, "top"));
    for (name, path) in [
        ("top.vk", &paths.vk),
        ("top.public", &paths.public),
        ("top.block", &paths.block),
        ("top.claims", &paths.claims),
    ] {
        let bytes = std::fs::read(path).expect("the file");
        std::fs::remove_file(path).expect("the file removed");
        final_form(&admitted, &dir, "top").refused(name);
        std::fs::write(path, &bytes[..bytes.len() - 1]).expect("the file cut short");
        final_form(&admitted, &dir, "top").refused(name);
        std::fs::write(path, &bytes).expect("the file restored");
    }

    write_proof(&dir, "app", &s.vk, &s.block).expect("the block's archive writes");
    final_form(&admitted, &dir, "app").refused("app.claims");
    std::fs::remove_dir_all(&dir).ok();
}

/// **The synthetic final proof is refused at F1, F2 and F3** (`docs/spec/
/// proof.md` §10.4), each with its class and reason: F1 by verifiers
/// admitting another program or two others; F2 by verifiers admitting the
/// key's identity in a list that is not the node's, longer or in another
/// order, and when its statement is not a top node's — an app's, whose input
/// is no `NodeInput`, a journal of another `fam`, a journal of another layer;
/// F3 when the top node did not exit 0, refused at its exit status, when its
/// shells are verified, and when `.public` is not its block's statement.
#[test]
fn a_synthetic_final_proof_is_refused_at_f1_f2_and_f3() {
    let s = synthetic();
    let dir = scratch("synthetic");
    write_final(&dir, "top", &s.vk, &s.block, s.claims.iter().copied()).expect("the proof writes");
    let own = admitted_file(&dir, "own", &[s.vk.identity]);

    for (name, ids) in [
        ("other", vec![identity(1)]),
        ("others", vec![identity(1), identity(2)]),
    ] {
        final_form(&admitted_file(&dir, name, &ids), &dir, "top").refused(F1);
    }
    for (name, ids) in [
        ("longer", vec![s.vk.identity, identity(1)]),
        ("reordered", vec![identity(1), s.vk.identity]),
    ] {
        final_form(&admitted_file(&dir, name, &ids), &dir, "top").refused(F2);
    }
    let other_fam = NodeJournal {
        fam: identity(5).0,
        ..s.journal.clone()
    };
    let other_layer = NodeJournal {
        layer: 3,
        ..s.journal.clone()
    };
    for (stem, input, output, why) in [
        (
            "app",
            Vec::new(),
            s.journal.to_bytes(),
            "statement: truncated",
        ),
        (
            "fam",
            s.input.to_bytes(),
            other_fam.to_bytes(),
            "statement: the journal's fam is not its public input's",
        ),
        (
            "layer",
            s.input.to_bytes(),
            other_layer.to_bytes(),
            "statement: the journal's layer is not its public input's",
        ),
    ] {
        let block = shell_block(&s.vk, input, output);
        write_final(&dir, stem, &s.vk, &block, s.claims.iter().copied()).expect("the proof writes");
        final_form(&own, &dir, stem).refused(why);
    }

    let mut exited = s.block.clone();
    exited.statement.exit_status = 7;
    write_final(&dir, "exited", &s.vk, &exited, s.claims.iter().copied())
        .expect("the proof writes");
    final_form(&own, &dir, "exited").refused("exit status: the guest exited 7");

    let shells = final_form(&own, &dir, "top");
    shells.refused(&format!("{}: ", dir.join("top").display()));
    for f in [F1, F2] {
        assert!(
            !shells.stderr.contains(f),
            "past F1 and F2: {}",
            shells.stderr
        );
    }

    let mut elsewhere = s.block.statement().clone();
    elsewhere.boundary.pc_ts += 4;
    std::fs::write(FinalPaths::new(&dir, "top").public, elsewhere.to_bytes())
        .expect("another statement");
    final_form(&own, &dir, "top").refused("statement: the block's statement is not the one given");
    std::fs::remove_dir_all(&dir).ok();
}

// ---------------------------------------------------------------------------
// A real final proof
// ---------------------------------------------------------------------------

/// `guests/public-io`'s advice, as `crates/recursion/tests/leaf.rs` proves
/// it.
fn public_io_advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// The join's table over the application `pairs` (`docs/spec/recursion.md`
/// §6.4), as `tree::tables` builds it: the batch programs over `N22`'s node
/// statement at its shard count, the closing programs over `pairs`, and a
/// header at every family count a config of `pairs` can have, from the five
/// window families to all of them, and for the node config.
fn join_table_of(pairs: &[(u32, u32)]) -> recursion::Table {
    use recursion::class::Class;
    use recursion::programs::frame::{BASE, NODE};
    let class = Class::N22;
    let node_k = class.shape().expect("N22's node shape").len();
    let nodes = recursion::table::Leaf::new(class, &class.config(), node_k)
        .unwrap_or_else(|e| panic!("the node leaf: {e}"));
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class.config().len()));
    recursion::table::join_table(&nodes, pairs, &configs)
        .unwrap_or_else(|e| panic!("the join's table: {e}"))
}

/// **A final proof is accepted from its files, and refused altered**
/// (`docs/tools.md` §6, `docs/spec/proof.md` §10.4). `guests/public-io`'s
/// block proved at `K = 4`, a leaf of `N22` over each of its batches, and the
/// join of `N22` over them closing the block (`recursion::prove_join`): the
/// top of a tree of one join, its journal the block's claim and no open
/// segment. Written by `write_final` and handed to the CLI with the
/// deployment's list, the leaf's identity then the join's: exit 0, the claim
/// alone on stdout. Then refused, exit 1: F1 and F2 by verifiers admitting
/// another program or a longer list; F3 with a shard of the top block
/// tampered; F6 with claims not the journal's — none, the claim twice, its
/// `io` changed. And the block's own files, as a final proof's four, are no
/// final proof: its key's identity is not admitted (F1), and to a verifier
/// admitting the app, its statement is not a node's (F2).
#[test]
#[ignore = "proves guests/public-io's block, sets up N22's leaf and join, proves a leaf a batch and the join closing them: the dev server, --release --test-threads=1"]
fn a_final_proof_is_accepted_from_its_files_and_refused_altered() {
    use recursion::class::Class;
    use recursion::node::run::{Child, Closing, Item, LeafBatch};
    use recursion::{prove_join, prove_leaf, NodeSetup};
    use verifier_core::ClosingInputs;

    const K: u32 = 4;
    let setup = common::public_io_setup();
    let io = common::public_io_io(&public_io_advice());
    let block = common::streamed_k(&setup, &io, K);
    let vk = &setup.vk;
    let base = block.statement();
    let claim = BlockClaim {
        identity: vk.identity,
        io: transcript::io_digest(&base.input, &base.output),
    };

    // The leaf's class and the join's, set up; the deployment's list.
    let pairs: Vec<(u32, u32)> = vk.config.families.clone();
    let leaf_table = recursion::table::table(
        &recursion::table::Leaf::new(Class::N22, &pairs, K as usize)
            .unwrap_or_else(|e| panic!("the leaf: {e}")),
    )
    .unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    let leaf_node = NodeSetup::new(leaf_table).unwrap_or_else(|e| panic!("N22's leaf: {e}"));
    let join_node =
        NodeSetup::new(join_table_of(&pairs)).unwrap_or_else(|e| panic!("N22's join: {e}"));
    let admitted = [leaf_node.identity(), join_node.identity()];

    // A leaf a batch, then the join over them, closing the block.
    let mut leaves = Vec::new();
    while let Ok(batch) = LeafBatch::of_block(vk, &block, leaves.len(), K) {
        let proof = prove_leaf(
            &leaf_node,
            &admitted,
            &[Item::Batch(batch)],
            common::IN_FLIGHT,
        )
        .unwrap_or_else(|e| panic!("leaf {}: {e}", leaves.len()));
        leaves.push(proof);
    }
    assert!(leaves.len() >= 2, "a block of more than K shards");
    let items: Vec<Item> = leaves
        .iter()
        .map(|p| {
            let public = p.public();
            Item::Child(Child {
                batch: LeafBatch::of_node(leaf_node.vk(), &p.block, 1)
                    .unwrap_or_else(|e| panic!("a leaf's batch: {e}")),
                closing: ClosingInputs::of(public),
                input: NodeInput::from_bytes(&public.input)
                    .unwrap_or_else(|e| panic!("a leaf's input: {e}")),
                journal: p.journal.clone(),
                segments: p.lists.segments.clone(),
            })
        })
        .collect();
    let closings = [Closing {
        vk,
        inputs: ClosingInputs::of(base),
        h_before: ZERO_DIGEST,
    }];
    let input = NodeInput {
        layer: 2,
        admitted: admitted.to_vec(),
    };
    let top = prove_join(&join_node, &input, &items, &closings, common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the join: {e}"));
    assert_eq!(top.journal.nblocks, 1, "the join closed the block");
    assert_eq!(top.journal.nsegs, 0, "no open segment");

    let dir = scratch("final");
    let deployment = admitted_file(&dir, "deployment", &admitted);
    write_final(&dir, "top", join_node.vk(), &top.block, [claim]).expect("the final proof writes");

    let accepted = final_form(&deployment, &dir, "top");
    assert_eq!(accepted.code, 0, "{}", accepted.stderr);
    assert_eq!(accepted.stdout, claim_line(&claim), "the claim alone");
    assert!(
        accepted
            .stderr
            .contains("the final proof verifies: 1 block claim"),
        "{}",
        accepted.stderr
    );

    let other = identity(9);
    final_form(&admitted_file(&dir, "other", &[other]), &dir, "top").refused(F1);
    final_form(
        &admitted_file(&dir, "longer", &[admitted[0], admitted[1], other]),
        &dir,
        "top",
    )
    .refused(F2);

    let mut tampered = top.block.clone();
    let (i, k) = tampered
        .shards
        .iter()
        .enumerate()
        .find_map(|(i, s)| {
            s.gkr
                .layers
                .iter()
                .position(|l| !l.final_evals.is_empty())
                .map(|k| (i, k))
        })
        .expect("a shard with a final evaluation");
    tampered.shards[i].gkr.layers[k].final_evals[0] += Fp2::ONE;
    write_final(&dir, "tampered", join_node.vk(), &tampered, [claim])
        .expect("the tampered proof writes");
    final_form(&deployment, &dir, "tampered")
        .refused(&format!("{}: ", dir.join("tampered").display()));

    let mut changed = claim;
    changed.io[0] += Fp::ONE;
    // Claims not the journal's, which `write_final` refuses to write: the
    // honest files with the claims file written over by hand. None ends the
    // chain elsewhere; a second claim is one past the count.
    for (stem, claims, why) in [
        ("none", vec![], F6_CHAIN),
        ("twice", vec![claim, claim], F6_COUNT),
        ("changed", vec![changed], F6_CHAIN),
    ] {
        let paths =
            write_final(&dir, stem, join_node.vk(), &top.block, [claim]).expect("the proof writes");
        let mut w = Writer::new();
        write_claims(&mut w, &claims);
        std::fs::write(&paths.claims, w.bytes).expect("the claims written over");
        final_form(&deployment, &dir, stem).refused(why);
    }

    write_final(&dir, "base", vk, &block, [claim]).expect("the block's files write");
    final_form(&deployment, &dir, "base").refused(F1);
    final_form(&admitted_file(&dir, "app", &[vk.identity]), &dir, "base")
        .refused("statement: truncated");
    std::fs::remove_dir_all(&dir).ok();
}

// ---------------------------------------------------------------------------
// What no honest node proves: `guests/echo` as a top node
// ---------------------------------------------------------------------------

/// The stand-in's layer.
const LAYER: u32 = 1;

/// The vertex of the cube whose coefficient the true setup claim names.
const VERTEX: usize = 12_345;

/// `guests/echo`, decoded as `tests/final_proof.rs` decodes it: the families
/// a guest of the SDK executes at `2^20`, every other at `2^16`.
fn echo_setup() -> prover::ProverSetup {
    use program::{decode_program, ProgramParams};

    let image = loader::load_elf(&common::fixture("echo")).expect("echo loads");
    let mut heights = [1 << common::WINDOW_VARS; family::COUNT as usize];
    for f in [
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::BITWISE,
        family::MUL_DIV,
        family::MEM_WORD,
        family::MEM_SUBWORD,
        family::ATOMICS,
    ] {
        heights[f as usize] = 1 << common::ADD_VARS;
    }
    let params = ProgramParams {
        heights,
        ..ProgramParams::defaults()
    };
    let (tables, config) = decode_program(&image, &params).expect("echo decodes");
    prover::ProverSetup::new(prover::Program {
        image,
        tables,
        config,
    })
    .expect("echo registers")
}

/// The cube's vertex at index `i`: variable `j` is bit `j` of `i`.
fn vertex(i: usize) -> [Fp2; SETUP_VARS] {
    core::array::from_fn(|j| {
        if (i >> j) & 1 == 1 {
            Fp2::ONE
        } else {
            Fp2::ZERO
        }
    })
}

/// `guests/echo` proved at [`LAYER`] on `input` as a node is, one batch, its
/// advice and so its journal `journal`: a final proof's block in every
/// respect `verify_final` reads.
fn echo_top(setup: &prover::ProverSetup, input: &NodeInput, journal: &NodeJournal) -> BlockProof {
    let io = emulator::GuestIo {
        input: input.to_bytes(),
        advice: journal.to_bytes(),
    };
    let block = common::streamed_k_at(setup, &io, common::WHOLE, LAYER);
    assert_eq!(
        block.statement.output,
        journal.to_bytes(),
        "echo's journal is its advice"
    );
    block
}

/// **An open segment and a false setup claim are refused** (`docs/spec/
/// proof.md` §10.4): `guests/echo` stands in for a top node admitting its own
/// identity, which a verifier's list admits for the purpose, proved over a
/// journal listing an open segment, refused at F4, and over one whose setup
/// claim is false, refused at F5. Each block verifies at its layer, so F1 to
/// F3 pass and the refusal is the journal's.
#[test]
#[ignore = "proves guests/echo twice, its execution families at 2^20"]
fn an_open_segment_and_a_false_setup_claim_are_refused() {
    use verifier_core::{segments_chain, GlobalChallenges, GlobalSponge, Segment};

    let setup = echo_setup();
    let vk = &setup.vk;
    let input = NodeInput {
        layer: LAYER,
        admitted: vec![vk.identity],
    };
    let claims: Vec<BlockClaim> = (1..=2)
        .map(|i| BlockClaim {
            identity: identity(10 + i),
            io: identity(20 + i).0,
        })
        .collect();
    let journal = |claim: SetupClaim, segments: &[Segment]| NodeJournal {
        fam: input.fam(),
        layer: LAYER,
        setup: claim,
        nblocks: 2,
        nsegs: segments.len() as u32,
        h_start: ZERO_DIGEST,
        h_end: claims_chain(ZERO_DIGEST, &claims).unwrap().end(),
        segs: segments_chain(segments),
    };
    let true_claim = SetupClaim {
        rho: vertex(VERTEX),
        s: Fp2::from(vk.pcs.0[VERTEX]),
    };
    let dir = scratch("stand-in");
    let admitted = admitted_file(&dir, "echo", &[vk.identity]);

    let segment = Segment {
        identity: identity(9),
        kt: ZERO_DIGEST,
        glob: GlobalChallenges {
            memory: [Fp2::ONE; 5],
            digest: Fp2::ONE,
        },
        a: 0,
        b: 4,
        g_a: GlobalSponge {
            lanes: [Fp::ZERO; 16],
            at: 0,
        },
        g_b: GlobalSponge {
            lanes: [Fp::ONE; 16],
            at: 8,
        },
        w_a: ZERO_DIGEST,
        w_b: [Fp::ONE; 8],
        read: Fp2::ONE,
        write: Fp2::ONE,
        input: None,
        output: None,
    };
    let open = echo_top(&setup, &input, &journal(true_claim, &[segment]));
    assert!(verifier::verify_block(vk, &open, open.statement(), LAYER).is_ok());
    write_final(&dir, "open", vk, &open, claims.iter().copied()).expect("the proof writes");
    final_form(&admitted, &dir, "open").refused(F4);

    let false_claim = SetupClaim {
        s: true_claim.s + Fp2::ONE,
        ..true_claim
    };
    let falsely = echo_top(&setup, &input, &journal(false_claim, &[]));
    assert!(verifier::verify_block(vk, &falsely, falsely.statement(), LAYER).is_ok());
    write_final(&dir, "false", vk, &falsely, claims.iter().copied()).expect("the proof writes");
    final_form(&admitted, &dir, "false").refused(F5);
    std::fs::remove_dir_all(&dir).ok();
}
