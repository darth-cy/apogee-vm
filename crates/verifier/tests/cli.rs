//! The CLI: the `verifier` binary verifies a proved block from the files
//! `verifier::proof_archive::write_proof` dumps — the key, the statement and
//! the `BlockProof` — given the program's identity from outside, and refuses
//! a bit-flipped copy of any of them: `verify_block` reached from files. A
//! block carries its whole shard set and its opening batches, so no list of
//! shards can be short; there is no form over loose shard proofs, whose
//! claims are opened with their batches' (`docs/spec/proof.md` §5.1), and any
//! other invocation is a usage error.
//!
//! `#[ignore]`d with the rest of the proving suites: it proves the statement
//! first, which peaks at 3.9 GB.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `verifier [verb] <key> <identity> <rest>...`.
fn invoke(verb: &[&str], args: &[&Path], identity: &str) -> (i32, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_verifier"));
    for v in verb {
        command.arg(v);
    }
    command.arg(args[0]).arg(identity);
    for a in &args[1..] {
        command.arg(a);
    }
    let out = command.output().expect("running the verifier");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code().expect("an exit code"), text)
}

/// The `block` verb over a `BlockProof` file, end to end: the add/sub
/// statement verifies, and another identity, another statement, a flipped bit
/// in the block, the statement or the key, and every form but `block` are
/// refused.
#[test]
#[ignore = "2^20 rows: one statement's proof peaks at 3.9 GB"]
fn the_cli_verifies_a_block_file() {
    use verifier_core::BlockProof;

    let setup = common::setup();
    let block = common::streamed(&setup, &common::empty_io());

    let dir =
        PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("s20-cli-{}", std::process::id()));
    // **The four files come from `verifier::proof_archive::write_proof`**, which is
    // the one writer of a proved block's on-disk form. Writing them
    // here with a local closure instead would be a second spelling of the
    // format the CLI reads, free to drift from the one every real proving run
    // uses.
    let paths = verifier::proof_archive::write_proof(&dir, "addsub", &setup.vk, &block)
        .expect("the proof writes");
    let write = |name: &str, bytes: &[u8]| {
        let path = dir.join(name);
        std::fs::write(&path, bytes).unwrap();
        path
    };
    let key = paths.vk.clone();
    let statement = paths.public.clone();
    let file = paths.block.clone();
    let identity = hex(&setup.vk.identity.to_bytes());
    // And the identity file carries the same hex the CLI takes as an argument.
    assert_eq!(
        std::fs::read_to_string(&paths.identity).unwrap().trim(),
        identity
    );
    // The bundle reads back through its own inverse.
    let (vk2, id2, public2, block2) =
        verifier::proof_archive::read_proof(&dir, "addsub").expect("the proof reads back");
    assert_eq!(vk2.to_bytes(), setup.vk.to_bytes());
    assert_eq!(id2, setup.vk.identity.to_bytes());
    assert_eq!(&public2, block.statement());
    assert_eq!(block2.to_bytes(), block.to_bytes());

    let (code, text) = invoke(&["block"], &[&key, &statement, &file], &identity);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "the block verifies: 4 shards in {0} opening batches, {0} setup claims held",
            block.openings().len()
        )),
        "{text}"
    );

    // Another identity, a statement that is not the block's, and a flipped bit
    // anywhere in the block, the statement or the key are each refused.
    let mut other = setup.vk.identity.to_bytes();
    other[0] ^= 1;
    let (code, text) = invoke(&["block"], &[&key, &statement, &file], &hex(&other));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("not the one given"), "{text}");

    let mut elsewhere = block.statement().clone();
    elsewhere.exit_status += 1;
    let other_statement = write("other.public", &elsewhere.to_bytes());
    let (code, text) = invoke(&["block"], &[&key, &other_statement, &file], &identity);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("the block's statement is not the one given"),
        "{text}"
    );

    let bytes = std::fs::read(&file).unwrap();
    for at in [0, 40, bytes.len() / 2, bytes.len() - 1] {
        let mut flipped = bytes.clone();
        flipped[at] ^= 0x10;
        let bad = write(&format!("addsub.block.flipped-{at}"), &flipped);
        let (code, text) = invoke(&["block"], &[&key, &statement, &bad], &identity);
        assert_eq!(code, 1, "the block flipped at {at}: {text}");
    }
    let flip = |path: &Path, at: usize| {
        let mut bytes = std::fs::read(path).unwrap();
        let at = at % bytes.len();
        bytes[at] ^= 0x10;
        let name = path.file_name().unwrap().to_string_lossy();
        write(&format!("{name}.flipped-{at}"), &bytes)
    };
    for at in [0, 11, 100, 3000] {
        let bad = flip(&statement, at);
        let (code, text) = invoke(&["block"], &[&key, &bad, &file], &identity);
        assert_eq!(code, 1, "the statement flipped at {at}: {text}");
    }
    for at in [4, 50, 5000] {
        let bad = flip(&key, at);
        let (code, text) = invoke(&["block"], &[&bad, &statement, &file], &identity);
        assert_eq!(code, 1, "the key flipped at {at}: {text}");
    }

    // A shard file given to the block verb is refused as the wrong encoding
    // rather than accepted.
    let shard = write("shard.proof", &block.shard_proofs()[0].to_bytes());
    let (code, _) = invoke(&["block"], &[&key, &statement, &shard], &identity);
    assert_eq!(code, 1);

    // Every other form is a usage error: no arguments; the loose-shard form,
    // no verb before the key, whether it names the block or its shards; and
    // `block` with the wrong number of arguments.
    let out = Command::new(env!("CARGO_BIN_EXE_verifier"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let (code, text) = invoke(&[], &[&key, &statement, &file], &identity);
    assert_eq!(code, 2, "{text}");
    let (code, text) = invoke(&[], &[&key, &statement, &shard, &shard], &identity);
    assert_eq!(code, 2, "{text}");
    let out = Command::new(env!("CARGO_BIN_EXE_verifier"))
        .arg("block")
        .arg(&key)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));

    assert_eq!(BlockProof::from_bytes(&bytes).unwrap(), block);
    std::fs::remove_dir_all(&dir).ok();
}
