//! `host::eth` without proving: the Go prover as a subprocess, here a fake
//! `wrap`, a shell script; the release files `host json` writes, read as
//! the Suite reads them (`server/cores.js`'s `key`, `scripts/l1.mjs`'s `KEY`,
//! the forge tests' `verifierVector`: `vk` as `bytes32` words); and
//! `wrap/verifier.json`'s `fam`, held to the code's.

#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use field::{Fp, Fp2};
use host::eth::{self, Lanes, Prover};
use serde_json::{json, Value};
use verifier_core::wrap::Record;
use verifier_core::{ProgramIdentity, SetupClaim};

/// Held while a test writes or runs a program: Linux refuses to run a script
/// another thread's fork still holds open for writing.
static SPAWNS: Mutex<()> = Mutex::new(());

fn fresh(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn lanes(xs: &[u64]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn hex(bytes: &[u8]) -> String {
    let digits: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("0x{digits}")
}

/// **The Go prover is a subprocess over files that are removed**: a fake
/// `wrap wait` that reads its line on stdin, then writes its record and data
/// files run together as the proof, is answered with them at 384 bytes,
/// A ‖ B ‖ C ‖ D ‖ PoK's length; refused at 376, and at 256, a proof without
/// the lookups' commitment; one exiting 1 before its line is refused with
/// its stderr, and one killed by a signal a second after it starts, with the
/// signal and its stderr. Each was given the circuit and the key, and three
/// files in a temporary directory of their own, gone after the call.
#[test]
fn the_go_prover_is_a_subprocess_over_files_it_removes() {
    let _one = SPAWNS.lock().unwrap();
    let dir = fresh("eth-prover");
    let fake = |name: &str, body: &str| {
        let binary = dir.join(name);
        let log = dir.join("args");
        let script = format!("#!/bin/sh\necho \"$@\" > '{}'\n{body}\n", log.display());
        fs::write(&binary, script).unwrap();
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
        let (circuit, proving_key) = (dir.join("w.circuit"), dir.join("w.pk"));
        Prover {
            binary,
            circuit,
            proving_key,
        }
    };
    // `wait <circuit> <pk> <data> <record> <proof>`, its line a newline alone.
    let joins = fake(
        "joins",
        r#"read line && [ -z "$line" ] && cat "$5" "$4" > "$6""#,
    );
    let fails = fake("fails", "echo 'wrap: unsatisfied' >&2; exit 1");
    let dies = fake("dies", "echo 'wrap: loading' >&2; sleep 1; kill -9 $$");
    let batch = |data| Lanes {
        data: (0..data).collect(),
        record: (1..9).collect(),
    };
    // The record's 8 lanes, then 40 data lanes: 384.
    let whole = batch(40);
    let proof = [lanes(&whole.record), lanes(&whole.data)].concat();
    let cases = [
        (&joins, whole, Ok(proof)),
        (&joins, batch(39), Err("proof is 376 bytes, not 384")),
        (&joins, batch(24), Err("proof is 256 bytes, not 384")),
        (&fails, batch(40), Err("exit status: 1: wrap: unsatisfied")),
        (&dies, batch(40), Err("signal: 9 (SIGKILL): wrap: loading")),
    ];
    for (prover, batch, want) in cases {
        match (eth::groth16(prover, batch), want) {
            (Ok(got), Ok(want)) => assert_eq!(got[..], want[..]),
            (Err(got), Err(want)) => assert!(got.ends_with(want), "{got}"),
            (got, _) => panic!("{got:?}"),
        }
        let args = fs::read_to_string(dir.join("args")).unwrap();
        let args: Vec<&str> = args.split_whitespace().collect();
        let given = [&prover.circuit, &prover.proving_key].map(|p| p.to_str().unwrap());
        assert_eq!(args[..3], ["wait", given[0], given[1]]);
        let temp = Path::new(args[3]).parent().unwrap();
        let files = ["w.data", "w.record", "w.proof"].map(|f| temp.join(f));
        assert_eq!(args[3..], files.each_ref().map(|f| f.to_str().unwrap()));
        assert!(temp.starts_with(std::env::temp_dir()) && !temp.exists());
    }
}

/// `wrap export`'s output as the Go CLI prints it, `json.MarshalIndent`'s
/// form: `words` words, `0x…01` on, and the two hashes.
fn export(words: usize) -> String {
    let vk: Vec<String> = (1..=words).map(|i| format!("    \"0x{i:064x}\"")).collect();
    let (c, k) = ("c1".repeat(32), "e5".repeat(32));
    format!(
        "{{\n  \"vk\": [\n{}\n  ],\n  \"circuit\": \"0x{c}\",\n  \"proving_key\": \"0x{k}\"\n}}\n",
        vk.join(",\n")
    )
}

/// The JSON object `dir/name`, its keys exactly `keys`, in that order.
fn object(dir: &Path, name: &str, keys: &str) -> Value {
    let text = fs::read_to_string(dir.join(name)).unwrap();
    let top = text
        .lines()
        .filter_map(|l| l.strip_prefix("  \"")?.split('"').next());
    assert!(top.eq(keys.split(' ')), "{text}");
    let v: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(v.as_object().unwrap().len(), keys.split(' ').count());
    v
}

/// The code's `fam`, `recursion::prove::fam`, built once for the file's
/// tests: the leaf's and the join's setups.
fn fam() -> transcript::Digest {
    static FAM: std::sync::OnceLock<transcript::Digest> = std::sync::OnceLock::new();
    *FAM.get_or_init(|| recursion::prove::fam().expect("the leaf's and the join's setups"))
}

/// **The release's `fam` is the code's**: `wrap/verifier.json`'s `fam` is
/// the digest of the identities `prove_final` admits, built from the code
/// (`docs/tools.md` §11), so a change to the leaf's or the join's identity
/// fails here until the release's files are made anew.
#[test]
fn the_release_fam_is_the_codes() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../wrap/verifier.json");
    let key: Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    assert_eq!(key["fam"], hex(&ProgramIdentity(fam()).to_bytes()));
}

/// **The release files are the plan's, as the Suite reads them**: `host
/// json` writes `verifier.json`, the export's 28 words in its order
/// (EIP-197's, the Go export's: α to IC2, then G and GσNeg), the record's
/// `fam`, the two hashes; and `vector.json`, the record's identity, input
/// and journal and the proof's 384 bytes: `0x` and lowercase hex, 64 digits
/// a word or hash. Refused: an export of 27 or 29 words, or of 18, a key
/// without the lookups' commitment; an uppercase or long word, a renamed
/// field, a string past it; a record cut or a lane past `2^56`, or of a
/// `fam` other than the code's; a proof cut, or of 256 bytes, A ‖ B ‖ C
/// alone.
#[test]
fn the_release_files_are_the_suites() {
    let _one = SPAWNS.lock().unwrap();
    let dir = fresh("eth-json");
    let x = |v: u64| Fp2::from(Fp::from_u64(v));
    let record = Record {
        fam: fam(),
        identity: ProgramIdentity(std::array::from_fn(|i| -Fp::from_u64(i as u64 + 1))),
        claim: SetupClaim {
            rho: std::array::from_fn(|j| x(j as u64)),
            s: x(9),
        },
        input: (0..308).map(|i| i as u8).collect(),
        journal: b"a journal of the vault's".to_vec(),
    };
    // Of period 251, so no two of the proof's five points have equal bytes.
    let proof: [u8; 384] = std::array::from_fn(|i| (i % 251) as u8);
    let bytes = lanes(&record.lanes().unwrap());
    fs::write(dir.join("w.record"), &bytes).unwrap();
    fs::write(dir.join("w.proof"), proof).unwrap();
    fs::write(dir.join("w.export"), export(28)).unwrap();
    let host = || Command::new(env!("CARGO_BIN_EXE_host"));
    let json_ok = || host().arg("json").args([&dir, &dir]).status().unwrap();
    assert!(json_ok().success());

    let key = object(&dir, "verifier.json", "vk fam circuit proving_key");
    let words: Vec<String> = (1..=28).map(|i| format!("0x{i:064x}")).collect();
    assert_eq!(key["vk"], json!(words));
    assert_eq!(key["fam"], hex(&ProgramIdentity(record.fam).to_bytes()));
    assert_eq!(key["circuit"], format!("0x{}", "c1".repeat(32)));
    assert_eq!(key["proving_key"], format!("0x{}", "e5".repeat(32)));
    let vector = object(&dir, "vector.json", "identity input journal proof");
    assert_eq!(vector["identity"], hex(&record.identity.to_bytes()));
    assert_eq!(vector["input"], hex(&record.input));
    assert_eq!(vector["journal"], hex(&record.journal));
    assert_eq!(vector["proof"], hex(&proof));
    let mut other = record.clone();
    other.fam[0] += Fp::ONE;
    fs::write(dir.join("w.record"), lanes(&other.lanes().unwrap())).unwrap();
    let refused = host().arg("json").args([&dir, &dir]).output().unwrap();
    let why = String::from_utf8_lossy(&refused.stderr);
    assert_eq!(refused.status.code(), Some(1), "a record of another fam");
    assert!(why.contains("not the code's"), "{why}");
    fs::write(dir.join("w.record"), &bytes).unwrap();

    let bad = [
        export(27),
        export(29),
        export(18),
        export(28).replace("0x00", "0X00"),
        export(28).replace("\"0x", "\"0x0"),
        export(28).replace("proving_key", "key"),
        export(28) + "\"0x\"",
    ];
    assert!(bad.iter().all(|e| eth::verifier_json(e, &[0; 64]).is_err()));
    let mut high = bytes.clone();
    high[7] = 1;
    for record in [&bytes[8..], &high] {
        assert_eq!(eth::record(record), None);
    }
    for (cut, why) in [
        (&proof[1..], "383 bytes"),
        (&proof[..256], "A ‖ B ‖ C alone"),
    ] {
        fs::write(dir.join("w.proof"), cut).unwrap();
        assert_eq!(json_ok().code(), Some(1), "a proof of {why}");
    }
}
