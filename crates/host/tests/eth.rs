//! `host::eth` without proving: the Go prover as a subprocess, here a fake
//! `wrap`, a shell script.

#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use host::eth::{self, Listed, Prover};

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

/// **The Go prover is a subprocess over files that are removed**: a fake
/// `wrap prove` writing its ops, record and data files run together as the
/// proof is answered with them at 256 bytes, refused at 248; one exiting 1
/// is refused with its stderr. Each was given the circuit and the key, and
/// four files in a temporary directory of their own, gone after the call.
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
    // `prove <circuit> <pk> <ops> <data> <record> <proof>`.
    let joins = fake("joins", r#"cat "$4" "$6" "$5" > "$7""#);
    let fails = fake("fails", "echo 'wrap: unsatisfied' >&2; exit 1");
    let listed = |data| Listed {
        ops: b"the list".to_vec(),
        data: (0..data).collect(),
        record: (1..9).collect(),
    };
    let whole = listed(23);
    let proof = [whole.ops.clone(), lanes(&whole.record), lanes(&whole.data)].concat();
    let cases = [
        (&joins, whole, Ok(proof)),
        (&joins, listed(22), Err("proof is 248 bytes, not 256")),
        (&fails, listed(23), Err("exit status: 1: wrap: unsatisfied")),
    ];
    for (prover, listed, want) in cases {
        match (eth::groth16(prover, listed), want) {
            (Ok(got), Ok(want)) => assert_eq!(got[..], want[..]),
            (Err(got), Err(want)) => assert!(got.ends_with(want), "{got}"),
            (got, _) => panic!("{got:?}"),
        }
        let args = fs::read_to_string(dir.join("args")).unwrap();
        let args: Vec<&str> = args.split_whitespace().collect();
        let given = [&prover.circuit, &prover.proving_key].map(|p| p.to_str().unwrap());
        assert_eq!(args[..3], ["prove", given[0], given[1]]);
        let temp = Path::new(args[3]).parent().unwrap();
        let files = ["w.ops", "w.data", "w.record", "w.proof"].map(|f| temp.join(f));
        assert_eq!(args[3..], files.each_ref().map(|f| f.to_str().unwrap()));
        assert!(temp.starts_with(std::env::temp_dir()) && !temp.exists());
    }
}
