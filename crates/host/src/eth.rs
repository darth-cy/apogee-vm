//! The Ethereum proof (`docs/spec/proof.md` §10.5, `docs/tools.md` §11): a
//! batch's final proof wrapped by W at layer 256, W's whole check as one op
//! list over W's record, and the circuit compiled from that list proved by
//! the Go prover, `wrap wait`, run as a subprocess over the batch's data
//! tape and record: [`PROOF_BYTES`], 384, A ‖ B ‖ C ‖ D ‖ PoK in EIP-197's
//! order, Groth16's three points, then D, the circuit's one commitment, to
//! the values its lookups check, and PoK, D's proof of knowledge. It is the
//! proof an app's verifier takes, `IApogeeVerifier.verify(identity, input,
//! journal, proof)`. `cargo build` stays pure Rust: the Go module, `wrap/`,
//! is built apart.
//!
//! Beside it, the two files a core release carries in `wrap/`, which
//! `host`'s binary writes: `verifier.json`, the release's key, its `vk`
//! [`VK_WORDS`] words, and `vector.json`, a statement that key accepts.

use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use recursion::ops::{self, Ops};
use recursion::{NodeSetup, ProveError};
use verifier_core::wrap::{Record, IN_LANES, OUT_LANES};

pub use recursion::{prove_final, FinalProof};

/// The Ethereum proof's length: A, B and C, then D, the commitment to the
/// values the circuit's lookups check, from which their challenge is drawn,
/// and PoK, D's proof of knowledge; each point in EIP-197's 32-byte words
/// (`docs/spec/proof.md` §10.5). The first 256 bytes are A ‖ B ‖ C, the
/// whole proof before the lookups.
pub const PROOF_BYTES: usize = 384;

/// The words of a release's key, `ApogeeVerifier.Key.vk`, as `wrap export`
/// writes them: α, β, γ, δ, IC0, IC1 and IC2, then the commitment's key, G
/// and GσNeg (`docs/spec/proof.md` §10.5).
pub const VK_WORDS: usize = 28;

/// The Go prover's binary, built from a release's `wrap/`, and the two files
/// it proves with: the compiled circuit and the proving key. A binary built
/// from another release's `wrap/` may write a proof of another length, which
/// [`groth16`] refuses.
#[derive(Clone, Debug)]
pub struct Prover {
    pub binary: PathBuf,
    pub circuit: PathBuf,
    pub proving_key: PathBuf,
}

/// What the Go prover reads beside the circuit and the key: the batch's
/// data tape and the wrap step's record, as lanes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lanes {
    pub data: Vec<u64>,
    pub record: Vec<u64>,
}

impl Lanes {
    /// Its files in `dir`, `w.data` and `w.record`, each lane a `u64`,
    /// little-endian.
    pub fn write(&self, dir: &Path) -> io::Result<()> {
        let bytes = |xs: &[u64]| -> Vec<u8> { xs.iter().flat_map(|x| x.to_le_bytes()).collect() };
        fs::write(dir.join("w.data"), bytes(&self.data))?;
        fs::write(dir.join("w.record"), bytes(&self.record))
    }
}

/// A release's files of one batch (`host list`, `docs/tools.md` §11): the
/// wrap step's op list as `recursion::ops::encode` writes it, the same for
/// every batch, which `wrap compile` compiles; and the batch's lanes, which
/// `wrap prove` proves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listed {
    pub ops: Vec<u8>,
    pub lanes: Lanes,
}

impl Listed {
    /// Its files in `dir`: `w.ops`, then the lanes' ([`Lanes::write`]).
    pub fn write(&self, dir: &Path) -> io::Result<()> {
        fs::write(dir.join("w.ops"), &self.ops)?;
        self.lanes.write(dir)
    }
}

/// W's setup (`recursion::wrap_setup`), made at its first use and kept for
/// the process, as the shared Akita setup is. Heavy: it commits W's image's
/// setup columns and its prefix group.
pub fn setup() -> Result<&'static NodeSetup, String> {
    static W: OnceLock<Result<NodeSetup, ProveError>> = OnceLock::new();
    let w = W.get_or_init(recursion::wrap_setup);
    w.as_ref().map_err(|e| format!("W's setup: {e}"))
}

/// **The Ethereum proof** of `top`, a batch's final proof ([`prove_final`]),
/// whose claim's strings are `input`, the vault's 308 bytes, the one length
/// the circuit takes, and `journal`. Exactly [`PROOF_BYTES`] bytes, or why
/// not.
///
/// The Go prover starts first, in `wrap wait`, and loads the circuit and
/// the proving key while the wrap step is proved and its list built
/// ([`lanes`]); the batch's lanes are then handed over to it, and its proof
/// awaited as [`groth16`] awaits it. On every path out before its proof, an
/// error's or a panic's, it is killed and reaped. Its files and the lanes',
/// about 9 MB, are in a directory of their own under
/// `std::env::temp_dir()`, removed on every path out. While the wrap step
/// is proved the Go prover holds the circuit and the key in memory beside
/// it.
///
/// **The caller vouches for `prover`'s files**: the binary is built from
/// the release's `wrap/`, and the circuit's and the proving key's SHA-256
/// were checked against the release's `wrap/verifier.json`, its `circuit`
/// and `proving_key`, before the call. That check is the Prover Host's;
/// nothing here hashes a file. Nor is the proof checked here: the caller
/// checks it by its verifier, on chain.
pub fn prove(
    top: &FinalProof,
    input: &[u8],
    journal: &[u8],
    prover: &Prover,
    max_in_flight: usize,
) -> Result<[u8; PROOF_BYTES], String> {
    let go = Go::start(prover)?;
    go.prove(lanes(top, input, journal, max_in_flight)?)
}

/// W's proof of `top` for `input` and `journal` (`recursion::prove_wrap`),
/// under [`setup`]'s W and held to `verifier::verify_wrap`; then W's whole
/// check as one op list over its record (`recursion::ops::akita::wrap`),
/// built: the builder, its data tape on it, and the record's lanes.
fn built(
    top: &FinalProof,
    input: &[u8],
    journal: &[u8],
    max_in_flight: usize,
) -> Result<(Ops, Vec<u64>), String> {
    let w = setup()?;
    let (block, record) = recursion::prove_wrap(w, top, input, journal, max_in_flight)
        .map_err(|e| format!("W's proof: {e}"))?;
    let record = record.lanes().ok_or("W's record has no lanes")?;
    let mut o = Ops::new();
    ops::akita::wrap(&mut o, w.vk(), &block, record.clone())
        .map_err(|e| format!("W's op list: {e}"))?;
    Ok((o, record))
}

/// A release's files of `top` (`host list`): the wrap step's proof and its
/// whole list (`built`), the list as `recursion::ops::akita::wrap` leaves
/// it once it keeps what its checks need (`Ops::finish`), encoded; and the
/// lanes.
pub fn list(
    top: &FinalProof,
    input: &[u8],
    journal: &[u8],
    max_in_flight: usize,
) -> Result<Listed, String> {
    let (o, record) = built(top, input, journal, max_in_flight)?;
    let data = o.data().to_vec();
    Ok(Listed {
        ops: ops::encode(&o.finish()),
        lanes: Lanes { data, record },
    })
}

/// A batch's lanes, what its Ethereum proof reads: [`list`]'s, the list
/// built for its data tape but neither pruned nor encoded, which no batch's
/// proof reads, its circuit being compiled already from the release's.
pub fn lanes(
    top: &FinalProof,
    input: &[u8],
    journal: &[u8],
    max_in_flight: usize,
) -> Result<Lanes, String> {
    let (o, record) = built(top, input, journal, max_in_flight)?;
    let data = o.data().to_vec();
    Ok(Lanes { data, record })
}

/// The Go prover over `lanes`: [`prove`]'s, started with its lanes in hand.
/// The proof it writes, exactly [`PROOF_BYTES`] bytes. Refused: a binary
/// that does not run, an exit other than 0, its stderr quoted, or a proof of
/// another length, such as the 256 bytes of a binary built from a release
/// before the lookups.
pub fn groth16(prover: &Prover, lanes: Lanes) -> Result<[u8; PROOF_BYTES], String> {
    Go::start(prover)?.prove(lanes)
}

/// The Go prover started, `wrap wait <circuit> <proving key> <data>
/// <record> <proof>` (`docs/tools.md` §11), the last three files in a
/// directory of its own: it loads the circuit and the key, then waits for
/// its line on stdin, which [`Go::prove`] writes once the lanes are written.
/// Its stdout is dropped and its stderr kept to quote. Dropped before its
/// proof, it is killed and reaped, then its directory removed.
struct Go {
    /// First, so dropped first: the process is gone before its files.
    child: Reaped,
    dir: Scratch,
    binary: PathBuf,
}

impl Go {
    fn start(prover: &Prover) -> Result<Go, String> {
        let dir = Scratch::new().map_err(|e| format!("a temporary directory: {e}"))?;
        let stderr = File::create(dir.0.join("w.stderr"))
            .map_err(|e| format!("the Go prover's files: {e}"))?;
        let file = |name| dir.0.join(name);
        let child = Command::new(&prover.binary)
            .arg("wait")
            .args([&prover.circuit, &prover.proving_key])
            .args(["w.data", "w.record", "w.proof"].map(file))
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(stderr)
            .spawn()
            .map_err(|e| format!("{}: {e}", prover.binary.display()))?;
        Ok(Go {
            child: Reaped(child),
            dir,
            binary: prover.binary.clone(),
        })
    }

    /// `lanes`' files written, then the line that hands them over, a
    /// newline alone, and stdin closed; the proof awaited. `lanes` is
    /// dropped before the proof is.
    fn prove(mut self, lanes: Lanes) -> Result<[u8; PROOF_BYTES], String> {
        lanes
            .write(&self.dir.0)
            .map_err(|e| format!("the Go prover's files: {e}"))?;
        drop(lanes);
        // A prover that has exited already, its circuit or key refused, has
        // closed its end: its exit status and stderr below say why.
        if let Some(mut stdin) = self.child.0.stdin.take() {
            let _ = stdin.write_all(b"\n");
        }
        let binary = self.binary.display();
        let status = self.child.0.wait().map_err(|e| format!("{binary}: {e}"))?;
        let file = |name| self.dir.0.join(name);
        if !status.success() {
            let why = fs::read(file("w.stderr")).unwrap_or_default();
            let why = String::from_utf8_lossy(&why);
            return Err(format!("the Go prover, {status}: {}", why.trim()));
        }
        let proof = fs::read(file("w.proof")).map_err(|e| format!("the Go prover's proof: {e}"))?;
        proof.try_into().map_err(|p: Vec<u8>| {
            let n = p.len();
            format!("the Go prover's proof is {n} bytes, not {PROOF_BYTES}")
        })
    }
}

/// A child process killed and reaped when dropped, so that no path out
/// leaves it running or a zombie. Once it has been waited for, the drop
/// sends nothing: `Child::kill` signals no process already reaped, whose id
/// may be another's by then.
struct Reaped(Child);

impl Drop for Reaped {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// A directory of its own under `std::env::temp_dir()`, removed with what
/// it holds when dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> io::Result<Scratch> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("apogee-wrap-{}-{n}", std::process::id()));
        // A dead process's, whose id this one took.
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir(&dir)?;
        Ok(Scratch(dir))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// W's record from `w.record`'s bytes, its lanes `u64` little-endian:
/// `Record::read` over the two windows they fill, each a zero word and then
/// its lanes; `None` for bytes of no record.
pub fn record(bytes: &[u8]) -> Option<Record> {
    let window = |lanes: &[u8]| [&[0; 4][..], lanes].concat();
    let whole = bytes.len() == 8 * (IN_LANES + OUT_LANES);
    let (a, b) = whole.then(|| bytes.split_at(8 * IN_LANES))?;
    Record::read(&window(a), &window(b))
}

/// `wrap/verifier.json`, a core release's key: `{"vk", "fam", "circuit",
/// "proving_key"}`. `vk` is `wrap export`'s [`VK_WORDS`] words, in the
/// order it writes them, EIP-197's: α, β, γ, δ, IC0, IC1 and IC2, then the
/// commitment's key, G and GσNeg, each G2 coordinate's imaginary part first
/// (`docs/spec/proof.md` §10.5); `fam` is the record's, the 64 bytes
/// `ProgramIdentity(fam).to_bytes()` gives; `circuit` and `proving_key` are
/// the export's SHA-256 of the compiled circuit and of the proving key.
/// Refused: an `export` not of that command's form, its [`VK_WORDS`] words
/// and two hashes each 32 bytes as `0x` and 64 lowercase hex digits; so a
/// key of the 18 words before the lookups is refused too.
pub fn verifier_json(export: &str, fam: &[u8; 64]) -> Result<String, String> {
    let parts = export.split('"');
    let outside = (parts.clone().step_by(2)).all(|p| p.chars().all(|c| "{}[]:, \n".contains(c)));
    let s: Vec<&str> = parts.skip(1).step_by(2).collect();
    let word = |w: &&str| {
        let digits = |d: &str| d.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        w.len() == 66 && w.strip_prefix("0x").is_some_and(digits)
    };
    // "vk", its words, then "circuit" and "proving_key", each with its hash.
    let n = VK_WORDS;
    let form = outside
        && s.len() == n + 5
        && [s[0], s[n + 1], s[n + 3]] == ["vk", "circuit", "proving_key"]
        && s[1..=n].iter().chain([&s[n + 2], &s[n + 4]]).all(word);
    if !form {
        return Err("not `wrap export`'s output".into());
    }
    let words: Vec<String> = s[1..=n].iter().map(|w| format!("\n    \"{w}\"")).collect();
    Ok(object(&[
        ("vk", format!("[{}\n  ]", words.join(","))),
        ("fam", format!("\"0x{}\"", hex(fam))),
        ("circuit", format!("\"{}\"", s[n + 2])),
        ("proving_key", format!("\"{}\"", s[n + 4])),
    ]))
}

/// `wrap/vector.json`, a statement the release's key accepts: `{"identity",
/// "input", "journal", "proof"}`, `record`'s identity, its 64 bytes, its
/// input and its journal, and the proof's [`PROOF_BYTES`] bytes, each as
/// `0x` and lowercase hex.
pub fn vector_json(record: &Record, proof: &[u8; PROOF_BYTES]) -> String {
    let bytes = |b: &[u8]| format!("\"0x{}\"", hex(b));
    object(&[
        ("identity", bytes(&record.identity.to_bytes())),
        ("input", bytes(&record.input)),
        ("journal", bytes(&record.journal)),
        ("proof", bytes(proof)),
    ])
}

/// A JSON object of `fields`, each value JSON already, a key a line two
/// spaces in, as `wrap export` writes one.
fn object(fields: &[(&str, String)]) -> String {
    let lines: Vec<String> = (fields.iter())
        .map(|(name, value)| format!("  \"{name}\": {value}"))
        .collect();
    format!("{{\n{}\n}}\n", lines.join(",\n"))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::fs::PermissionsExt;
    use std::sync::Mutex;
    use std::thread;
    use std::time::{Duration, Instant};

    use super::*;

    /// Held while a test writes or runs a program: Linux refuses to run a
    /// script another thread's fork still holds open for writing.
    static SPAWNS: Mutex<()> = Mutex::new(());

    /// A fake `wrap`, the shell script `body`, in a directory of its own.
    fn fake(name: &str, body: &str) -> Prover {
        let dir = std::env::temp_dir().join(format!("apogee-eth-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let binary = dir.join("wrap");
        fs::write(&binary, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
        let (circuit, proving_key) = (dir.join("w.circuit"), dir.join("w.pk"));
        Prover {
            binary,
            circuit,
            proving_key,
        }
    }

    /// `ps`'s state of process `pid`, `Z…` a zombie's, one exited and not
    /// yet reaped; `None` once no process has the id.
    fn state(pid: u32) -> Option<String> {
        let ps = Command::new("ps")
            .args(["-o", "stat=", "-p", &pid.to_string()])
            .output()
            .unwrap();
        let state = String::from_utf8_lossy(&ps.stdout).trim().to_string();
        (ps.status.success() && !state.is_empty()).then_some(state)
    }

    /// Until `done`, or a panic after a minute.
    fn until(what: &str, mut done: impl FnMut() -> bool) {
        let start = Instant::now();
        while !done() {
            assert!(start.elapsed() < Duration::from_secs(60), "{what}");
            thread::sleep(Duration::from_millis(10));
        }
    }

    /// **A Go prover dropped before its proof is killed and reaped**, as on
    /// any path out of [`prove`] before the lanes are handed over: the
    /// process gone, no zombie left, and its directory removed. A process
    /// killed and not waited for stays a zombie, `ps` shows: the drop's wait
    /// is what removes it.
    #[test]
    fn a_go_prover_dropped_before_its_proof_is_killed_and_reaped() {
        let _one = SPAWNS.lock().unwrap();
        let prover = fake("sleeps", "exec sleep 600");
        let go = Go::start(&prover).unwrap();
        let (pid, dir) = (go.child.0.id(), go.dir.0.clone());
        assert!(state(pid).is_some() && dir.exists());
        drop(go);
        assert_eq!(state(pid), None);
        assert!(!dir.exists());

        let mut go = Go::start(&prover).unwrap();
        let pid = go.child.0.id();
        go.child.0.kill().unwrap();
        until("a zombie", || {
            state(pid).is_some_and(|s| s.starts_with('Z'))
        });
        drop(go);
        assert_eq!(state(pid), None);
        let _ = fs::remove_dir_all(prover.binary.parent().unwrap());
    }

    /// **The lanes are handed over by the line alone**: a fake `wrap wait`
    /// started finds no lanes' files, and once its line comes, a newline
    /// alone, finds both, and its proof, the record's lanes and then the
    /// data's, is answered; the process reaped once it has.
    #[test]
    fn the_lanes_are_handed_over_by_the_line() {
        let _one = SPAWNS.lock().unwrap();
        // `wait <circuit> <pk> <data> <record> <proof>`.
        let prover = fake(
            "waits",
            r#"if [ -e "$4" ] || [ -e "$5" ]; then exit 3; fi
touch "$6.started"
read line || exit 4
[ -z "$line" ] || exit 5
[ -e "$4" ] && [ -e "$5" ] || exit 6
cat "$5" "$4" > "$6""#,
        );
        let go = Go::start(&prover).unwrap();
        let pid = go.child.0.id();
        let started = go.dir.0.join("w.proof.started");
        until("the fake's start", || started.exists());
        let lanes = Lanes {
            data: (0..40).collect(),
            record: (1..9).collect(),
        };
        let le = |xs: &[u64]| -> Vec<u8> { xs.iter().flat_map(|x| x.to_le_bytes()).collect() };
        let want = [le(&lanes.record), le(&lanes.data)].concat();
        assert_eq!(go.prove(lanes).unwrap()[..], want[..]);
        assert_eq!(state(pid), None);
        let _ = fs::remove_dir_all(prover.binary.parent().unwrap());
    }
}
