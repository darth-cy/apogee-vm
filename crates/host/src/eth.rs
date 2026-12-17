//! The Ethereum proof (`docs/spec/proof.md` §10.5, `docs/tools.md` §11): a
//! batch's final proof wrapped by W at layer 256, W's whole check as one op
//! list over W's record, and the list proved by the Go prover, `wrap
//! prove`, run as a subprocess: 256 bytes, A ‖ B ‖ C in EIP-197's order, the
//! proof an app's verifier takes, `IApogeeVerifier.verify(identity, input,
//! journal, proof)`. `cargo build` stays pure Rust: the Go module, `wrap/`,
//! is built apart.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use recursion::ops::{self, Ops};
use recursion::{NodeSetup, ProveError};

pub use recursion::{prove_final, FinalProof};

/// The Go prover's binary, built from a release's `wrap/`, and the two files
/// it proves with: the compiled circuit and the proving key.
#[derive(Clone, Debug)]
pub struct Prover {
    pub binary: PathBuf,
    pub circuit: PathBuf,
    pub proving_key: PathBuf,
}

/// What `wrap prove` reads beside the circuit and the key: W's op list as
/// `recursion::ops::encode` writes it, the same for every batch; and the
/// batch's data tape and W's record, as lanes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listed {
    pub ops: Vec<u8>,
    pub data: Vec<u64>,
    pub record: Vec<u64>,
}

impl Listed {
    /// Its files in `dir`, `w.ops`, `w.data` and `w.record`, each lane a
    /// `u64`, little-endian.
    pub fn write(&self, dir: &Path) -> io::Result<()> {
        let lanes = |xs: &[u64]| -> Vec<u8> { xs.iter().flat_map(|x| x.to_le_bytes()).collect() };
        fs::write(dir.join("w.ops"), &self.ops)?;
        fs::write(dir.join("w.data"), lanes(&self.data))?;
        fs::write(dir.join("w.record"), lanes(&self.record))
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
/// the circuit takes, and `journal`: [`list`], then [`groth16`]. Exactly 256
/// bytes, or why not.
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
) -> Result<[u8; 256], String> {
    groth16(prover, list(top, input, journal, max_in_flight)?)
}

/// W's proof of `top` for `input` and `journal` (`recursion::prove_wrap`),
/// under [`setup`]'s W and held to `verifier::verify_wrap`; then W's whole
/// check as one op list over its record (`recursion::ops::akita::wrap`):
/// the list, its data tape and the record's lanes.
pub fn list(
    top: &FinalProof,
    input: &[u8],
    journal: &[u8],
    max_in_flight: usize,
) -> Result<Listed, String> {
    let w = setup()?;
    let (block, record) = recursion::prove_wrap(w, top, input, journal, max_in_flight)
        .map_err(|e| format!("W's proof: {e}"))?;
    let record = record.lanes().ok_or("W's record has no lanes")?;
    let mut o = Ops::new();
    ops::akita::wrap(&mut o, w.vk(), &block, record.clone())
        .map_err(|e| format!("W's op list: {e}"))?;
    let data = o.data().to_vec();
    Ok(Listed {
        ops: ops::encode(&o.finish()),
        data,
        record,
    })
}

/// The Go prover, `wrap prove <circuit> <proving key> <ops> <data> <record>
/// <proof>`, over `listed`'s files: the proof it writes, exactly 256 bytes.
/// Refused: a binary that does not run, an exit other than 0, its stderr
/// quoted, or a proof of another length.
///
/// The files are written to a directory of their own under
/// `std::env::temp_dir()`, removed on every path out, a panic's included.
/// They are large at W's size, its list alone hundreds of megabytes, so
/// `TMPDIR` should name a disk, not memory. `listed` is dropped before the
/// Go prover starts.
pub fn groth16(prover: &Prover, listed: Listed) -> Result<[u8; 256], String> {
    let dir = Scratch::new().map_err(|e| format!("a temporary directory: {e}"))?;
    listed
        .write(&dir.0)
        .map_err(|e| format!("W's files: {e}"))?;
    drop(listed);
    let file = |name| dir.0.join(name);
    let out = Command::new(&prover.binary)
        .arg("prove")
        .args([&prover.circuit, &prover.proving_key])
        .args(["w.ops", "w.data", "w.record", "w.proof"].map(file))
        .output()
        .map_err(|e| format!("{}: {e}", prover.binary.display()))?;
    if !out.status.success() {
        let why = String::from_utf8_lossy(&out.stderr);
        return Err(format!("the Go prover, {}: {}", out.status, why.trim()));
    }
    let proof = fs::read(file("w.proof")).map_err(|e| format!("the Go prover's proof: {e}"))?;
    proof
        .try_into()
        .map_err(|p: Vec<u8>| format!("the Go prover's proof is {} bytes, not 256", p.len()))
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
