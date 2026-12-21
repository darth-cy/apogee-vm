//! The Ethereum proof (`docs/spec/proof.md` §10.5, `docs/tools.md` §11): a
//! batch's final proof wrapped by W at layer 256, W's whole check as one op
//! list over W's record, and the list proved by the Go prover, `wrap
//! prove`, run as a subprocess: [`PROOF_BYTES`], 384, A ‖ B ‖ C ‖ D ‖ PoK in
//! EIP-197's order, Groth16's three points, then D, the circuit's one
//! commitment, to the values its lookups check, and PoK, D's proof of
//! knowledge. It is the proof an app's verifier takes,
//! `IApogeeVerifier.verify(identity, input, journal, proof)`. `cargo build`
//! stays pure Rust: the Go module, `wrap/`, is built apart.
//!
//! Beside it, the two files a core release carries in `wrap/`, which
//! `host`'s binary writes: `verifier.json`, the release's key, its `vk`
//! [`VK_WORDS`] words, and `vector.json`, a statement that key accepts.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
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
/// the circuit takes, and `journal`: [`list`], then [`groth16`]. Exactly
/// [`PROOF_BYTES`] bytes, or why not.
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
/// <proof>`, over `listed`'s files: the proof it writes, exactly
/// [`PROOF_BYTES`] bytes. Refused: a binary that does not run, an exit
/// other than 0, its stderr quoted, or a proof of another length, such as
/// the 256 bytes of a binary built from a release before the lookups.
///
/// The files are written to a directory of their own under
/// `std::env::temp_dir()`, removed on every path out, a panic's included.
/// They are large at W's size, its list alone hundreds of megabytes, so
/// `TMPDIR` should name a disk, not memory. `listed` is dropped before the
/// Go prover starts.
pub fn groth16(prover: &Prover, listed: Listed) -> Result<[u8; PROOF_BYTES], String> {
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
    proof.try_into().map_err(|p: Vec<u8>| {
        let n = p.len();
        format!("the Go prover's proof is {n} bytes, not {PROOF_BYTES}")
    })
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
