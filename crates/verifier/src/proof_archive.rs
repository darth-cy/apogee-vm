//! **The one thing a proving run archives: the proof.**
//!
//! The prover streams, and streaming has no `TraceArchive` — the whole point is
//! that the execution is never held whole, a shard's columns outliving the
//! worker that proves them only until its opening batch is opened
//! (`docs/spec/streaming.md`). What a run has to leave behind is the *proof*,
//! and producing one can take a quarter of an hour that nobody should pay
//! twice.
//!
//! # A block is four files
//!
//! Four files under one directory, each the bare `to_bytes()` payload with no
//! header and no framing of this module's own:
//!
//! ```text
//!   <stem>.vk         VerifyingKey::to_bytes
//!   <stem>.identity   the identity this run claims, 128 lowercase hex digits + newline
//!   <stem>.public     PublicInputs::to_bytes   (the block's own statement)
//!   <stem>.block      BlockProof::to_bytes
//! ```
//!
//! [`write_proof`] writes them and [`read_proof`] reads them back. **The
//! `verifier` CLI reads none of them.** It accepts a final proof alone
//! (`docs/tools.md` §6): a block's proof is what a recursion node verifies,
//! not what a verifier accepts.
//!
//! **`.identity` is the prover's claim, and nothing reads it as more.** A key
//! recomputes its own identity when it loads, so the key is not its own
//! authority for it: what makes a proof a proof *of a particular program* is a
//! comparison against a value from a channel the prover does not control
//! (`host::verify`'s doc comment). Writing it beside the proof records what
//! this run claimed; it does not make the claim trustworthy, and [`read_proof`]
//! hands the bytes back without checking them against anything.
//!
//! **`<stem>.public` is redundant and is written anyway.** `BlockProof::
//! to_bytes` already carries the statement (`crates/verifier-core/src/
//! block.rs`), so [`read_proof`] could reconstruct it — but a reader should
//! not have to write a script to produce one.
//!
//! The `.vk` is the large file: it carries every config family's
//! `CircuitArtifact`. It is written unconditionally. A key cache nobody
//! validates is worse than a few MB, and a proof whose key is missing is not a
//! proof anyone can check.
//!
//! # A final proof is four files too, and they are the CLI's
//!
//! The top of a tree of recursion nodes (`docs/spec/proof.md` §10.4), which
//! [`write_final`] writes and [`read_final`] reads back:
//!
//! ```text
//!   <stem>.vk         the top node's VerifyingKey::to_bytes
//!   <stem>.public     its block's own statement, PublicInputs::to_bytes: input a
//!                     NodeInput, output a NodeJournal
//!   <stem>.block      its BlockProof::to_bytes
//!   <stem>.claims     the journal's block claims, a list of (identity, io)
//! ```
//!
//! `verifier final <admitted> <dir> <stem>` reads the four through
//! [`read_final`], and `crates/verifier/tests/cli.rs` writes them through
//! [`write_final`] rather than through a local closure, which is what keeps
//! the two from drifting.
//!
//! It has no `.identity`: whoever accepts a final proof holds the admitted
//! list, from a channel the prover does not control, and
//! [`crate::verify_final`] holds the top key's identity to it. The CLI takes
//! that list as a file of its own, `<admitted>`, which [`write_admitted`]
//! writes and [`read_admitted`] reads: an identity a line, as 128 lowercase
//! hex digits. **The list is the verifier's, never the prover's.** One a
//! prover writes beside its final proof records its claim, as `.identity`
//! does, and is evidence of nothing to anyone else:
//!
//! ```text
//!   verifier final <the deployment's admitted list, from your own channel> <dir> <stem>
//! ```

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read as _, Write as _};
use std::path::{Path, PathBuf};

use constants::recursion::FAM_MAX;
use verifier_core::{
    BlockClaim, BlockProof, NodeJournal, ProgramIdentity, PublicInputs, VerifyingKey, CLAIM_BYTES,
};

/// Where a proved block's four files landed.
///
/// Returned so that a caller can report the paths without rebuilding them from
/// the stem, and so that a test can assert on them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofPaths {
    pub vk: PathBuf,
    pub identity: PathBuf,
    pub public: PathBuf,
    pub block: PathBuf,
}

impl ProofPaths {
    /// The four paths `write_proof` would use, without writing anything.
    pub fn new(dir: &Path, stem: &str) -> ProofPaths {
        ProofPaths {
            vk: dir.join(format!("{stem}.vk")),
            identity: dir.join(format!("{stem}.identity")),
            public: dir.join(format!("{stem}.public")),
            block: dir.join(format!("{stem}.block")),
        }
    }
}

/// The 128 lowercase hex digits of a key's identity: a block archive's
/// `.identity`, and a line of the CLI's `<admitted>` ([`write_admitted`]).
///
/// Byte order is exactly `to_bytes()`'s, which is what [`read_admitted`]
/// parses back — there is no second convention.
pub fn identity_hex(vk: &VerifyingKey) -> String {
    hex(&vk.identity.to_bytes())
}

/// Bytes as lowercase hex digits, two a byte, in order.
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Write the four files under `dir`, creating it if it is not there.
///
/// The statement written is the block's own (`block.statement()`), never a
/// second copy a caller supplies: two statements that could disagree is the
/// mistake `host::verify` exists to make unmakeable, and this function makes
/// it the same way.
pub fn write_proof(
    dir: &Path,
    stem: &str,
    vk: &VerifyingKey,
    block: &BlockProof,
) -> Result<ProofPaths, String> {
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let paths = ProofPaths::new(dir, stem);
    let write = |path: &Path, bytes: &[u8]| -> Result<(), String> {
        fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
    };
    write(&paths.vk, &vk.to_bytes())?;
    write(
        &paths.identity,
        format!("{}\n", identity_hex(vk)).as_bytes(),
    )?;
    write(&paths.public, &block.statement().to_bytes())?;
    write(&paths.block, &block.to_bytes())?;
    Ok(paths)
}

/// Read the four files back: the inverse of [`write_proof`].
///
/// Each file goes through its own type's decoder, so a truncated or corrupted
/// file is named rather than producing a half-decoded value. The key goes
/// through `load_verifying_key`: `VerifyingKey::from_bytes`, whose load rules
/// recompute the identity from the key's own contents and revalidate every
/// circuit against the registry (`docs/spec/proof.md` §7).
///
/// The identity comes back as the 64 bytes, parsed from the file's hex. It is
/// **not** compared against the key's: a reader that wants that comparison
/// writes it, against a value from a channel the prover does not control.
pub fn read_proof(
    dir: &Path,
    stem: &str,
) -> Result<(VerifyingKey, [u8; 64], PublicInputs, BlockProof), String> {
    let paths = ProofPaths::new(dir, stem);
    let read = |path: &Path| -> Result<Vec<u8>, String> {
        fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
    };
    let vk = crate::load_verifying_key(&read(&paths.vk)?)
        .map_err(|e| format!("{}: {e}", paths.vk.display()))?;
    let identity = parse_identity(&read(&paths.identity)?)
        .map_err(|e| format!("{}: {e}", paths.identity.display()))?;
    let public = PublicInputs::from_bytes(&read(&paths.public)?)
        .map_err(|e| format!("{}: {e}", paths.public.display()))?;
    let block = BlockProof::from_bytes(&read(&paths.block)?)
        .map_err(|e| format!("{}: {e}", paths.block.display()))?;
    Ok((vk, identity, public, block))
}

/// Where a final proof's four files landed (`docs/spec/proof.md` §10.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalPaths {
    pub vk: PathBuf,
    pub public: PathBuf,
    pub block: PathBuf,
    pub claims: PathBuf,
}

impl FinalPaths {
    /// The four paths [`write_final`] would use, without writing anything.
    pub fn new(dir: &Path, stem: &str) -> FinalPaths {
        FinalPaths {
            vk: dir.join(format!("{stem}.vk")),
            public: dir.join(format!("{stem}.public")),
            block: dir.join(format!("{stem}.block")),
            claims: dir.join(format!("{stem}.claims")),
        }
    }
}

/// Write a final proof's four files under `dir`, creating it if it is not
/// there: the top node's key, its block's own statement — never a second
/// copy, as in [`write_proof`] — its block, and `claims`, the block claims
/// under it in block order, streamed to `<stem>.claims` a claim at a time
/// behind their count (`docs/spec/proof.md` §10.4), never held whole. Their
/// count is the top journal's `nblocks`, written first: a statement whose
/// output is no journal, a journal of no claim — an empty workload has no
/// final proof — and claims more or fewer than its count are refused, the
/// claims file then left incomplete.
pub fn write_final<I>(
    dir: &Path,
    stem: &str,
    vk: &VerifyingKey,
    block: &BlockProof,
    claims: I,
) -> Result<FinalPaths, String>
where
    I: IntoIterator<Item = BlockClaim>,
{
    let journal = NodeJournal::from_bytes(&block.statement().output)
        .map_err(|e| format!("the top statement's output is no journal: {e}"))?;
    if journal.nblocks == 0 {
        return Err("the journal claims no block, and a final proof claims at least one".into());
    }
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let paths = FinalPaths::new(dir, stem);
    let write = |path: &Path, bytes: &[u8]| -> Result<(), String> {
        fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
    };
    write(&paths.vk, &vk.to_bytes())?;
    write(&paths.public, &block.statement().to_bytes())?;
    write(&paths.block, &block.to_bytes())?;

    let named = |e: &dyn std::fmt::Display| format!("{}: {e}", paths.claims.display());
    let mut out = BufWriter::new(File::create(&paths.claims).map_err(|e| named(&e))?);
    out.write_all(&journal.nblocks.to_le_bytes())
        .map_err(|e| named(&e))?;
    let mut written = 0u32;
    for claim in claims {
        if written == journal.nblocks {
            return Err(named(&format_args!(
                "more claims than the journal's {}",
                journal.nblocks
            )));
        }
        out.write_all(&claim.to_bytes()).map_err(|e| named(&e))?;
        written += 1;
    }
    if written != journal.nblocks {
        return Err(named(&format_args!(
            "{written} claims, not the journal's {}",
            journal.nblocks
        )));
    }
    out.flush().map_err(|e| named(&e))?;
    Ok(paths)
}

/// Read a final proof's four files back: the inverse of [`write_final`].
/// The key, the statement and the block each go through their own decoder,
/// the key through its load, so a truncated or corrupted file is named rather
/// than half-decoded; the claims are a [`ClaimsReader`] over `<stem>.claims`,
/// its length held to its count before any claim is read. Nothing is checked
/// against anything else here: that is [`crate::verify_final`]'s, which reads
/// the claims a claim at a time.
pub fn read_final(
    dir: &Path,
    stem: &str,
) -> Result<(VerifyingKey, PublicInputs, BlockProof, ClaimsReader), String> {
    let paths = FinalPaths::new(dir, stem);
    let read = |path: &Path| -> Result<Vec<u8>, String> {
        fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
    };
    let vk = crate::load_verifying_key(&read(&paths.vk)?)
        .map_err(|e| format!("{}: {e}", paths.vk.display()))?;
    let public = PublicInputs::from_bytes(&read(&paths.public)?)
        .map_err(|e| format!("{}: {e}", paths.public.display()))?;
    let block = BlockProof::from_bytes(&read(&paths.block)?)
        .map_err(|e| format!("{}: {e}", paths.block.display()))?;
    let claims = ClaimsReader::open(&paths.claims)?;
    Ok((vk, public, block, claims))
}

/// A final proof's claims file, `list<(identity Fp[8], io Fp[8])>`
/// (`docs/spec/proof.md` §10.4), read a claim at a time: an iterator of
/// [`CLAIM_BYTES`] decoded at each step, each item a claim or the reason it
/// did not decode, which [`crate::verify_final`] streams through F6 in
/// bounded memory, whatever the count.
#[derive(Debug)]
pub struct ClaimsReader {
    file: BufReader<File>,
    count: u32,
    left: u32,
}

impl ClaimsReader {
    /// Open `path`: its `u32` count, and its length held to it — 4 bytes and
    /// [`CLAIM_BYTES`] a claim, nothing after — so that a file a byte short or
    /// long is refused by name before any claim is read.
    pub fn open(path: &Path) -> Result<ClaimsReader, String> {
        let named = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
        let file = File::open(path).map_err(|e| named(&e))?;
        let len = file.metadata().map_err(|e| named(&e))?.len();
        let mut file = BufReader::new(file);
        let mut count = [0u8; 4];
        file.read_exact(&mut count)
            .map_err(|_| named(&"the claims file is shorter than its count"))?;
        let count = u32::from_le_bytes(count);
        if len != 4 + CLAIM_BYTES as u64 * u64::from(count) {
            return Err(named(&format_args!(
                "{len} bytes, not the {count} claims' its count gives"
            )));
        }
        Ok(ClaimsReader {
            file,
            count,
            left: count,
        })
    }

    /// The claims the file holds, its count.
    pub fn total(&self) -> u32 {
        self.count
    }
}

impl Iterator for ClaimsReader {
    type Item = Result<BlockClaim, &'static str>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let mut bytes = [0u8; CLAIM_BYTES];
        Some(match self.file.read_exact(&mut bytes) {
            Ok(()) => BlockClaim::from_bytes(&bytes),
            Err(_) => {
                self.left = 0;
                Err("the claims file could not be read")
            }
        })
    }
}

/// Write `admitted` to `path` as the CLI's `<admitted>` (`docs/tools.md` §6):
/// an identity a line, its 64 canonical bytes in `to_bytes` order as 128
/// lowercase hex digits, then a newline, and nothing else. A list of no
/// identity or of more than `FAM_MAX`, which no node's public input holds,
/// is refused and nothing is written.
///
/// The list is the verifier's: the deployment's node classes' identities, in
/// its order (`docs/spec/orchestration.md` §1.5), from a channel the prover
/// does not control. A file of it beside a final proof, written by that
/// proof's prover, is the prover's claim and checks the proof against nothing.
pub fn write_admitted(path: &Path, admitted: &[ProgramIdentity]) -> Result<(), String> {
    if !(1..=FAM_MAX).contains(&admitted.len()) {
        return Err(format!(
            "{} identities: an admitted list holds 1 to {FAM_MAX}",
            admitted.len()
        ));
    }
    let text: String = admitted
        .iter()
        .map(|id| format!("{}\n", hex(&id.to_bytes())))
        .collect();
    fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// Read the CLI's `<admitted>` at `path`: the inverse of [`write_admitted`],
/// refusing every file it would not write — no identity or more than
/// `FAM_MAX`, a last line with no newline, a blank line, a line not exactly
/// 128 lowercase hex digits, a lane at or above `p` — by the path and, for a
/// line, its number.
pub fn read_admitted(path: &Path) -> Result<Vec<ProgramIdentity>, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    parse_admitted(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

/// 1 to `FAM_MAX` lines, each one identity and a newline.
fn parse_admitted(bytes: &[u8]) -> Result<Vec<ProgramIdentity>, String> {
    let Some(body) = bytes.strip_suffix(b"\n") else {
        return Err(if bytes.is_empty() {
            format!("no identity: an admitted list holds 1 to {FAM_MAX}")
        } else {
            "its last line has no newline".to_string()
        });
    };
    let lines: Vec<&[u8]> = body.split(|&b| b == b'\n').collect();
    if lines.len() > FAM_MAX {
        return Err(format!(
            "{} lines: an admitted list holds 1 to {FAM_MAX} identities",
            lines.len()
        ));
    }
    lines
        .iter()
        .enumerate()
        .map(|(i, line)| identity_of_line(line).map_err(|e| format!("line {}: {e}", i + 1)))
        .collect()
}

/// One identity: exactly 128 lowercase hex digits, its 64 canonical bytes
/// in `to_bytes` order, each lane below `p`.
fn identity_of_line(line: &[u8]) -> Result<ProgramIdentity, String> {
    if line.len() != 128 {
        return Err(format!(
            "{} characters, not 128 lowercase hex digits",
            line.len()
        ));
    }
    let digit = |c: u8| match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(format!("{:?} is not a lowercase hex digit", c as char)),
    };
    let mut bytes = [0u8; 64];
    for (byte, pair) in bytes.iter_mut().zip(line.chunks_exact(2)) {
        *byte = (digit(pair[0])? << 4) | digit(pair[1])?;
    }
    ProgramIdentity::from_bytes(&bytes).ok_or_else(|| "a lane is at or above p".to_string())
}

/// 128 hex digits, with whatever whitespace an editor left around them.
fn parse_identity(bytes: &[u8]) -> Result<[u8; 64], String> {
    let text = core::str::from_utf8(bytes).map_err(|_| "not UTF-8".to_string())?;
    let text = text.trim();
    if text.len() != 128 {
        return Err(format!("{} hex digits, not 128", text.len()));
    }
    let mut out = [0u8; 64];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16)
            .map_err(|_| format!("byte {i} is not hex"))?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use verifier_core::{BoundaryFinals, GkrProof, ShardProof};

    /// The four names: the stem, and one extension each.
    #[test]
    fn the_four_paths_are_the_stem_and_its_four_extensions() {
        let p = ProofPaths::new(Path::new("/tmp/out"), "mini-block");
        assert_eq!(p.vk, Path::new("/tmp/out/mini-block.vk"));
        assert_eq!(p.identity, Path::new("/tmp/out/mini-block.identity"));
        assert_eq!(p.public, Path::new("/tmp/out/mini-block.public"));
        assert_eq!(p.block, Path::new("/tmp/out/mini-block.block"));
    }

    /// The hex the CLI parses back, and nothing else.
    ///
    /// The CLI's `<admitted>` spells each identity as 128 lowercase hex digits
    /// in `to_bytes()` order, and the file spells the run's claim the same way,
    /// so a reader compares it with its own trusted value as one string.
    #[test]
    fn the_identity_file_round_trips_through_the_cli_s_own_spelling() {
        let mut bytes = [0u8; 64];
        for (i, b) in bytes.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(37).wrapping_add(3);
        }
        let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex.len(), 128);
        assert!(hex
            .chars()
            .all(|c| c.is_ascii_digit() || c.is_ascii_lowercase()));
        assert_eq!(parse_identity(hex.as_bytes()), Ok(bytes));
        // The trailing newline `write_proof` adds, and an editor's whitespace.
        assert_eq!(parse_identity(format!("{hex}\n").as_bytes()), Ok(bytes));
        assert_eq!(parse_identity(format!("  {hex} \n").as_bytes()), Ok(bytes));
        // And what is refused, by name rather than by a half-decoded value.
        assert!(parse_identity(b"").is_err());
        assert!(parse_identity(&hex.as_bytes()[..126]).is_err());
        assert!(parse_identity(format!("{hex}00").as_bytes()).is_err());
        assert!(parse_identity(&[b'z'; 128]).is_err());
    }

    /// **Write then read is the identity**, over a synthetic key and a block
    /// whose shards are shells, in two opening batches, one of whose openings
    /// is not the empty one.
    ///
    /// It verifies nothing and is not meant to: the property is that the four
    /// files carry the four values and each comes back through its own
    /// decoder. The real end-to-end path — a proved block written here, read
    /// back and verified — is `tests/rx.rs`'s, which is `#[ignore]`d because
    /// it proves a `2^20` statement. This is the fast test that covers the
    /// format in every workspace run.
    #[test]
    fn a_written_proof_reads_back_as_itself() {
        let vk = crate::tests::key();
        let statement = PublicInputs {
            input: vec![1, 2, 3],
            output: vec![4, 5],
            exit_status: 0,
            shard_counts: vec![0, 1, 0, 1, 1, 0],
            order: vec![
                constants::family::INIT_TEARDOWN,
                constants::family::PUBLIC_INPUT,
                constants::family::PUBLIC_OUTPUT,
            ],
            windows: vec![],
            boundary: BoundaryFinals {
                reg_ts: [0; 32],
                pc_ts: 0,
                reg_values: [0; 31],
            },
            memory_commitments: crate::tests::memory_zeros(),
        };
        // Three shells, because `BlockProof::from_bytes` requires one proof a
        // position, each with its two roots, and the statement
        // above counts three — `INIT_TEARDOWN` and the two public windows,
        // which every statement carries.
        let shell = |family: u32| ShardProof {
            family,
            shard_index: 0,
            ts_window: [0, 0],
            global_digest: field::Fp2::ZERO,
            witness_commitment: verifier_core::Commitment(vec![]),
            // Its two roots, which a block's reader holds every proof to.
            outputs: vec![field::Fp2::ONE; 2],
            gkr: GkrProof { layers: vec![] },
        };
        let mut openings = crate::tests::batches(&[[0, 1], [1, 3]]);
        openings[1].opening.terminal.nonce = 7;
        openings[1].opening.terminal.response = verifier_core::Response::Rice(vec![1, 2, 3]);
        let block = BlockProof {
            config: vk.config.clone(),
            statement: statement.clone(),
            shards: vec![
                shell(constants::family::INIT_TEARDOWN),
                shell(constants::family::PUBLIC_INPUT),
                shell(constants::family::PUBLIC_OUTPUT),
            ],
            openings,
        };

        // Keyed on the pid, which is what every test-side temp directory in
        // this repository does: a fixed path is unsafe to run twice at once.
        // `CARGO_TARGET_TMPDIR` is an integration-test variable and this is a
        // unit test, so it is not available here.
        let dir = std::env::temp_dir().join(format!("apogee-proof-archive-{}", std::process::id()));
        let paths = write_proof(&dir, "toy", &vk, &block).expect("the proof writes");
        assert_eq!(paths, ProofPaths::new(&dir, "toy"));

        let (vk2, id2, public2, block2) = read_proof(&dir, "toy").expect("it reads back");
        assert_eq!(vk2.to_bytes(), vk.to_bytes());
        assert_eq!(id2, vk.identity.to_bytes());
        assert_eq!(public2, statement);
        assert_eq!(block2.to_bytes(), block.to_bytes());
        assert_eq!(block2.openings(), block.openings());

        // The statement file is the block's own, not a second copy a caller
        // chose: `write_proof` takes no statement argument, so the two cannot
        // disagree.
        assert_eq!(&public2, block2.statement());

        // A truncated file is named, not half-decoded.
        std::fs::write(&paths.block, b"short").unwrap();
        let e = read_proof(&dir, "toy").expect_err("a truncated block");
        assert!(e.contains("toy.block"), "{e}");

        std::fs::remove_dir_all(&dir).ok();
    }

    /// The four names of a final proof: the stem, and one extension each.
    #[test]
    fn the_final_proof_s_four_paths_are_the_stem_and_its_four_extensions() {
        let p = FinalPaths::new(Path::new("/tmp/out"), "top");
        assert_eq!(p.vk, Path::new("/tmp/out/top.vk"));
        assert_eq!(p.public, Path::new("/tmp/out/top.public"));
        assert_eq!(p.block, Path::new("/tmp/out/top.block"));
        assert_eq!(p.claims, Path::new("/tmp/out/top.claims"));
    }

    /// **A written final proof reads back as itself** (`docs/spec/proof.md`
    /// §10.4): a synthetic key, a block of shells whose statement is a top
    /// node's — its input a `NodeInput`, its output a `NodeJournal` listing two
    /// claims — and those claims. The statement file is the block's own, the
    /// claims file one list of 260 bytes, and there is no identity file. It
    /// verifies nothing: `verify_final` on a proved one is
    /// `tests/final_proof.rs`. A claims file with a byte after its list, or a
    /// byte short, is refused by name.
    #[test]
    fn a_written_final_proof_reads_back_as_itself() {
        use verifier_core::{
            claims_chain, NodeInput, NodeJournal, SetupClaim, SETUP_VARS, ZERO_DIGEST,
        };

        let vk = crate::tests::key();
        let input = NodeInput {
            layer: 4,
            admitted: vec![vk.identity],
        };
        let claims: Vec<BlockClaim> = (1..=2u64)
            .map(|i| BlockClaim {
                identity: verifier_core::ProgramIdentity([field::Fp::from_u64(i); 8]),
                io: [field::Fp::from_u64(10 + i); 8],
            })
            .collect();
        let journal = NodeJournal {
            fam: input.fam(),
            layer: 4,
            setup: SetupClaim {
                rho: [field::Fp2::ONE; SETUP_VARS],
                s: field::Fp2::ONE,
            },
            nblocks: 2,
            nsegs: 0,
            h_start: ZERO_DIGEST,
            h_end: claims_chain(ZERO_DIGEST, &claims).unwrap().end(),
            segs: ZERO_DIGEST,
        };
        let statement = PublicInputs {
            input: input.to_bytes(),
            output: journal.to_bytes(),
            exit_status: 0,
            shard_counts: vec![0, 1, 0, 1, 1, 0],
            order: vec![
                constants::family::INIT_TEARDOWN,
                constants::family::PUBLIC_INPUT,
                constants::family::PUBLIC_OUTPUT,
            ],
            windows: vec![],
            boundary: BoundaryFinals {
                reg_ts: [0; 32],
                pc_ts: 0,
                reg_values: [0; 31],
            },
            memory_commitments: crate::tests::memory_zeros(),
        };
        let shell = |family: u32| ShardProof {
            family,
            shard_index: 0,
            ts_window: [0, 0],
            global_digest: field::Fp2::ZERO,
            witness_commitment: verifier_core::Commitment(vec![]),
            // Its two roots, which a block's reader holds every proof to.
            outputs: vec![field::Fp2::ONE; 2],
            gkr: GkrProof { layers: vec![] },
        };
        let block = BlockProof {
            config: vk.config.clone(),
            statement: statement.clone(),
            shards: vec![
                shell(constants::family::INIT_TEARDOWN),
                shell(constants::family::PUBLIC_INPUT),
                shell(constants::family::PUBLIC_OUTPUT),
            ],
            openings: crate::tests::batches(&[[0, 3]]),
        };

        let dir = std::env::temp_dir().join(format!("apogee-final-archive-{}", std::process::id()));
        let paths = write_final(&dir, "top", &vk, &block, claims.iter().copied())
            .expect("the final proof writes");
        assert_eq!(paths, FinalPaths::new(&dir, "top"));
        assert!(!dir.join("top.identity").exists(), "no identity file");

        let (vk2, public2, block2, claims2) = read_final(&dir, "top").expect("it reads back");
        assert_eq!(vk2.to_bytes(), vk.to_bytes());
        assert_eq!(public2, statement);
        assert_eq!(&public2, block2.statement());
        assert_eq!(block2.to_bytes(), block.to_bytes());
        assert_eq!(claims2.total(), 2);
        assert_eq!(claims2.collect::<Result<Vec<_>, _>>(), Ok(claims.clone()));
        assert_eq!(NodeJournal::from_bytes(&public2.output), Ok(journal));
        assert_eq!(NodeInput::from_bytes(&public2.input), Ok(input));

        let bytes = std::fs::read(&paths.claims).expect("the claims file");
        assert_eq!(bytes.len(), 4 + 2 * 128);
        std::fs::write(&paths.claims, [&bytes[..], &[0u8][..]].concat()).unwrap();
        let e = read_final(&dir, "top").expect_err("a byte after the claims");
        assert!(e.contains("top.claims"), "{e}");
        std::fs::write(&paths.claims, &bytes[..bytes.len() - 1]).unwrap();
        let e = read_final(&dir, "top").expect_err("the claims a byte short");
        assert!(e.contains("top.claims"), "{e}");

        std::fs::remove_dir_all(&dir).ok();
    }

    /// **The admitted list's file is exactly its form** (`docs/tools.md` §6):
    /// written and read back for 1, 3 and `FAM_MAX` identities, `129·n`
    /// bytes, each line `identity_hex`'s spelling; a list of none or of
    /// `FAM_MAX + 1` is not written; and every other file is refused: empty,
    /// no newline at its end, a blank line, a line a digit short or long,
    /// uppercase, a carriage return, a space, a lane at or above `p`, and
    /// `FAM_MAX + 1` lines. A file that is not there is named.
    #[test]
    fn the_admitted_list_s_file_round_trips_and_refuses_anything_else() {
        // Lanes whose hex holds letters, so that a case change is a change.
        let id = |seed: u64| {
            ProgramIdentity(core::array::from_fn(|i| {
                field::Fp::from_u64(0x00ab_cdef_0000_0000 + 1000 * seed + i as u64)
            }))
        };
        let dir = std::env::temp_dir().join(format!("apogee-admitted-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("deployment.admitted");
        for n in [1, 3, FAM_MAX] {
            let list: Vec<ProgramIdentity> = (0..n as u64).map(id).collect();
            write_admitted(&path, &list).expect("the list writes");
            let text = fs::read_to_string(&path).unwrap();
            assert_eq!(text.len(), 129 * n, "a line an identity");
            assert!(text.starts_with(&format!("{}\n", hex(&list[0].to_bytes()))));
            assert_eq!(read_admitted(&path), Ok(list), "{n} identities");
        }
        let too_many: Vec<ProgramIdentity> = (0..=FAM_MAX as u64).map(id).collect();
        for list in [&[][..], &too_many[..]] {
            assert!(
                write_admitted(&dir.join("unwritten"), list).is_err(),
                "{} identities",
                list.len()
            );
        }
        assert!(!dir.join("unwritten").exists(), "nothing is written");

        let line = format!("{}\n", hex(&id(1).to_bytes()));
        assert_eq!(line.len(), 129);
        let refused = [
            ("empty", String::new()),
            ("no newline at its end", line.trim_end().to_string()),
            ("a blank line", format!("{line}\n{line}")),
            ("a line a digit short", format!("{}\n", &line[..127])),
            ("a line a digit long", format!("{}0\n", line.trim_end())),
            ("uppercase", line.to_uppercase()),
            ("a carriage return", line.replace('\n', "\r\n")),
            ("a space", format!(" {line}")),
            (
                "a lane at or above p",
                format!("{}{}\n", "f".repeat(16), "0".repeat(112)),
            ),
            ("FAM_MAX + 1 lines", line.repeat(FAM_MAX + 1)),
        ];
        for (name, text) in refused {
            assert!(parse_admitted(text.as_bytes()).is_err(), "{name}");
            fs::write(&path, &text).unwrap();
            let e = read_admitted(&path).expect_err(name);
            assert!(e.contains("deployment.admitted"), "{name}: {e}");
        }
        assert_eq!(parse_admitted(line.as_bytes()), Ok(vec![id(1)]));
        let e = read_admitted(&dir.join("absent")).expect_err("no file");
        assert!(e.contains("absent"), "{e}");

        fs::remove_dir_all(&dir).ok();
    }
}
