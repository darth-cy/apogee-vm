//! **The one thing a proving run archives: the final proof.**
//!
//! The prover streams, and streaming has no `TraceArchive` — the whole point is
//! that the execution is never held whole, a shard's columns outliving the
//! worker that proves them only until its opening batch is opened
//! (`docs/spec/streaming.md`). What a run has to leave behind is the *proof*,
//! and producing one can take a quarter of an hour that nobody should pay
//! twice. A block's proof alone is not archived: it is what a recursion node
//! verifies and what the Prover Host checks internally, not what a verifier
//! accepts (`docs/tools.md` §6).
//!
//! # A final proof is four files, and they are the CLI's
//!
//! The top of a tree of recursion nodes (`docs/spec/proof.md` §10.4), which
//! [`write_final`] writes and [`read_final`] reads back:
//!
//! ```text
//!   <stem>.vk         the top node's VerifyingKey::to_bytes
//!   <stem>.public     its block's own statement, PublicInputs::to_bytes: input a
//!                     NodeInput, output a NodeJournal
//!   <stem>.block      its BlockProof::to_bytes
//!   <stem>.claims     the journal's one block claim, BlockClaim::to_bytes:
//!                     (identity, io)
//! ```
//!
//! `verifier final <admitted> <dir> <stem>` reads the four through
//! [`read_final`], and `crates/verifier/tests/cli.rs` writes them through
//! [`write_final`] rather than through a local closure, which is what keeps
//! the two from drifting.
//!
//! No file of it names an identity: whoever accepts a final proof holds the
//! admitted list, from a channel the prover does not control, and
//! [`crate::verify_final`] holds the top key's identity to it. The CLI takes
//! that list as a file of its own, `<admitted>`, which [`write_admitted`]
//! writes and [`read_admitted`] reads: an identity a line, as 128 lowercase
//! hex digits. **The list is the verifier's, never the prover's.** One a
//! prover writes beside its final proof records its claim, and is evidence of
//! nothing to anyone else:
//!
//! ```text
//!   verifier final <the deployment's admitted list, from your own channel> <dir> <stem>
//! ```

use std::fs;
use std::path::{Path, PathBuf};

use constants::recursion::FAM_MAX;
use verifier_core::{BlockClaim, BlockProof, ProgramIdentity, PublicInputs, VerifyingKey};

/// Bytes as lowercase hex digits, two a byte, in order.
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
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
/// copy a caller supplies — its block, and `claim`, the one block claim
/// under it (`docs/spec/proof.md` §10.4). Nothing is checked here: that is
/// [`crate::verify_final`]'s.
pub fn write_final(
    dir: &Path,
    stem: &str,
    vk: &VerifyingKey,
    block: &BlockProof,
    claim: &BlockClaim,
) -> Result<FinalPaths, String> {
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let paths = FinalPaths::new(dir, stem);
    let write = |path: &Path, bytes: &[u8]| -> Result<(), String> {
        fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
    };
    write(&paths.vk, &vk.to_bytes())?;
    write(&paths.public, &block.statement().to_bytes())?;
    write(&paths.block, &block.to_bytes())?;
    write(&paths.claims, &claim.to_bytes())?;
    Ok(paths)
}

/// Read a final proof's four files back: the inverse of [`write_final`].
/// Each goes through its own decoder, the key through its load, so a
/// truncated or corrupted file — the claim's a byte short or long among them
/// — is named rather than half-decoded. Nothing is checked against anything
/// else here: that is [`crate::verify_final`]'s.
pub fn read_final(
    dir: &Path,
    stem: &str,
) -> Result<(VerifyingKey, PublicInputs, BlockProof, BlockClaim), String> {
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
    let claim = BlockClaim::from_bytes(&read(&paths.claims)?)
        .map_err(|e| format!("{}: {e}", paths.claims.display()))?;
    Ok((vk, public, block, claim))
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

#[cfg(test)]
mod tests {
    use super::*;
    use verifier_core::{BoundaryFinals, GkrProof, ShardProof};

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
    /// node's — its input a `NodeInput`, its output a `NodeJournal` of one
    /// claim — and that claim. The statement file is the block's own, the
    /// claims file the claim's 128 bytes, and there is no identity file. It
    /// verifies nothing: `verify_final` on a proved one is
    /// `tests/final_proof.rs`. A claims file with a byte after its claim, or
    /// a byte short, is refused by name.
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
        let claim = BlockClaim {
            identity: verifier_core::ProgramIdentity([field::Fp::from_u64(1); 8]),
            io: [field::Fp::from_u64(11); 8],
        };
        let journal = NodeJournal {
            fam: input.fam(),
            layer: 4,
            setup: SetupClaim {
                rho: [field::Fp2::ONE; SETUP_VARS],
                s: field::Fp2::ONE,
            },
            nblocks: 1,
            nsegs: 0,
            h_start: ZERO_DIGEST,
            h_end: claims_chain(ZERO_DIGEST, &[claim]).unwrap().end(),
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
        let paths = write_final(&dir, "top", &vk, &block, &claim).expect("the final proof writes");
        assert_eq!(paths, FinalPaths::new(&dir, "top"));
        assert!(!dir.join("top.identity").exists(), "no identity file");

        let (vk2, public2, block2, claim2) = read_final(&dir, "top").expect("it reads back");
        assert_eq!(vk2.to_bytes(), vk.to_bytes());
        assert_eq!(public2, statement);
        assert_eq!(&public2, block2.statement());
        assert_eq!(block2.to_bytes(), block.to_bytes());
        assert_eq!(claim2, claim);
        assert_eq!(NodeJournal::from_bytes(&public2.output), Ok(journal));
        assert_eq!(NodeInput::from_bytes(&public2.input), Ok(input));

        let bytes = std::fs::read(&paths.claims).expect("the claims file");
        assert_eq!(bytes.len(), 128);
        std::fs::write(&paths.claims, [&bytes[..], &[0u8][..]].concat()).unwrap();
        let e = read_final(&dir, "top").expect_err("a byte after the claim");
        assert!(e.contains("top.claims"), "{e}");
        std::fs::write(&paths.claims, &bytes[..bytes.len() - 1]).unwrap();
        let e = read_final(&dir, "top").expect_err("the claim a byte short");
        assert!(e.contains("top.claims"), "{e}");

        std::fs::remove_dir_all(&dir).ok();
    }

    /// **The admitted list's file is exactly its form** (`docs/tools.md` §6):
    /// written and read back for 1, 3 and `FAM_MAX` identities, `129·n`
    /// bytes, each line an identity's bytes in lowercase hex; a list of none
    /// or of `FAM_MAX + 1` is not written; and every other file is refused:
    /// empty, no newline at its end, a blank line, a line a digit short or
    /// long, uppercase, a carriage return, a space, a lane at or above `p`,
    /// and `FAM_MAX + 1` lines. A file that is not there is named.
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
