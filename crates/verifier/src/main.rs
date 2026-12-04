//! The verifier, from files: a **final proof**, and nothing else.
//!
//!     cargo run --release -p verifier -- final <admitted> <dir> <stem>
//!
//! The one form (`docs/tools.md` §6). `<dir>/<stem>` names the four files
//! `verifier::proof_archive::write_final` writes — the top node's key, its
//! statement, its block and its claims — and `<admitted>` the verifier's
//! admitted list, the identities of its deployment's node classes, which it
//! takes from a channel the prover does not control, never from the proof
//! (`docs/spec/proof.md` §10.4). The list is read first, then the four files
//! through `read_final`, and `verify_final` checks them, F1 to F6: the top
//! key's identity is admitted, its statement is a node's admitting exactly
//! that list, its block verifies at the journal's layer, no segment is left
//! open, the one setup claim every opening below merged into holds, and the
//! claims are the journal's. Accepted, the claims go to stdout, a line each,
//! `<identity> <io>` in 128 lowercase hex digits apiece, and nothing else
//! does.
//!
//! **A block's proof alone is not accepted.** The verifier accepts only a
//! proof compressed through recursion, whose top node verified every block it
//! claims; a block's or a shard's proof is what a node verifies, and
//! `verify_block` stays the library's entry point. The `block` form is
//! retired, and it and every other form are usage errors naming `final`.
//!
//! Exit 0 when the final proof verifies; 1 when it is refused, naming the
//! file that does not decode or the check that fails, its class and reason;
//! 2 on a usage error, the arguments or an `<admitted>` not of its form,
//! before any file of the proof is read.

use std::ffi::OsString;
use std::path::Path;

use verifier::proof_archive::{read_admitted, read_final};
use verifier::{verify_final, BlockClaim, ProgramIdentity};

const USAGE: &str = "usage: verifier final <admitted> <dir> <stem>";

fn main() {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    match args.first().and_then(|verb| verb.to_str()) {
        Some("final") => match &args[1..] {
            [admitted, dir, stem] => {
                let stem = stem
                    .to_str()
                    .unwrap_or_else(|| usage("the stem is not UTF-8"));
                verify(Path::new(admitted), Path::new(dir), stem);
            }
            _ => usage("`final` takes the admitted list, a directory and a stem"),
        },
        Some("block") => usage(
            "`block` is retired: a block's proof alone is not accepted, only a final proof, \
             compressed through recursion",
        ),
        _ => usage("expected the verb `final`"),
    }
}

/// The admitted list, then the final proof, then `verify_final`.
fn verify(admitted: &Path, dir: &Path, stem: &str) {
    // The list is the verifier's own: one not of its form is a usage error,
    // reported before any file of the proof is read.
    let admitted = read_admitted(admitted).unwrap_or_else(|e| usage(&e));
    let (vk, public, block, claims) = read_final(dir, stem).unwrap_or_else(|e| fail(&e));
    let name = dir.join(stem);
    // Each claim kept as F6 streams it, printed only once the whole final
    // proof is accepted.
    let mut kept = Vec::new();
    let streamed = claims.inspect(|claim| {
        if let Ok(claim) = claim {
            kept.push(*claim);
        }
    });
    let n = verify_final(&admitted, &vk, &block, &public, streamed)
        .unwrap_or_else(|e| fail(&format!("{}: {e}", name.display())));
    let claims = kept;
    eprintln!(
        "verifier: {}: the final proof verifies: {} block claim{}",
        name.display(),
        n,
        if n == 1 { "" } else { "s" }
    );
    for claim in &claims {
        println!("{}", claim_line(claim));
    }
}

/// A claim as stdout carries it: `<identity> <io>`, each digest's 8 lanes'
/// canonical bytes in order, as an identity's `to_bytes` lays them, in 128
/// lowercase hex digits.
fn claim_line(claim: &BlockClaim) -> String {
    format!(
        "{} {}",
        hex(&claim.identity.to_bytes()),
        hex(&ProgramIdentity(claim.io).to_bytes())
    )
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn usage(why: &str) -> ! {
    eprintln!("verifier: {why}");
    eprintln!("{USAGE}");
    std::process::exit(2);
}

fn fail(why: &str) -> ! {
    eprintln!("verifier: {why}");
    std::process::exit(1);
}
