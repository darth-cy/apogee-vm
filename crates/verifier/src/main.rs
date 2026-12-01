//! The verifier, from files.
//!
//!     cargo run -p verifier -- block <verifying-key> <identity-hex> <public-inputs> <block>
//!
//! The key is loaded, its identity compared with the one given — a verifier
//! takes a program's identity from a channel the prover does not control, never
//! from the key or the proof — and then the block is verified against the
//! public-inputs file, at layer 0: an app's block (`docs/spec/proof.md` §2).
//! `<identity-hex>` is the identity's 64 canonical bytes as 128 lowercase hex
//! digits, in `to_bytes` order.
//!
//! A statement is proven only when **every one of its shards** is and every
//! claim they leave is opened: a shard checks the memory argument's
//! reconciliation over roots the other shards' proofs establish, and its
//! column claims are opened with the rest of its opening batch's
//! (`docs/spec/proof.md` §5.1). So the one input is a `BlockProof`, which
//! carries the whole shard set, its opening batches and the statement it
//! binds, and `verify_block` checks it: the per-shard path, each batch's
//! opening, the block's structural and time-window checks, and last every
//! batch's setup claim against the key's setup, which the key's load expands
//! (`docs/spec/proof.md` §6, §7). A `ShardProof` file carries no opening and
//! does not verify alone, so there is no form over loose shard proofs.
//!
//! Exit 0 when the block verifies; 1 naming the file refused and why; 2 on a
//! usage error.

use std::fs;

use verifier::{load_verifying_key, verify_block, BlockProof, PublicInputs, VerifyingKey};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("block") => match args.as_slice() {
            [_, key, identity, public, block] => {
                let (vk, public) = load(key, identity, public);
                let block_proof = BlockProof::from_bytes(&read(block))
                    .unwrap_or_else(|e| fail(&format!("{block}: {e}")));
                match verify_block(&vk, &block_proof, &public, 0) {
                    Ok(claims) => println!(
                        "{block}: the block verifies: {} shards in {} opening batches, \
                         {} setup claims held",
                        block_proof.shard_proofs().len(),
                        block_proof.openings().len(),
                        claims.len()
                    ),
                    Err(e) => fail(&format!("{block}: {e}")),
                }
            }
            _ => usage("block expects a key, an identity, the public inputs and one block"),
        },
        _ => usage("expected the block verb"),
    }
}

/// The key, its identity held to the one given, and the statement.
fn load(key: &str, identity: &str, public: &str) -> (VerifyingKey, PublicInputs) {
    let trusted =
        parse_identity(identity).unwrap_or_else(|| usage("the identity is not 128 hex digits"));
    let vk = load_verifying_key(&read(key)).unwrap_or_else(|e| fail(&format!("{key}: {e}")));
    if vk.identity.to_bytes() != trusted {
        fail(&format!("{key}: the key's identity is not the one given"));
    }
    let statement =
        PublicInputs::from_bytes(&read(public)).unwrap_or_else(|e| fail(&format!("{public}: {e}")));
    (vk, statement)
}

fn parse_identity(hex: &str) -> Option<[u8; 64]> {
    let digits = hex.as_bytes();
    if digits.len() != 128 {
        return None;
    }
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut out = [0u8; 64];
    for (i, pair) in digits.chunks(2).enumerate() {
        out[i] = nibble(pair[0])? << 4 | nibble(pair[1])?;
    }
    Some(out)
}

fn read(path: &str) -> Vec<u8> {
    fs::read(path).unwrap_or_else(|e| fail(&format!("reading {path}: {e}")))
}

fn usage(why: &str) -> ! {
    eprintln!("verifier: {why}");
    eprintln!("usage: verifier block <verifying-key> <identity-hex> <public-inputs> <block>");
    std::process::exit(2);
}

fn fail(why: &str) -> ! {
    eprintln!("verifier: {why}");
    std::process::exit(1);
}
