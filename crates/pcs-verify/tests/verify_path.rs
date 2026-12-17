//! Stage B's acceptance check on the opening verifier, read off its source
//! (`docs/spec/pcs.md` §4.1, §4.2, §7.2, §7.3; `docs/spec/proof.md` §6): the
//! path of `pcs_verify::verify` reads no setup view and forms no ring
//! product. Akita-G's, `verify_g` (§9), does both, but only in its exact
//! terminal `exact`, which alone reads a view and alone calls `ring::mul_acc`,
//! and in `setup::sigma_direct`: code Akita-R's path never runs.
//!
//! Every setup coefficient a fold's or the terminal's rows weigh is the
//! prover's, reduced by a scan to a claim that the merge folds into the one
//! `verify` returns and its caller checks (`check_claim`, step 12); every ring
//! element the verifier meets it evaluates at a point and never multiplies by
//! another. So a setup view is read by `relation::view` alone, which `view_at`
//! alone calls, which the walk `relation::relation` alone calls, which nothing
//! in the crate calls: the prover and the tests walk the rows, the verifier
//! never. `verify`, a fold and the terminal take no setup, and the fold's
//! public inputs carry none. And the crate defines no ring product, the
//! three the verifier formed before its terminal was evaluated (`ring::mul`,
//! `embed_mul`, `Sparse::mul_acc`) among them.
//!
//! The source is read as the compiler reads it, comments and the contents of
//! string and character literals aside, so prose naming a view or a product
//! is not a call of one.

use std::fs;
use std::path::Path;

/// `src` without its comments and with its string and character literals
/// emptied: line and block comments, doc comments among them, dropped, and
/// a literal's quotes kept around nothing. A `'` that opens no character
/// literal is a lifetime's and stays.
fn code(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        match (b[i], b.get(i + 1).copied()) {
            (b'/', Some(b'/')) => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            (b'/', Some(b'*')) => {
                let mut depth = 0;
                while i < b.len() {
                    match (b[i], b.get(i + 1).copied()) {
                        (b'/', Some(b'*')) => {
                            depth += 1;
                            i += 2;
                        }
                        (b'*', Some(b'/')) => {
                            depth -= 1;
                            i += 2;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => i += 1,
                    }
                }
            }
            (b'"', _) => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
                out.extend_from_slice(b"\"\"");
                i += 1;
            }
            (b'\'', Some(b'\\')) => {
                i += 2;
                while i < b.len() && b[i] != b'\'' {
                    i += 1;
                }
                out.extend_from_slice(b"''");
                i += 1;
            }
            (b'\'', Some(_)) if b.get(i + 2) == Some(&b'\'') => {
                out.extend_from_slice(b"''");
                i += 3;
            }
            (c, _) => {
                out.push(c);
                i += 1;
            }
        }
    }
    String::from_utf8(out).expect("whole characters are kept or dropped")
}

/// Every `.rs` file under the crate's `src`, as its path from `src` and its
/// code, in path order.
fn sources() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    let mut dirs = vec![root.clone()];
    while let Some(dir) = dirs.pop() {
        let entries = fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        for entry in entries {
            let path = entry.expect("a directory entry").path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let text =
                    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                let name = path.strip_prefix(&root).expect("under src");
                files.push((name.display().to_string(), code(&text)));
            }
        }
    }
    files.sort();
    files
}

/// The code of the file at `name`, from `src`.
fn file<'a>(files: &'a [(String, String)], name: &str) -> &'a str {
    &files
        .iter()
        .find(|(n, _)| n == name)
        .unwrap_or_else(|| panic!("no src/{name}"))
        .1
}

/// The calls of `name` in `code`: `name` followed by `(` or `::<`, not the
/// tail of a longer identifier and not a definition's name.
fn calls(code: &str, name: &str) -> usize {
    code.match_indices(name)
        .filter(|&(at, _)| {
            let before = &code[..at];
            let after = &code[at + name.len()..];
            let joined = before
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_');
            !joined
                && !before.trim_end().ends_with("fn")
                && (after.starts_with('(') || after.starts_with("::<"))
        })
        .count()
}

/// The definitions of a function `name` in `code`.
fn defines(code: &str, name: &str) -> usize {
    code.matches(&format!("fn {name}(")).count() + code.matches(&format!("fn {name}<")).count()
}

/// The top-level item that starts at `head` in `code`, to its closing brace,
/// which rustfmt puts at the start of a line.
fn item<'a>(code: &'a str, head: &str) -> &'a str {
    let start = code.find(head).unwrap_or_else(|| panic!("no `{head}`"));
    let end = code[start..]
        .find("\n}")
        .map_or(code.len(), |e| start + e + 2);
    &code[start..end]
}

/// The parameters of the function that starts at `head` in `code`: what its
/// parentheses hold, return type aside.
fn parameters<'a>(code: &'a str, head: &str) -> &'a str {
    let f = item(code, head);
    let open = f.find('(').expect("a parameter list");
    let close = [") ->", ") {"]
        .iter()
        .filter_map(|end| f.find(end))
        .min()
        .expect("the parameter list's end");
    &f[open + 1..close]
}

/// **A setup view is read by the walk alone, and the verifier never walks**:
/// `view` is called once in the crate, by `view_at`; `view_at` once, by the
/// walk `relation`; and the walk nowhere. So no function `verify` reaches
/// reads a view, whatever the debug build checks beside it.
#[test]
fn a_setup_view_is_read_by_the_walk_alone_and_nothing_in_the_crate_walks() {
    let files = sources();
    assert!(files.len() >= 10, "the crate's sources: {}", files.len());
    for (name, code) in &akita_r(&files) {
        let (view, view_at) = (calls(code, "view"), calls(code, "view_at"));
        if name == "relation.rs" {
            assert_eq!((view, view_at), (1, 1), "{name}: one call of each");
        } else {
            assert_eq!((view, view_at), (0, 0), "{name} reads a setup view");
        }
        assert_eq!(calls(code, "relation"), 0, "{name} walks the rows");
    }
    let relation = file(&files, "relation.rs");
    for f in ["view", "view_at", "relation"] {
        assert_eq!(defines(relation, f), 1, "`{f}` is relation.rs's");
    }
    assert_eq!(
        calls(item(relation, "fn view_at("), "view"),
        1,
        "`view` is read by `view_at`"
    );
    assert_eq!(
        calls(item(relation, "fn relation("), "view_at"),
        1,
        "`view_at` is called by the walk"
    );
}

/// **Nothing on Akita-R's path takes a setup**: `verify` and the terminal
/// have no setup parameter — no prefix of base-field coefficients, no
/// `Setup` — and both hand their batch or terminal none, so a fold's one
/// `Public` gives an empty setup. Only `verify_g` passes one.
#[test]
fn the_verifier_takes_no_setup_and_its_folds_give_none() {
    let files = sources();
    let verify = file(&files, "verify.rs");
    for head in ["pub fn verify(", "pub fn terminal("] {
        let p = parameters(verify, head);
        for word in ["setup", "Setup", "[Fp]"] {
            assert!(!p.contains(word), "`{head}` takes `{word}`: ({p})");
        }
        assert!(item(verify, head).contains("None)"), "`{head}` passes none");
    }
    assert_eq!(
        verify.matches("Public {").count(),
        1,
        "a fold's public inputs"
    );
    assert_eq!(verify.matches("setup.unwrap_or(&[])").count(), 1);
}

/// The crate's sources with Akita-G's exact terminal and its one product,
/// `ring::mul_acc`, taken out (§9).
fn akita_r(files: &[(String, String)]) -> Vec<(String, String)> {
    let cut = |code: &str, head| code.replace(item(code, head), "");
    files
        .iter()
        .map(|(name, code)| match name.as_str() {
            "verify.rs" => (name.clone(), cut(code, "fn exact(")),
            "ring.rs" => (name.clone(), cut(code, "pub fn mul_acc(")),
            _ => (name.clone(), code.clone()),
        })
        .collect()
}

/// **The crate defines no ring product but Akita-G's**: no function of
/// `ring.rs` but `mul_acc` is a product — none is named for a multiplication,
/// a convolution or an NTT —
/// and no file names `ring::mul`, `embed_mul` or `mul_acc`, the products the
/// verifier formed before its terminal was evaluated (`docs/spec/pcs.md`
/// §7.2), or a negacyclic one. A ring element is evaluated (`ring::eval`,
/// `Sparse::eval`, `embed_eval`), never multiplied.
#[test]
fn the_crate_defines_no_ring_product() {
    let files = akita_r(&sources());
    let ring = file(&files, "ring.rs");
    let names: Vec<&str> = ring
        .match_indices("fn ")
        .filter(|&(at, _)| {
            !ring[..at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .map(|(at, _)| {
            let rest = &ring[at + 3..];
            let len = rest
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            &rest[..len]
        })
        .collect();
    for f in ["eval", "embed_eval", "powers"] {
        assert!(names.contains(&f), "ring.rs defines `{f}`: {names:?}");
    }
    for f in &names {
        for product in ["mul", "convol", "ntt"] {
            assert!(!f.contains(product), "ring.rs defines `{f}`, a product");
        }
    }
    for (name, code) in &files {
        for product in ["embed_mul", "mul_acc", "negacyclic"] {
            assert_eq!(
                calls(code, product) + defines(code, product),
                0,
                "{name} names `{product}`"
            );
        }
        assert!(!code.contains("ring::mul"), "{name} names `ring::mul`");
    }
}
