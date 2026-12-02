//! Fixture plumbing for `crates/program`'s suites.
//!
//! The guests are built from `guests/` (`test_support::guest_elf`), and the
//! ISA corpus is `crates/isa`'s, read in place rather than kept as a second
//! copy. This crate's own fixture lives in `tests/vectors/`.

#![allow(dead_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use constants::family;
use loader::{load_elf, ProgramImage, Segment, Slot};
use program::{decode_program, ProgramError, ProgramParams};

/// The guests the tests build, in `guests/Cargo.toml`'s order: every one
/// but the application guests, set aside until the deployment suite mints
/// them again.
pub const GUESTS: [&str; 11] = [
    "fib",
    "echo",
    "rvc-dense",
    "atomics",
    "opcodes",
    "heap",
    "addsub",
    "control",
    "alu",
    "mem",
    "shards",
];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read(path: PathBuf) -> Vec<u8> {
    fs::read(&path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()))
}

pub fn isa_vector(name: &str) -> Vec<u8> {
    read(root().join("crates/isa/tests/vectors").join(name))
}

pub fn own_vector(name: &str) -> Vec<u8> {
    read(root().join("crates/program/tests/vectors").join(name))
}

/// A guest, built from `guests/` and loaded.
pub fn guest(name: &str) -> ProgramImage {
    load_elf(&test_support::guest_elf(name)).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

/// Every instruction slot of an image, as `(pc, word, compressed)`.
pub fn instructions(image: &ProgramImage) -> Vec<(u32, u32, bool)> {
    image
        .slots
        .iter()
        .enumerate()
        .filter_map(|(i, slot)| match *slot {
            Slot::Instruction { word, compressed } => {
                Some((image.slot_base + 2 * i as u32, word, compressed))
            }
            _ => None,
        })
        .collect()
}

/// Every family at the smallest menu height a *decoded* table can take.
///
/// The menu opens with `2^12`, the two public-value families' pinned height,
/// and no guest's code fits in a table that short. The floor for an
/// instruction table is therefore the menu's *second* entry, and the tests
/// below spell that height out in their own arithmetic — pc `0x1fffe` is row
/// 65535 — so it is asserted here rather than left to an index. A 2^16 table
/// is cheap enough to export in full, and every committed guest fits in one.
pub fn smallest() -> ProgramParams {
    let height = family::HEIGHT_MENU[1];
    assert_eq!(height, 1 << 16, "the menu's second entry is not 2^16");
    ProgramParams {
        heights: [height; family::COUNT as usize],
        ..ProgramParams::defaults()
    }
}

/// Every family at the smallest menu height this image's code fits in.
///
/// A table's rows are absolute pcs, one per halfword, so a family's height has
/// to reach past its last instruction — and the heights are per family, which
/// makes the *smallest* family's the binding one. A test that is not *about*
/// the heights takes the ones that fit. `ADD_SUB_LUI_AUIPC` alone takes the
/// next menu height where its compact one, `2^16`, refuses the image's word
/// forms ([`smallest_for`]).
pub fn fitting(image: &ProgramImage) -> ProgramParams {
    for &height in &family::HEIGHT_MENU {
        let mut params = ProgramParams {
            heights: [height; family::COUNT as usize],
            ..ProgramParams::defaults()
        };
        if let Err(ProgramError::CompactWordForm { .. }) = decode_program(image, &params) {
            params.heights[family::ADD_SUB_LUI_AUIPC as usize] = 1 << 18;
        }
        if decode_program(image, &params).is_ok() {
            return params;
        }
    }
    panic!("no menu height holds this image's code")
}

/// [`smallest`] for `image`: every family at `2^16`, but `ADD_SUB_LUI_AUIPC`
/// at `2^18` where the image has a word form, which derivation refuses at the
/// family's compact height (`docs/spec/program.md` §5).
pub fn smallest_for(image: &ProgramImage) -> ProgramParams {
    let mut params = smallest();
    if let Err(ProgramError::CompactWordForm { .. }) = decode_program(image, &params) {
        params.heights[family::ADD_SUB_LUI_AUIPC as usize] = 1 << 18;
    }
    params
}

/// A one-segment image of 32-bit `words` at `at`, built by hand.
pub fn image_of(at: u32, words: &[u32]) -> ProgramImage {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut slots = Vec::new();
    for word in words {
        slots.push(Slot::Instruction {
            word: *word,
            compressed: false,
        });
        slots.push(Slot::MidInstruction);
    }
    ProgramImage {
        entry: at,
        segments: vec![Segment {
            vaddr: at,
            mem_len: bytes.len() as u32,
            bytes,
        }],
        slot_base: at,
        slots,
        delegations: Vec::new(),
        rx: Vec::new(),
    }
}

/// Build one guest from source into a fresh target directory, the way
/// `crates/loader/tests/common` does and for the same reasons: nothing from the
/// ambient environment reaches rustc, because the bytes are compared.
pub fn build(name: &str, slot: &str) -> Vec<u8> {
    build_profile(name, slot, "debug")
}

/// The same, at `profile` — `debug` or `release`.
///
/// `guests/Cargo.toml` pins both profiles to the same semantics; they differ in
/// `opt-level`.
pub fn build_profile(name: &str, slot: &str, profile: &str) -> Vec<u8> {
    let guest_dir = root().join("guests").join(name);
    let target_dir = std::env::temp_dir().join(format!("apogee-program-{slot}-{name}"));
    let _ = fs::remove_dir_all(&target_dir);
    let mut command = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    command
        .current_dir(&guest_dir)
        .args(["build", "--target", "riscv64imac-unknown-none-elf"])
        .env("CARGO_TARGET_DIR", &target_dir);
    if profile == "release" {
        command.arg("--release");
    }
    for key in [
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_BUILD_RUSTFLAGS",
        "CARGO_BUILD_TARGET",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
    ] {
        command.env_remove(key);
    }
    let out = command.output().expect("running cargo for a guest");
    assert!(
        out.status.success(),
        "{name}: guest build failed\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = read(
        target_dir
            .join(format!("riscv64imac-unknown-none-elf/{profile}"))
            .join(name),
    );
    let _ = fs::remove_dir_all(&target_dir);
    bytes
}
