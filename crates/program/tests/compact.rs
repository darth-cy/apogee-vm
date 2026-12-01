//! Derivation refuses `addiw`, `addw` and `subw`, compressed or not, where
//! `ADD_SUB_LUI_AUIPC`'s height is its compact one, `2^16`
//! (`docs/spec/program.md` §5): the compact form holds `rd_lo_sign` 0 and has
//! no sign for their results, so no row of its table may be one
//! (`docs/spec/add-sub.md` §6). The refusal is the sweep's, so it names the
//! lowest such pc; at `2^18` and above they are rows like any other.

mod common;

use constants::family;
use loader::{load_elf, ProgramImage, Slot};
use program::{decode_program, ProgramError, ProgramParams};

const FAM: u32 = family::ADD_SUB_LUI_AUIPC;

fn addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x13
}
fn addiw(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x1b
}
fn addw(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (rs2 << 20) | (rs1 << 15) | (rd << 7) | 0x3b
}
fn subw(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (0x20 << 25) | addw(rd, rs1, rs2)
}
const ECALL: u32 = 0x0000_0073;

/// `c.addiw a5, −1`, `c.subw a4, a5` and `c.addw a4, a5`, and `c.nop`.
const C_ADDIW: u32 = 0x37fd;
const C_SUBW: u32 = 0x9f1d;
const C_ADDW: u32 = 0x9f3d;
const C_NOP: u32 = 0x0001;

/// A static RV64 executable holding `words` at `0x10000`, loaded: the
/// loader sweeps its slots, expanding each compressed instruction.
fn image(words: &[u32]) -> ProgramImage {
    let text: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for half in [2u16, 243] {
        out.extend_from_slice(&half.to_le_bytes()); // e_type ET_EXEC, e_machine RISC-V
    }
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version
    for word in [0x1_0000u64, 64, 0] {
        out.extend_from_slice(&word.to_le_bytes()); // entry, phoff, shoff
    }
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags
    for half in [64u16, 56, 1, 64, 0, 0] {
        out.extend_from_slice(&half.to_le_bytes()); // ehsize, phentsize, phnum, ...
    }
    let len = text.len() as u64;
    out.extend_from_slice(&1u32.to_le_bytes()); // one PT_LOAD
    out.extend_from_slice(&5u32.to_le_bytes()); // R|X
    for word in [120u64, 0x1_0000, 0x1_0000, len, len, 4] {
        out.extend_from_slice(&word.to_le_bytes()); // offset, vaddr, paddr, sizes, align
    }
    out.extend_from_slice(&text);
    load_elf(&out).expect("the image loads")
}

/// Every family at `2^16`, but `ADD_SUB_LUI_AUIPC` at `height`.
fn add_sub_at(height: u32) -> ProgramParams {
    let mut params = common::smallest();
    params.heights[FAM as usize] = height;
    params
}

/// Each word form is refused at the compact height, naming its pc and word;
/// in a program of all three, the lowest. One menu step up, and at `2^20`,
/// the same program decodes, its word forms live rows of the table. A
/// program without one decodes at the compact height.
#[test]
fn a_word_form_at_the_compact_height_is_refused_naming_the_lowest_pc() {
    assert_eq!(family::ADD_SUB_COMPACT_HEIGHT, 1 << 16);
    let compact = add_sub_at(family::ADD_SUB_COMPACT_HEIGHT);
    let forms = [addiw(2, 1, -1), addw(3, 1, 2), subw(4, 3, 1)];
    for word in forms {
        let alone = image(&[addi(1, 0, 1), word, ECALL]);
        assert_eq!(
            decode_program(&alone, &compact).unwrap_err(),
            ProgramError::CompactWordForm { pc: 0x1_0004, word },
            "{word:#010x}"
        );
    }
    let all = image(&[addi(1, 0, 1), forms[0], forms[1], forms[2], ECALL]);
    assert_eq!(
        decode_program(&all, &compact).unwrap_err(),
        ProgramError::CompactWordForm {
            pc: 0x1_0004,
            word: forms[0]
        }
    );
    for height in [1 << 18, 1 << 20] {
        let (tables, config) = decode_program(&all, &add_sub_at(height))
            .unwrap_or_else(|e| panic!("at {height}: {e}"));
        assert_eq!(config.height(FAM), Some(height));
        let table = tables.family(FAM).expect("the family's table");
        for pc in [0x1_0004u32, 0x1_0008, 0x1_000c] {
            assert!(table.is_live(pc as usize / 2), "{pc:#x} at {height}");
        }
    }
    let plain = image(&[addi(1, 0, 1), addi(2, 1, -1), ECALL]);
    assert!(decode_program(&plain, &compact).is_ok());
}

/// A compressed word form is refused as its expansion, which the loader's
/// slot holds: `c.addiw` is an `addiw`, `c.subw` a `subw`, `c.addw` an
/// `addw`.
#[test]
fn a_compressed_word_form_is_refused_as_its_expansion() {
    let compact = add_sub_at(family::ADD_SUB_COMPACT_HEIGHT);
    for (half, expansion) in [
        (C_ADDIW, addiw(15, 15, -1)),
        (C_SUBW, subw(14, 14, 15)),
        (C_ADDW, addw(14, 14, 15)),
    ] {
        let pair = half | (C_NOP << 16);
        let image = image(&[addi(1, 0, 1), pair, ECALL]);
        assert_eq!(
            image.slot_at(0x1_0004),
            Some(Slot::Instruction {
                word: expansion,
                compressed: true
            }),
            "{half:#06x}"
        );
        assert_eq!(
            decode_program(&image, &compact).unwrap_err(),
            ProgramError::CompactWordForm {
                pc: 0x1_0004,
                word: expansion
            },
            "{half:#06x}"
        );
        assert!(decode_program(&image, &add_sub_at(1 << 18)).is_ok());
    }
}

/// Only `ADD_SUB_LUI_AUIPC`'s own height decides: the family at its default
/// `2^22` admits a word form whatever the other families' heights, and at
/// `2^16` refuses it whatever theirs.
#[test]
fn only_the_familys_own_height_decides() {
    let image = image(&[addi(1, 0, 1), addw(3, 1, 1), ECALL]);
    let mut params = ProgramParams::defaults();
    assert!(decode_program(&image, &params).is_ok());
    params.heights[FAM as usize] = family::ADD_SUB_COMPACT_HEIGHT;
    assert_eq!(
        decode_program(&image, &params).unwrap_err(),
        ProgramError::CompactWordForm {
            pc: 0x1_0004,
            word: addw(3, 1, 1)
        }
    );
}

/// The refusal says where, what, and why: the pc, the word, the family and
/// its compact height.
#[test]
fn the_refusal_names_its_pc_and_the_compact_height() {
    let text = ProgramError::CompactWordForm {
        pc: 0x1_0004,
        word: 0xfff0_811b,
    }
    .to_string();
    for part in ["pc=0x00010004", "0xfff0811b", "ADD_SUB_LUI_AUIPC", "65536"] {
        assert!(text.contains(part), "{text}");
    }
}
