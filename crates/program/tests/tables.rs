//! The decoded tables: padding, the fall-through pc, the table length, the
//! field masks and the extra-mask encoding.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use constants::{extra_mask, family, guest_memory};
use field::Fp;
use loader::{Segment, Slot};
use poly::PolyBacking;
use program::{
    decode_program, family_name, field_mask, image_init_column, row_kind, FamilyId, ProgramError,
    ProgramParams, RowField, FAMILIES, ROW_FIELDS,
};

/// The one committed guest with no compressed instruction. `guests/shards`
/// assembles under `.option norvc` throughout — a shard-cut demo wants
/// uniform four-byte instructions so its pc arithmetic is obvious — so it has
/// no RVC code to interleave and no `pc + 2` fall-through. Every other guest
/// has both, and the exception is held *exact* below rather than skipped: the
/// counts it is missing must be zero, not merely unchecked.
const NO_RVC: &str = "shards";

/// A scan of every exported column of every table proves that
/// every row that is not one of the family's live instructions is
/// `MINUS_ONE` in every field, and that no live row is the padding row — or
/// all zeros.
///
/// Exported columns, not the stored ones: the committed polynomial is what the
/// sentinel rule is about. The mid-instruction and not-code slots of the
/// RVC-dense guest get their own count, so the check is not satisfied by a
/// corpus that happened to have none.
#[test]
fn every_row_that_is_not_live_is_padding_in_every_field() {
    for name in common::GUESTS {
        let image = common::guest(name);
        let (tables, _) = decode_program(&image, &common::fitting(&image)).unwrap();
        for table in &tables.families {
            let columns: Vec<_> = (0..table.columns.len())
                .map(|c| table.column_poly(c))
                .collect();
            let padding = vec![Fp::MINUS_ONE; columns.len()];
            for row in 0..table.height as usize {
                let values: Vec<Fp> = columns.iter().map(|p| p.get_base(row)).collect();
                if table.is_live(row) {
                    // The export is the stored column, cell for cell.
                    for (c, v) in values.iter().enumerate() {
                        assert_eq!(
                            *v,
                            Fp::from_u64(table.get(c, row).unwrap() as u64),
                            "{name}: exported {} column {c} differs from the stored value",
                            family_name(table.family)
                        );
                    }
                    assert!(
                        values.iter().all(|v| *v != Fp::MINUS_ONE),
                        "{name}: a live {} row holds the sentinel",
                        family_name(table.family)
                    );
                    assert!(
                        values.iter().any(|v| *v != Fp::ZERO),
                        "{name}: a live {} row is all zeros",
                        family_name(table.family)
                    );
                } else {
                    assert_eq!(
                        values,
                        padding,
                        "{name}: {} row {row} is not live and not padding",
                        family_name(table.family)
                    );
                }
            }
        }

        // The slots that are padding for a reason: the second halfword of a
        // 32-bit instruction, and anything that is not code.
        let (mut mid, mut non, mut interleaved) = (0usize, 0usize, 0usize);
        for (i, slot) in image.slots.iter().enumerate() {
            let row = (image.slot_base / 2) as usize + i;
            match slot {
                Slot::MidInstruction => {
                    mid += 1;
                    // Directly followed by a two-byte instruction: RVC-expanded
                    // code, where the halfword grid is dense.
                    if let Some(Slot::Instruction {
                        compressed: true, ..
                    }) = image.slots.get(i + 1)
                    {
                        interleaved += 1;
                    }
                }
                Slot::NonInstruction => non += 1,
                Slot::Instruction { .. } => continue,
            }
            for table in &tables.families {
                assert!(!table.is_live(row), "{name}: row {row} is not code");
            }
        }
        println!("{name}: {mid} mid-instruction slots, {interleaved} of them before RVC code, {non} not code");
        assert!(mid > 0, "{name}: no 32-bit instruction at all");
        if name == NO_RVC {
            assert_eq!(
                interleaved, 0,
                "{NO_RVC} is `.option norvc` throughout: it has no RVC code"
            );
        } else {
            assert!(
                interleaved > 0,
                "{name}: no mid-instruction slot inside RVC code"
            );
        }
        if name == "amm" {
            assert!(non > 0, "amm carries a c.unimp, which is not code");
        }
    }
}

/// Every live row's `next_pc` is `pc + 2` or `pc + 4`, as the
/// loader's halfword map says the instruction's length is.
#[test]
fn next_pc_is_the_fall_through_the_encoding_implies() {
    for name in common::GUESTS {
        let image = common::guest(name);
        let (tables, _) = decode_program(&image, &common::fitting(&image)).unwrap();
        let (mut two, mut four) = (0usize, 0usize);
        for table in tables.families.iter().filter(|t| !t.columns.is_empty()) {
            assert_eq!(table.columns[0].0, RowField::Pc);
            assert_eq!(table.columns[1].0, RowField::NextPc);
            for row in (0..table.height as usize).filter(|r| table.is_live(*r)) {
                let pc = table.get(0, row).unwrap();
                let next = table.get(1, row).unwrap();
                let Some(Slot::Instruction { compressed, .. }) = image.slot_at(pc) else {
                    panic!("{name}: a live row at {pc:#010x} that is not an instruction");
                };
                let want = pc + if compressed { 2 } else { 4 };
                assert_eq!(next, want, "{name}: next_pc at {pc:#010x}");
                if compressed {
                    two += 1;
                } else {
                    four += 1;
                }
            }
        }
        assert!(four > 0, "{name}: no four-byte instruction");
        if name == NO_RVC {
            assert_eq!(
                two, 0,
                "{NO_RVC} is `.option norvc` throughout: nothing falls through by 2"
            );
        } else {
            assert!(two > 0, "{name}: both lengths are exercised");
        }
    }
}

/// Every table is exactly its family's `VmConfig` height, an
/// even variable count, and exports at that length.
///
/// `fib` carries execution families and every window one, whose tables are
/// empty — but each is still exactly its height, liveness bitset and all.
#[test]
fn every_table_is_exactly_its_config_height() {
    for name in ["fib"] {
        let image = common::guest(name);
        let (tables, config) = decode_program(&image, &ProgramParams::defaults()).unwrap();
        assert_eq!(tables.families.len(), config.families.len());
        for (table, (family, height)) in tables.families.iter().zip(&config.families) {
            assert_eq!((table.family, table.height), (*family, *height));
            assert_eq!(*height, family::DEFAULT_HEIGHTS[*family as usize]);
            let live_len = match &table.live {
                PolyBacking::U1(_, n) => *n,
                other => panic!("liveness is a bitset, not {other:?}"),
            };
            assert_eq!(live_len, *height as usize);
            for (_, backing) in &table.columns {
                let len = match backing {
                    PolyBacking::U1(_, n) => *n,
                    PolyBacking::U8(v) => v.len(),
                    PolyBacking::U16(v) => v.len(),
                    PolyBacking::U32(v) => v.len(),
                    PolyBacking::Fp(_) | PolyBacking::Fp2(_) => {
                        panic!("a stored column is an integer column")
                    }
                };
                assert_eq!(len, *height as usize);
            }
        }
        // The widest execution table, at 2^22.
        let alu = tables.family(family::ADD_SUB_LUI_AUIPC).unwrap();
        assert_eq!(alu.height, 1 << 22, "{name}");
        if name == "fib" {
            // One export at the full default height, to see the length and
            // the variable count directly. 2^22 rows of Fp is 128 MiB, so it
            // is done once and not per guest.
            let exported = alu.column_poly(0);
            assert_eq!(exported.len(), 1 << 22);
            assert_eq!(exported.num_vars(), 22);
        }
    }
}

/// The table must be strictly taller than the row after its
/// last live row, or derivation fails loudly naming the pc.
#[test]
fn a_table_that_cannot_hold_its_program_fails_loudly() {
    let addi = 0x0000_0013;
    // Row 65534 at pc 0x1fffc: one padding row above it in a 2^16 table.
    let fits = common::image_of(0x1_fffc, &[addi]);
    assert!(decode_program(&fits, &common::smallest()).is_ok());
    // Row 65535: no row above it.
    let full = common::image_of(0x1_fffe, &[addi]);
    assert_eq!(
        decode_program(&full, &common::smallest()).unwrap_err(),
        ProgramError::TableTooShort {
            family: family::ADD_SUB_LUI_AUIPC,
            pc: 0x1_fffe,
            height: 1 << 16,
        }
    );
    // The same program is fine one menu step up.
    let mut taller = common::smallest();
    taller.heights[family::ADD_SUB_LUI_AUIPC as usize] = 1 << 18;
    assert!(decode_program(&full, &taller).is_ok());

    // Two instructions: the last live row decides, not the first.
    let two = common::image_of(0x1_fffa, &[addi, addi]);
    assert_eq!(
        decode_program(&two, &common::smallest()).unwrap_err(),
        ProgramError::TableTooShort {
            family: family::ADD_SUB_LUI_AUIPC,
            pc: 0x1_fffe,
            height: 1 << 16,
        }
    );
}

/// A family's table bounds only that family's instructions: code above a
/// shorter table's height is padding there, not an error and not a panic.
/// With the two init families at 2^20 rows, and atomics held to 2^16, every row
/// above a table's height reads as not live. Atomics is given that height
/// explicitly, its default being `2^20`, the timestamp channel's floor: the
/// mechanism is the height's, not the default's.
#[test]
fn code_above_a_shorter_familys_table_is_padding_there() {
    let addi = 0x0000_0013;
    // pc 0x200000 is row 2^20: above both init families' whole tables.
    let mut params = ProgramParams::defaults();
    params.heights[family::INIT_TEARDOWN as usize] = 1 << 20;
    params.heights[family::ZERO_WINDOWS as usize] = 1 << 20;
    params.heights[family::ADVICE_WINDOWS as usize] = 1 << 20;
    let high = common::image_of(0x20_0000, &[addi]);
    let (tables, _) = decode_program(&high, &params).unwrap();
    for init in [family::INIT_TEARDOWN, family::ZERO_WINDOWS] {
        assert!(!tables.family(init).unwrap().is_live(1 << 20));
    }

    // An atomic low in memory and ordinary code above the atomics table.
    params.heights[family::ATOMICS as usize] = 1 << 16;
    let amoadd = 0x00b1_262f;
    let mut image = common::image_of(0x1_0000, &[amoadd]);
    let far = 0x2_0000u32;
    image.segments[0]
        .bytes
        .resize((far + 4 - 0x1_0000) as usize, 0);
    image.segments[0].bytes[(far - 0x1_0000) as usize..].copy_from_slice(&addi.to_le_bytes());
    image.segments[0].mem_len = image.segments[0].bytes.len() as u32;
    image
        .slots
        .resize(((far - 0x1_0000) / 2) as usize, Slot::NonInstruction);
    image.slots.push(Slot::Instruction {
        word: addi,
        compressed: false,
    });
    image.slots.push(Slot::MidInstruction);
    let (tables, config) = decode_program(&image, &params).unwrap();
    assert_eq!(config.height(family::ATOMICS), Some(1 << 16));
    let atomics = tables.family(family::ATOMICS).unwrap();
    assert!(!atomics.is_live((far / 2) as usize));
    assert_eq!(atomics.get(0, (far / 2) as usize), None);
}

/// `bytecode_size_words` is an explicit input, and a program
/// above it fails loudly. The span ends at the last file-backed byte: fib's
/// heap-and-stack reservation, a zero tail, lies above it and counts for
/// nothing.
#[test]
fn a_program_above_bytecode_size_words_fails_loudly() {
    let image = common::guest("fib");
    let end = image
        .segments
        .iter()
        .filter(|s| !s.bytes.is_empty())
        .map(|s| s.vaddr as u64 + s.bytes.len() as u64)
        .max()
        .unwrap();
    assert!(
        image
            .segments
            .iter()
            .any(|s| s.vaddr as u64 + s.mem_len as u64 > end),
        "fib's reservation lies above its file bytes"
    );
    let words = (end - guest_memory::RAM_ORIGIN as u64).div_ceil(4);

    let mut params = ProgramParams::defaults();
    params.bytecode_size_words = words as u32;
    let (_, config) = decode_program(&image, &params).expect("exactly at the ceiling");
    assert_eq!(
        config.bytecode_size_words, words as u32,
        "and it is recorded"
    );

    params.bytecode_size_words = words as u32 - 1;
    assert_eq!(
        decode_program(&image, &params).unwrap_err(),
        ProgramError::ProgramTooLarge {
            words,
            bytecode_size_words: words as u32 - 1,
        }
    );
}

/// `docs/spec/memory.md` §3.4: every file-backed byte lies in RAM window 0,
/// `[0, 4h)` with `h` the init families' height. At `h = 2^16` a last
/// file-backed byte at `4h - 1` is accepted and one at `4h` refused, while a
/// segment without file bytes far above counts for nothing.
#[test]
fn file_bytes_past_the_image_window_are_refused() {
    let with_data_ending_at = |last: u32| {
        let mut image = common::image_of(0x1_0000, &[0x0000_0013]);
        image.segments.push(Segment {
            vaddr: last - 3,
            mem_len: 4,
            bytes: vec![0xa5; 4],
        });
        image.segments.push(Segment {
            vaddr: 0x4000_0000,
            mem_len: 0x1000_0000,
            bytes: Vec::new(),
        });
        image
    };
    let params = common::smallest();
    assert!(decode_program(&with_data_ending_at(0x3_ffff), &params).is_ok());
    assert_eq!(
        decode_program(&with_data_ending_at(0x4_0000), &params).unwrap_err(),
        ProgramError::ImageOutsideWindow {
            end: 0x4_0001,
            height: 1 << 16,
        }
    );
    // One menu step up, window 0 holds the same bytes.
    let mut taller = params;
    taller.heights[family::INIT_TEARDOWN as usize] = 1 << 18;
    taller.heights[family::ZERO_WINDOWS as usize] = 1 << 18;
    taller.heights[family::ADVICE_WINDOWS as usize] = 1 << 18;
    assert!(decode_program(&with_data_ending_at(0x4_0000), &taller).is_ok());
}

/// `docs/spec/memory.md` §3.4: the image column of every committed guest, at
/// the height its code fits. Row `y` is `initial_word(4y)`; every file-backed
/// byte sits in its row at its shift, read from the segments directly; and
/// the rows below `RAM_ORIGIN` are 0.
#[test]
fn the_image_column_is_window_zero_word_by_word() {
    for name in common::GUESTS {
        let image = common::guest(name);
        let height = common::fitting(&image).heights[family::INIT_TEARDOWN as usize];
        let column = image_init_column(&image, height);
        let PolyBacking::U32(rows) = column.backing() else {
            panic!("{name}: the image column is U32-backed");
        };
        assert_eq!(rows.len(), height as usize, "{name}");
        for (y, row) in rows.iter().enumerate() {
            assert_eq!(*row, image.initial_word(4 * y as u32), "{name}: row {y}");
        }
        for s in &image.segments {
            for (i, byte) in s.bytes.iter().enumerate() {
                let a = s.vaddr as usize + i;
                assert_eq!(
                    (rows[a / 4] >> (8 * (a % 4))) as u8,
                    *byte,
                    "{name}: byte {a:#x}"
                );
            }
        }
        let below = (guest_memory::RAM_ORIGIN / 4) as usize;
        assert!(
            rows[..below].iter().all(|r| *r == 0),
            "{name}: a row below RAM_ORIGIN"
        );
    }
}

#[test]
fn parameters_off_the_menu_and_unknown_versions_are_refused() {
    let image = common::guest("fib");
    // Every family's height is checked, including the ones fib does not use
    // and the window families, which claim nothing. The two public value
    // families are the exception: derivation writes their height rather than
    // reading it, so there is nothing for a caller to get wrong
    // (`docs/spec/public-values.md` §2).
    for family in FAMILIES {
        if matches!(family, family::PUBLIC_INPUT | family::PUBLIC_OUTPUT) {
            continue;
        }
        for height in [0, 1, 1 << 17, 1 << 24, u32::MAX] {
            let mut params = ProgramParams::defaults();
            params.heights[family as usize] = height;
            assert_eq!(
                decode_program(&image, &params).unwrap_err(),
                ProgramError::HeightNotOnMenu { family, height }
            );
        }
    }
    let mut params = ProgramParams::defaults();
    params.code_version = family::CODE_VERSION + 1;
    assert!(matches!(
        decode_program(&image, &params),
        Err(ProgramError::UnsupportedCodeVersion { .. })
    ));
}

/// The fields each instruction family has to bind, read off its
/// instructions' formats. Every instruction has a `pc`, a `next_pc` and an
/// extra-mask bit that names its mnemonic, and each family has instructions
/// that read `rs1` and `rs2` and write `rd`. Mul/div and the atomics are
/// R-type, so neither has an immediate; every other instruction family has a
/// form that does. `funct3` is not needed: the extra mask is one-hot per
/// mnemonic, which leaves it nothing to say. Bit `k` is `ROW_FIELDS[k]`, as in
/// `field_mask`.
///
/// Minimums, not exact masks. A family that stops binding a field its
/// instructions use is unsound in a way no honest proof shows, and that is the
/// one thing that fails here. A new field or a new family edits nothing: the
/// window and delegation families have no decoded table, and this list is not
/// held to `FAMILIES`.
#[test]
fn each_instruction_family_binds_the_fields_its_instructions_use() {
    for (family, uses) in [
        (family::ADD_SUB_LUI_AUIPC, 0b1011_1111),
        (family::JUMP_BRANCH_SLT, 0b1011_1111),
        (family::BITWISE, 0b1011_1111),
        (family::MUL_DIV, 0b1011_1111),
        (family::MEM_WORD, 0b1011_1111),
        (family::MEM_SUBWORD, 0b1011_1111),
        (family::ATOMICS, 0b1001_1111),
    ] {
        let missing = uses & !field_mask(family);
        let dropped: Vec<RowField> = ROW_FIELDS
            .into_iter()
            .enumerate()
            .filter(|&(k, _)| missing & (1 << k) != 0)
            .map(|(_, field)| field)
            .collect();
        assert!(
            dropped.is_empty(),
            "{} does not bind {dropped:?}, which its instructions use",
            family_name(family)
        );
    }
}

/// The extra mask over every RV64IMA mnemonic: each live row's mask is
/// one-hot beside the immediate's sign, the bit is the one `constants::extra_mask` names, `(family, mask,
/// system code)` names exactly one mnemonic, and each family's bits are dense
/// from 0.
#[test]
fn every_row_kind_is_one_hot_and_names_exactly_one_mnemonic() {
    let image = loader::load_elf(&common::isa_vector("isa_corpus.elf")).unwrap();
    let (tables, _) = decode_program(&image, &common::smallest_for(&image)).unwrap();

    let mut kinds: BTreeMap<(FamilyId, u32, Option<u32>), &'static str> = BTreeMap::new();
    let mut bits: BTreeMap<FamilyId, BTreeSet<u32>> = BTreeMap::new();
    for (pc, word, _) in common::instructions(&image) {
        let instr = isa::decode(word).unwrap();
        let (family, bit) = row_kind(&instr);
        let table = tables.family(family).unwrap();
        let column = |field| table.columns.iter().position(|(f, _)| *f == field).unwrap();
        let row = (pc / 2) as usize;
        let mask = table.get(column(RowField::ExtraMask), row).unwrap();
        let negative = instr.fields().imm.is_some_and(|imm| imm < 0);
        assert_eq!(
            mask,
            1 << bit | u32::from(negative) << extra_mask::IMM_NEGATIVE,
            "{pc:#010x}: the mask is the one-hot kind bit and the immediate's sign"
        );
        let mask = mask & !(1 << extra_mask::IMM_NEGATIVE);

        let system = (family == family::ADD_SUB_LUI_AUIPC
            && bit == extra_mask::add_sub_lui_auipc::SYSTEM)
            .then(|| table.get(column(RowField::Imm), row).unwrap());
        let mnemonic = instr.mnemonic();
        // The assignment, written out rather than read from `row_kind`.
        let (_, want_family, want_bit, want_code) = *KINDS
            .iter()
            .find(|k| k.0 == mnemonic)
            .unwrap_or_else(|| panic!("{mnemonic} is not in KINDS"));
        assert_eq!(
            (family, bit, system),
            (want_family, want_bit, want_code),
            "{mnemonic}: family, bit or system code"
        );
        if let Some(other) = kinds.insert((family, mask, system), mnemonic) {
            assert_eq!(other, mnemonic, "two mnemonics share one row kind");
        }
        bits.entry(family).or_default().insert(bit);
    }
    assert_eq!(kinds.len(), 87, "one row kind per RV64IMA mnemonic");
    let widths: BTreeMap<FamilyId, usize> = [
        (family::ADD_SUB_LUI_AUIPC, 9),
        (family::JUMP_BRANCH_SLT, 12),
        (family::BITWISE, 6),
        (family::MUL_DIV, 25),
        (family::MEM_WORD, 5),
        (family::MEM_SUBWORD, 6),
        (family::ATOMICS, 22),
    ]
    .into_iter()
    .collect();
    for (family, used) in bits {
        let dense: BTreeSet<u32> = (0..widths[&family] as u32).collect();
        assert_eq!(
            used,
            dense,
            "{}: bits are dense from 0",
            family_name(family)
        );
    }
}

/// The row kinds, as `docs/spec/program.md` §4 and §6 tabulate them:
/// `(mnemonic, family, extra-mask bit, system code)`. Numbers, not constant
/// names, so a renumbered constant fails here too.
const KINDS: [(&str, FamilyId, u32, Option<u32>); 87] = [
    ("ecall", 0, 0, Some(0)),
    ("ebreak", 0, 0, Some(1)),
    ("fence", 0, 0, Some(2)),
    ("addi", 0, 1, None),
    ("auipc", 0, 2, None),
    ("add", 0, 3, None),
    ("sub", 0, 4, None),
    ("lui", 0, 5, None),
    ("addiw", 0, 6, None),
    ("addw", 0, 7, None),
    ("subw", 0, 8, None),
    ("slti", 1, 0, None),
    ("sltiu", 1, 1, None),
    ("slt", 1, 2, None),
    ("sltu", 1, 3, None),
    ("beq", 1, 4, None),
    ("bne", 1, 5, None),
    ("blt", 1, 6, None),
    ("bge", 1, 7, None),
    ("bltu", 1, 8, None),
    ("bgeu", 1, 9, None),
    ("jalr", 1, 10, None),
    ("jal", 1, 11, None),
    ("xori", 2, 0, None),
    ("ori", 2, 1, None),
    ("andi", 2, 2, None),
    ("xor", 2, 3, None),
    ("or", 2, 4, None),
    ("and", 2, 5, None),
    ("mul", 3, 0, None),
    ("mulh", 3, 1, None),
    ("mulhsu", 3, 2, None),
    ("mulhu", 3, 3, None),
    ("div", 3, 4, None),
    ("divu", 3, 5, None),
    ("rem", 3, 6, None),
    ("remu", 3, 7, None),
    ("mulw", 3, 8, None),
    ("divw", 3, 9, None),
    ("divuw", 3, 10, None),
    ("remw", 3, 11, None),
    ("remuw", 3, 12, None),
    ("slli", 3, 13, None),
    ("srli", 3, 14, None),
    ("srai", 3, 15, None),
    ("slliw", 3, 16, None),
    ("srliw", 3, 17, None),
    ("sraiw", 3, 18, None),
    ("sll", 3, 19, None),
    ("srl", 3, 20, None),
    ("sra", 3, 21, None),
    ("sllw", 3, 22, None),
    ("srlw", 3, 23, None),
    ("sraw", 3, 24, None),
    ("lw", 4, 0, None),
    ("sw", 4, 1, None),
    ("ld", 4, 2, None),
    ("sd", 4, 3, None),
    ("lwu", 4, 4, None),
    ("lb", 5, 0, None),
    ("lh", 5, 1, None),
    ("lbu", 5, 2, None),
    ("lhu", 5, 3, None),
    ("sb", 5, 4, None),
    ("sh", 5, 5, None),
    ("amoadd.w", 6, 0, None),
    ("amoswap.w", 6, 1, None),
    ("lr.w", 6, 2, None),
    ("sc.w", 6, 3, None),
    ("amoxor.w", 6, 4, None),
    ("amoor.w", 6, 5, None),
    ("amoand.w", 6, 6, None),
    ("amomin.w", 6, 7, None),
    ("amomax.w", 6, 8, None),
    ("amominu.w", 6, 9, None),
    ("amomaxu.w", 6, 10, None),
    ("amoadd.d", 6, 11, None),
    ("amoswap.d", 6, 12, None),
    ("lr.d", 6, 13, None),
    ("sc.d", 6, 14, None),
    ("amoxor.d", 6, 15, None),
    ("amoor.d", 6, 16, None),
    ("amoand.d", 6, 17, None),
    ("amomin.d", 6, 18, None),
    ("amomax.d", 6, 19, None),
    ("amominu.d", 6, 20, None),
    ("amomaxu.d", 6, 21, None),
];

/// `narrowest` at the boundaries of each width, on hand-built programs whose
/// largest immediate is exactly the value under test.
#[test]
fn the_narrowest_backing_is_chosen_at_each_boundary() {
    let variant = |b: &PolyBacking| match b {
        PolyBacking::U1(..) => "u1",
        PolyBacking::U8(_) => "u8",
        PolyBacking::U16(_) => "u16",
        PolyBacking::U32(_) => "u32",
        PolyBacking::Fp(_) => "fp",
        PolyBacking::Fp2(_) => "fp2",
    };
    let imm_of = |words: &[u32]| {
        let image = common::image_of(0x1_0000, words);
        let (tables, _) = decode_program(&image, &common::smallest()).unwrap();
        let alu = tables.family(family::ADD_SUB_LUI_AUIPC).unwrap().clone();
        let imm = alu
            .columns
            .iter()
            .find(|(f, _)| *f == RowField::Imm)
            .unwrap();
        let mask = alu
            .columns
            .iter()
            .find(|(f, _)| *f == RowField::ExtraMask)
            .unwrap();
        (variant(&imm.1), variant(&mask.1))
    };
    let addi = |imm: u32| (imm << 20) | (1 << 7) | 0x13; // addi x1, x0, imm
    let lui = |imm20: u32| (imm20 << 12) | (1 << 7) | 0x37; // lui x1, imm20
    assert_eq!(imm_of(&[0x0000_0073]), ("u1", "u1"), "ecall: imm 0, mask 1");
    assert_eq!(imm_of(&[addi(1)]).0, "u1");
    assert_eq!(imm_of(&[addi(2)]).0, "u8");
    assert_eq!(imm_of(&[addi(255)]), ("u8", "u8"));
    assert_eq!(imm_of(&[addi(256)]).0, "u16");
    assert_eq!(imm_of(&[lui(0xf)]).0, "u16", "0xf000");
    assert_eq!(imm_of(&[lui(0x10)]).0, "u32", "0x10000");
}

/// Each stored column is in the narrowest backing its live values fit, with
/// zero on every row that is not live.
#[test]
fn each_column_is_stored_in_the_narrowest_backing() {
    for name in ["fib", "atomics"] {
        let image = common::guest(name);
        let (tables, _) = decode_program(&image, &common::smallest_for(&image)).unwrap();
        for table in &tables.families {
            for (c, (field, backing)) in table.columns.iter().enumerate() {
                let max = (0..table.height as usize)
                    .filter_map(|r| table.get(c, r))
                    .max()
                    .unwrap();
                let fits = match backing {
                    PolyBacking::U1(..) => max <= 1,
                    PolyBacking::U8(_) => (2..=0xff).contains(&max),
                    PolyBacking::U16(_) => (0x100..=0xffff).contains(&max),
                    PolyBacking::U32(_) => max > 0xffff,
                    PolyBacking::Fp(_) | PolyBacking::Fp2(_) => false,
                };
                assert!(fits, "{name} {field:?}: max {max} in {backing:?}");
            }
        }
    }
}
