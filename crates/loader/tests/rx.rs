//! The RX programs' section, `constants::delegation::rx::SECTION`
//! (`docs/spec/rx.md` §3.1): read by name into `ProgramImage::rx`, carried by
//! the wire form, and refused where it is not whole programs of records
//! (`MalformedRx`) or where the image does not declare `RX_RUN`
//! (`UndeclaredRx`).
//!
//! The ELFs are `minimal.elf` with a section header table appended, built
//! here byte by byte: no toolchain emits the malformed ones, and the
//! well-formed ones are the positive control that the builder is right.

mod common;

use constants::delegation::{rx, SECTION as DECLARATIONS};
use constants::{ecall, family};
use loader::{is_rx_record, load_elf, LoaderError, ProgramImage, RxRecord};

const SHT_PROGBITS: u32 = 1;
const SHT_STRTAB: u32 = 3;
const SHT_NOBITS: u32 = 8;
const SHDR: usize = 64;
const P: u64 = field::A64_C5;

/// `minimal.elf` with a section header table: the null section, then each
/// `(name, sh_type, body)` with its body appended to the file, then the
/// section-name string table, which `e_shstrndx` names.
fn with_sections(sections: &[(&str, u32, &[u8])]) -> Vec<u8> {
    let mut elf = common::bytes("minimal.elf");
    let mut names = vec![0u8];
    let mut placed = Vec::new();
    for (name, kind, body) in sections {
        let name_at = names.len() as u32;
        names.extend_from_slice(name.as_bytes());
        names.push(0);
        placed.push((name_at, *kind, elf.len() as u64, body.len() as u64));
        elf.extend_from_slice(body);
    }
    let strtab_name = names.len() as u32;
    names.extend_from_slice(b".shstrtab\0");
    placed.push((
        strtab_name,
        SHT_STRTAB,
        elf.len() as u64,
        names.len() as u64,
    ));
    elf.extend_from_slice(&names);
    while !elf.len().is_multiple_of(8) {
        elf.push(0);
    }

    let shoff = elf.len() as u64;
    elf.extend_from_slice(&[0u8; SHDR]);
    for (name, kind, offset, size) in &placed {
        let mut header = Vec::with_capacity(SHDR);
        header.extend_from_slice(&name.to_le_bytes()); // sh_name
        header.extend_from_slice(&kind.to_le_bytes()); // sh_type
        header.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
        header.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
        header.extend_from_slice(&offset.to_le_bytes()); // sh_offset
        header.extend_from_slice(&size.to_le_bytes()); // sh_size
        header.extend_from_slice(&0u32.to_le_bytes()); // sh_link
        header.extend_from_slice(&0u32.to_le_bytes()); // sh_info
        header.extend_from_slice(&1u64.to_le_bytes()); // sh_addralign
        header.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
        assert_eq!(header.len(), SHDR);
        elf.extend_from_slice(&header);
    }
    let shnum = placed.len() as u16 + 1;
    elf[0x28..0x30].copy_from_slice(&shoff.to_le_bytes()); // e_shoff
    elf[0x3a..0x3c].copy_from_slice(&(SHDR as u16).to_le_bytes()); // e_shentsize
    elf[0x3c..0x3e].copy_from_slice(&shnum.to_le_bytes()); // e_shnum
    elf[0x3e..0x40].copy_from_slice(&(shnum - 1).to_le_bytes()); // e_shstrndx
    elf
}

/// Overwrite section `index`'s `sh_size` in an ELF [`with_sections`] built.
fn set_size(elf: &mut [u8], index: usize, size: u64) {
    let shoff = u64::from_le_bytes(elf[0x28..0x30].try_into().unwrap()) as usize;
    let at = shoff + SHDR * index + 32;
    elf[at..at + 8].copy_from_slice(&size.to_le_bytes());
}

/// The section's bytes: a `u32` count, then each program's `u32` count and
/// its records, every value little-endian.
fn section(programs: &[&[RxRecord]]) -> Vec<u8> {
    let mut out = (programs.len() as u32).to_le_bytes().to_vec();
    for program in programs {
        out.extend_from_slice(&(program.len() as u32).to_le_bytes());
        for record in *program {
            for v in record {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
    }
    out
}

/// The declarations' section declaring `numbers`.
fn declaring(numbers: &[u32]) -> Vec<u8> {
    numbers.iter().flat_map(|n| n.to_le_bytes()).collect()
}

/// An ELF declaring `numbers` and holding the RX section `body`, whose type
/// is `kind`.
fn elf(numbers: &[u32], kind: u32, body: &[u8]) -> Vec<u8> {
    with_sections(&[
        (DECLARATIONS, SHT_PROGBITS, &declaring(numbers)),
        (rx::SECTION, kind, body),
    ])
}

/// One record of each family, every field set and canonical; the loader
/// reads records, and whether one is its family's form is derivation's.
const IO: RxRecord = [family::RX_IO as u64, 0x21, 0x400, 8, 512, 9, P - 1];
const ARITH: RxRecord = [family::RX_ARITH as u64, 1, 0, 0, 0, P - 1, 5];
const CHAL: RxRecord = [family::RX_CHAL as u64, 0b111_1111_0011, 1024, 7, 128, 0, 0];

/// A section of three programs, one empty, round trips: through `load_elf`
/// into `image.rx`, program boundaries kept, and through the wire form.
#[test]
fn the_section_reads_into_the_image_and_through_the_wire_form() {
    let programs: [&[RxRecord]; 3] = [&[IO, ARITH, CHAL], &[], &[CHAL, ARITH]];
    let image = load_elf(&elf(&[ecall::RX_RUN], SHT_PROGBITS, &section(&programs)))
        .expect("a declared section of whole programs loads");
    assert_eq!(
        image.rx,
        programs.iter().map(|p| p.to_vec()).collect::<Vec<_>>()
    );
    assert_eq!(image.delegations, vec![ecall::RX_RUN]);
    // The rest of the image is minimal.elf's: the sections add nothing else.
    let minimal = load_elf(&common::bytes("minimal.elf")).expect("minimal.elf loads");
    assert_eq!(
        (image.entry, &image.segments, image.slot_base, &image.slots),
        (
            minimal.entry,
            &minimal.segments,
            minimal.slot_base,
            &minimal.slots
        )
    );
    assert!(minimal.rx.is_empty(), "an ELF without the section has none");

    let wire = common::to_postcard(&image);
    let back: ProgramImage = postcard::from_bytes(&wire).expect("the wire form parses");
    assert_eq!(back, image);
    assert_eq!(common::to_postcard(&back), wire, "re-serialization moved");
}

/// `RX_RUN` declared and no section: no programs, so empty program tables,
/// and not a refusal (`docs/spec/rx.md` §3.1).
#[test]
fn rx_run_without_the_section_has_no_programs() {
    let image = load_elf(&with_sections(&[(
        DECLARATIONS,
        SHT_PROGBITS,
        &declaring(&[ecall::RX_RUN]),
    )]))
    .expect("a declaration alone loads");
    assert_eq!(image.delegations, vec![ecall::RX_RUN]);
    assert!(image.rx.is_empty());

    // A section of no programs is a section: declared, it loads empty.
    let empty = load_elf(&elf(&[ecall::RX_RUN], SHT_PROGBITS, &section(&[])))
        .expect("a declared empty section loads");
    assert!(empty.rx.is_empty());
}

/// Every way a section fails to be whole programs of records is
/// `MalformedRx`, `RX_RUN` declared so that nothing else refuses first.
#[test]
fn a_section_that_is_not_whole_programs_of_records_is_malformed() {
    let good = section(&[&[IO, ARITH], &[CHAL]]);
    let mut cases: Vec<(String, Vec<u8>)> = vec![
        (
            "a NOBITS section".into(),
            elf(&[ecall::RX_RUN], SHT_NOBITS, &good),
        ),
        (
            "an empty body, no count".into(),
            elf(&[ecall::RX_RUN], SHT_PROGBITS, &[]),
        ),
        (
            "a count cut short".into(),
            elf(&[ecall::RX_RUN], SHT_PROGBITS, &[1, 0]),
        ),
    ];
    // Every proper prefix of a good body that is not itself whole programs.
    for cut in [4, 6, 8, 8 + 55, good.len() - 1] {
        cases.push((
            format!("the body cut at {cut} of {}", good.len()),
            elf(&[ecall::RX_RUN], SHT_PROGBITS, &good[..cut]),
        ));
    }
    let mut trailing = good.clone();
    trailing.push(0);
    cases.push((
        "a byte after the last program".into(),
        elf(&[ecall::RX_RUN], SHT_PROGBITS, &trailing),
    ));
    let mut more = good.clone();
    more[0] = 3;
    cases.push((
        "a program count above the programs".into(),
        elf(&[ecall::RX_RUN], SHT_PROGBITS, &more),
    ));
    let mut huge = good.clone();
    huge[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
    cases.push((
        "a record count no body could hold".into(),
        elf(&[ecall::RX_RUN], SHT_PROGBITS, &huge),
    ));
    // Records that are not a record: no RX family, a field at or above p, an
    // RX_CHAL record's seventh value set.
    for f in [
        0,
        family::MPT_ROUNDS,
        family::RX_ROUNDS,
        family::RX_ROUNDS + 1,
    ] {
        let mut record = ARITH;
        record[0] = f as u64;
        cases.push((
            format!("a record of family {f}"),
            elf(&[ecall::RX_RUN], SHT_PROGBITS, &section(&[&[IO, record]])),
        ));
    }
    for (name, base) in [("RX_IO", IO), ("RX_ARITH", ARITH), ("RX_CHAL", CHAL)] {
        for k in 1..rx::RECORD {
            for v in [P, u64::MAX] {
                let mut record = base;
                record[k] = v;
                cases.push((
                    format!("an {name} record's field {k} at {v:#x}"),
                    elf(&[ecall::RX_RUN], SHT_PROGBITS, &section(&[&[record]])),
                ));
            }
        }
    }
    let mut seventh = CHAL;
    seventh[rx::RECORD - 1] = 1;
    cases.push((
        "an RX_CHAL record's seventh value".into(),
        elf(&[ecall::RX_RUN], SHT_PROGBITS, &section(&[&[seventh]])),
    ));
    // A section header whose bytes run past the file.
    let mut past = elf(&[ecall::RX_RUN], SHT_PROGBITS, &good);
    set_size(&mut past, 2, 1 << 40);
    cases.push(("a section past the end of the file".into(), past));

    for (what, bytes) in cases {
        assert_eq!(
            load_elf(&bytes),
            Err(LoaderError::MalformedRx),
            "{what} was not refused as MalformedRx"
        );
    }
    // The positive control: the good body, declared, loads.
    assert!(load_elf(&elf(&[ecall::RX_RUN], SHT_PROGBITS, &good)).is_ok());
}

/// Programs without `RX_RUN` declared are `UndeclaredRx`, a section of no
/// programs included: the section itself is the claim.
#[test]
fn programs_without_rx_run_declared_are_refused() {
    let good = section(&[&[IO, ARITH, CHAL]]);
    for (what, bytes) in [
        (
            "no declarations",
            with_sections(&[(rx::SECTION, SHT_PROGBITS, &good)]),
        ),
        (
            "other declarations",
            elf(&[ecall::POSEIDON2, ecall::MPT_ROOT], SHT_PROGBITS, &good),
        ),
        (
            "an empty section",
            elf(&[ecall::POSEIDON2], SHT_PROGBITS, &section(&[])),
        ),
    ] {
        assert_eq!(
            load_elf(&bytes),
            Err(LoaderError::UndeclaredRx),
            "{what} was not refused as UndeclaredRx"
        );
    }
    assert!(load_elf(&elf(
        &[ecall::POSEIDON2, ecall::RX_RUN],
        SHT_PROGBITS,
        &good
    ))
    .is_ok());
}

/// The wire form's reader re-checks what `load_elf` establishes of the
/// programs: every record one the section may hold, and `RX_RUN` declared
/// where a program is.
#[test]
fn the_wire_reader_rechecks_the_programs() {
    let image = load_elf(&elf(
        &[ecall::RX_RUN],
        SHT_PROGBITS,
        &section(&[&[IO, ARITH, CHAL]]),
    ))
    .expect("a declared section loads");
    let reads = |image: &ProgramImage| {
        postcard::from_bytes::<ProgramImage>(&common::to_postcard(image)).is_ok()
    };
    assert!(reads(&image), "the positive control");

    let mut undeclared = image.clone();
    undeclared.delegations.clear();
    assert!(!reads(&undeclared), "programs without RX_RUN were read");

    let mut foreign = image.clone();
    foreign.rx[0][1][0] = family::RX_ROUNDS as u64;
    assert!(!reads(&foreign), "an RX_ROUNDS record was read");

    let mut wide = image.clone();
    wide.rx[0][0][3] = P;
    assert!(!reads(&wide), "a field at p was read");

    let mut seventh = image.clone();
    seventh.rx[0][2][rx::RECORD - 1] = 1;
    assert!(
        !reads(&seventh),
        "an RX_CHAL record's seventh value was read"
    );

    // No program at all needs no declaration.
    let mut none = image;
    none.rx.clear();
    none.delegations.clear();
    assert!(reads(&none));
}

/// `is_rx_record` over the boundaries: the three families and no other,
/// every field below `p`, `RX_CHAL`'s seventh value 0.
#[test]
fn a_record_is_one_of_three_families_with_canonical_fields() {
    for f in 0..64u64 {
        let mut record = [0u64; rx::RECORD];
        record[0] = f;
        let rx_family = [family::RX_IO, family::RX_ARITH, family::RX_CHAL].contains(&(f as u32));
        assert_eq!(is_rx_record(&record), rx_family, "family {f}");
    }
    for base in [IO, ARITH, CHAL] {
        assert!(is_rx_record(&base));
        for k in 1..rx::RECORD {
            let mut record = base;
            record[k] = P - 1;
            let chal_seventh = base == CHAL && k == rx::RECORD - 1;
            assert_eq!(
                is_rx_record(&record),
                !chal_seventh,
                "{base:?} field {k} at p - 1"
            );
            record[k] = P;
            assert!(!is_rx_record(&record), "{base:?} field {k} at p");
        }
    }
}
