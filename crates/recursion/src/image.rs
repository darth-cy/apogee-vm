//! A class's image, `docs/spec/recursion.md` §2.2: the ELF [`image`] emits
//! by hand, which `loader::load_elf` reads as any image, so the identity is
//! a function of the compiler's output alone.
//!
//! ```text
//! .text     RAM_ORIGIN          the driver: K calls of RX_RUN, two instructions a slot, then exit 0
//! .data     FRAMES              K frames of 4 words, the next page; slot 0's START and slot K − 1's
//!                               FINISH set, every other word 0
//! .bss      LEDGER_IN           8 lanes, then LEDGER_OUT, 8 lanes, right after the frames
//! .apogee.delegations           RX_RUN's record; not loaded
//! .apogee.rx                    the table's programs; not loaded
//! ```
//!
//! [`layout`] is where the programs address the frames and the ledger; the
//! table is emitted at it, so the image and its programs agree.

use constants::delegation::rx::{COUNT, DATA, PROG, ZERO};
use constants::ecall;
use constants::guest_memory::{ADVICE_ORIGIN, RAM_ORIGIN};

use crate::class::Class;
use crate::node::Layout;
use crate::table::{names, Table};

/// The segments' alignment: each starts on its own page, as `apogee.ld`'s.
pub const PAGE: u32 = 4096;

/// A frame's bytes: `PROG`, `COUNT`, `DATA`, `ZERO` (`docs/spec/rx.md` §4.1).
pub const FRAME_BYTES: u32 = 16;

/// The driver's instructions for `slots` slots: two to load `FRAMES` and
/// `RX_RUN`, two a slot, three to exit.
pub fn driver_len(slots: u32) -> u32 {
    2 * slots + 5
}

/// Where `class`'s image puts things (`docs/spec/recursion.md` §2.2):
/// `FRAMES` on the page after the driver, `K` frames, then `LEDGER_IN` and
/// `LEDGER_OUT` ([`Layout::after`]).
pub fn layout(class: Class) -> Layout {
    let text = 4 * driver_len(class.slots());
    Layout::after(RAM_ORIGIN + text.next_multiple_of(PAGE), class.slots())
}

/// Slot 0's data pointer: `START` reads the frame list from the advice's
/// second word (`docs/spec/recursion.md` §2.3, §2.4).
pub const START_DATA: u32 = ADVICE_ORIGIN + 4;

/// Slot `K − 1`'s data pointer, fixed in the image: `FINISH` reads `R`, the
/// node blob and the running claim right after the frame list.
pub fn finish_data(class: Class) -> u32 {
    START_DATA + FRAME_BYTES * (class.slots() - 2)
}

/// The image's frames, `K` of 4 words: slot 0's `START` and slot `K − 1`'s
/// `FINISH`, each its program's rpc, its ops and its data pointer; every
/// other word 0, for `START` to write.
pub fn frames(table: &Table) -> Vec<[u32; 4]> {
    let k = table.class.slots() as usize;
    let mut out = vec![[0u32; 4]; k];
    let frame = |name: &str, data: u32| {
        let e = table.get(name).expect("a table holds START and FINISH");
        let mut f = [0u32; 4];
        f[PROG] = u32::try_from(e.rpc).expect("an rpc below 2^32");
        f[COUNT] = e.ops();
        f[DATA] = data;
        f[ZERO] = 0;
        f
    };
    out[0] = frame(names::START, START_DATA);
    out[k - 1] = frame(names::FINISH, finish_data(table.class));
    out
}

// -- the driver ----------------------------------------------------------------

const A0: u32 = 10;
const A7: u32 = 17;

fn addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    assert!((-2048..2048).contains(&imm), "addi's immediate is 12 bits");
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x13
}

fn lui(rd: u32, imm20: u32) -> u32 {
    (imm20 << 12) | (rd << 7) | 0x37
}

const ECALL: u32 = 0x0000_0073;

/// The driver (`docs/spec/recursion.md` §2.2): `a0` the frames, `a7`
/// `RX_RUN`, one `ecall` a slot with `a0` 16 bytes on, then exit 0. `a0` and
/// `a7` survive each call, so a slot costs two instructions.
pub fn driver(frames: u32, slots: u32) -> Vec<u32> {
    // `lui` takes the high part rounded, `addi` the signed low twelve bits.
    let hi = frames.wrapping_add(0x800) >> 12;
    let lo = frames.wrapping_sub(hi << 12) as i32;
    let mut code = vec![
        lui(A0, hi),
        addi(A0, A0, lo),
        addi(A7, 0, ecall::RX_RUN as i32),
        ECALL,
    ];
    for _ in 1..slots {
        code.push(addi(A0, A0, FRAME_BYTES as i32));
        code.push(ECALL);
    }
    code.push(addi(A7, 0, ecall::EXIT as i32));
    code.push(addi(A0, 0, 0));
    code.push(ECALL);
    debug_assert_eq!(code.len() as u32, driver_len(slots));
    code
}

// -- the sections ----------------------------------------------------------------

/// `.apogee.rx` (`docs/spec/rx.md` §3.1): a `u32` count, then each program, a
/// `u32` count and its records of seven `u64`s, little-endian.
pub fn rx_section(table: &Table) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend((table.entries.len() as u32).to_le_bytes());
    for p in table.programs() {
        out.extend((p.records.len() as u32).to_le_bytes());
        for r in &p.records {
            for v in r {
                out.extend(v.to_le_bytes());
            }
        }
    }
    out
}

// -- the ELF ---------------------------------------------------------------------

const PT_LOAD: u32 = 1;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;
const SHT_PROGBITS: u32 = 1;
const SHT_STRTAB: u32 = 3;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const EHDR: usize = 64;
const PHDR: usize = 56;
const SHDR: usize = 64;

/// One section header's fields.
struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    addr: u64,
    offset: u64,
    size: u64,
    align: u64,
}

fn put16(out: &mut [u8], at: usize, v: u16) {
    out[at..at + 2].copy_from_slice(&v.to_le_bytes());
}

fn put32(out: &mut [u8], at: usize, v: u32) {
    out[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

fn put64(out: &mut [u8], at: usize, v: u64) {
    out[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

fn pad(out: &mut Vec<u8>, to: usize) {
    let len = out.len().next_multiple_of(to);
    out.resize(len, 0);
}

/// The node image of `table`'s class (`docs/spec/recursion.md` §2.2): a
/// static, executable, little-endian RV64 ELF of two loaded segments, the
/// driver and the frames with the ledger's `.bss` behind them, and the two
/// sections the loader reads by name. A function of the table alone.
pub fn image(table: &Table) -> Vec<u8> {
    let class = table.class;
    let layout = table.layout;
    assert_eq!(
        layout,
        self::layout(class),
        "the table is emitted at its class's layout"
    );
    let text: Vec<u8> = driver(layout.frames, class.slots())
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let data: Vec<u8> = frames(table)
        .into_iter()
        .flat_map(|f| f.into_iter().flat_map(u32::to_le_bytes))
        .collect();
    let ledger = layout.ledger.output + 64 - layout.ledger.input;
    assert_eq!(
        layout.frames + data.len() as u32,
        layout.ledger.input,
        "the ledger follows the frames"
    );
    let delegations = ecall::RX_RUN.to_le_bytes().to_vec();
    let rx = rx_section(table);
    let names = b"\0.text\0.data\0.bss\0.apogee.delegations\0.apogee.rx\0.shstrtab\0";
    let name = |s: &str| -> u32 {
        let at = names
            .windows(s.len() + 2)
            .position(|w| w[0] == 0 && &w[1..=s.len()] == s.as_bytes() && w[s.len() + 1] == 0)
            .expect("a section's name is in the table");
        at as u32 + 1
    };

    // The file: header, program headers, then each part at its offset.
    let mut out = vec![0u8; EHDR + 2 * PHDR];
    pad(&mut out, PAGE as usize);
    let text_off = out.len();
    out.extend(&text);
    pad(&mut out, PAGE as usize);
    let data_off = out.len();
    out.extend(&data);
    let delegations_off = out.len();
    out.extend(&delegations);
    let rx_off = out.len();
    out.extend(&rx);
    let names_off = out.len();
    out.extend(names);
    pad(&mut out, 8);
    let sections = [
        Section {
            name: 0,
            kind: 0,
            flags: 0,
            addr: 0,
            offset: 0,
            size: 0,
            align: 0,
        },
        Section {
            name: name(".text"),
            kind: SHT_PROGBITS,
            flags: SHF_ALLOC | SHF_EXECINSTR,
            addr: RAM_ORIGIN.into(),
            offset: text_off as u64,
            size: text.len() as u64,
            align: 4,
        },
        Section {
            name: name(".data"),
            kind: SHT_PROGBITS,
            flags: SHF_ALLOC | SHF_WRITE,
            addr: layout.frames.into(),
            offset: data_off as u64,
            size: data.len() as u64,
            align: 8,
        },
        Section {
            name: name(".bss"),
            kind: SHT_NOBITS,
            flags: SHF_ALLOC | SHF_WRITE,
            addr: layout.ledger.input.into(),
            offset: (data_off + data.len()) as u64,
            size: ledger.into(),
            align: 8,
        },
        Section {
            name: name(".apogee.delegations"),
            kind: SHT_PROGBITS,
            flags: 0,
            addr: 0,
            offset: delegations_off as u64,
            size: delegations.len() as u64,
            align: 1,
        },
        Section {
            name: name(".apogee.rx"),
            kind: SHT_PROGBITS,
            flags: 0,
            addr: 0,
            offset: rx_off as u64,
            size: rx.len() as u64,
            align: 1,
        },
        Section {
            name: name(".shstrtab"),
            kind: SHT_STRTAB,
            flags: 0,
            addr: 0,
            offset: names_off as u64,
            size: names.len() as u64,
            align: 1,
        },
    ];
    let shoff = out.len();
    for s in &sections {
        let mut h = [0u8; SHDR];
        put32(&mut h, 0, s.name);
        put32(&mut h, 4, s.kind);
        put64(&mut h, 8, s.flags);
        put64(&mut h, 16, s.addr);
        put64(&mut h, 24, s.offset);
        put64(&mut h, 32, s.size);
        put64(&mut h, 48, s.align);
        out.extend(h);
    }

    // The ELF header (`loader::load_elf`'s checks).
    out[..4].copy_from_slice(b"\x7fELF");
    out[4] = 2; // ELFCLASS64
    out[5] = 1; // ELFDATA2LSB
    out[6] = 1; // EV_CURRENT
    put16(&mut out, 16, 2); // ET_EXEC
    put16(&mut out, 18, 243); // EM_RISCV
    put32(&mut out, 20, 1);
    put64(&mut out, 24, RAM_ORIGIN.into());
    put64(&mut out, 32, EHDR as u64);
    put64(&mut out, 40, shoff as u64);
    put16(&mut out, 52, EHDR as u16);
    put16(&mut out, 54, PHDR as u16);
    put16(&mut out, 56, 2);
    put16(&mut out, 58, SHDR as u16);
    put16(&mut out, 60, sections.len() as u16);
    put16(&mut out, 62, (sections.len() - 1) as u16);

    // The two loaded segments: the driver; the frames, the ledger's slots
    // their zero tail.
    let segments = [
        (PF_R | PF_X, text_off, RAM_ORIGIN, text.len(), text.len()),
        (
            PF_R | PF_W,
            data_off,
            layout.frames,
            data.len(),
            data.len() + ledger as usize,
        ),
    ];
    for (i, &(flags, offset, vaddr, filesz, memsz)) in segments.iter().enumerate() {
        let at = EHDR + i * PHDR;
        put32(&mut out, at, PT_LOAD);
        put32(&mut out, at + 4, flags);
        put64(&mut out, at + 8, offset as u64);
        put64(&mut out, at + 16, vaddr.into());
        put64(&mut out, at + 24, vaddr.into());
        put64(&mut out, at + 32, filesz as u64);
        put64(&mut out, at + 40, memsz as u64);
        put64(&mut out, at + 48, PAGE.into());
    }
    out
}
