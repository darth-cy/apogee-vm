//! Program identity: determinism, the recipe of `docs/spec/program.md` §8,
//! and sensitivity — to the code version, the `VmConfig` and the entry pc, and
//! through the setup commitments to every instruction word and every
//! file-backed image byte.

mod common;

use constants::{family, transcript_tags as tags};
use field::Fp;
use loader::{load_elf, ProgramImage, Slot};
use program::{decode_program, program_identity, ProgramIdentity, ProgramParams};
use transcript::Transcript;

/// The smallest menu heights every family has a circuit at: identity commits
/// each family's setup columns under its circuit's opening schedule, and a
/// cycle-owning family's timestamp channel has a floor of `2^19`.
fn provable() -> ProgramParams {
    let mut params = common::smallest();
    for (f, h) in params.heights.iter_mut().enumerate() {
        if family::CYCLE_OWNING[f] {
            *h = 1 << 20;
        }
    }
    params
}

fn identity_of(image: &ProgramImage, params: &ProgramParams) -> ProgramIdentity {
    let (tables, config) = decode_program(image, params).unwrap();
    program_identity(image, &tables, &config).unwrap()
}

/// `image` with the file-backed byte at `addr` flipped. The byte must be one,
/// and not code: what moves is then the image column alone.
fn flip_byte(image: &ProgramImage, addr: u32) -> ProgramImage {
    assert!(
        !matches!(
            image.slot_at(addr),
            Some(Slot::Instruction { .. } | Slot::MidInstruction)
        ),
        "{addr:#x} is code"
    );
    let mut flipped = image.clone();
    let segment = flipped
        .segments
        .iter_mut()
        .find(|s| addr >= s.vaddr && ((addr - s.vaddr) as usize) < s.bytes.len())
        .unwrap_or_else(|| panic!("{addr:#x} is not file-backed"));
    segment.bytes[(addr - segment.vaddr) as usize] ^= 1;
    flipped
}

/// fib's identity at the defaults, computed twice in one process, equals
/// itself. No value is pinned here: the identity is a digest over a build, and
/// the recipe below is what holds it.
#[test]
fn fib_at_the_defaults_is_deterministic() {
    let image = common::guest("fib");
    let a = identity_of(&image, &ProgramParams::defaults());
    let b = identity_of(&image, &ProgramParams::defaults());
    assert_eq!(a, b, "two computations in one process");
}

// The identities after stage B's identity change (`docs/spec/program.md` §8:
// each family's circuit digest absorbed, not its bytes), as
// `ProgramIdentity::to_bytes` in hex, recorded at the commit that made it.
// With `verifier-core`'s `tests/root_geometry.rs` they are the gate for stages
// C to E: a value that moves is reported, never re-recorded to pass, for
// whether identities may change is the owner's call. v2.0.0's, recorded at
// `e3482b3`, were stage A's gate.
//
// **Not yet recorded**: each reads `unrecorded`, and its test is ignored until
// the first run on the dev server, at that commit or a later one at which
// nothing the identity digests has moved:
//
//     cargo test --release -p program --test identity -- --ignored stage_b_identity
//
// A pin not recorded fails printing its value: paste it below and drop the
// test's `#[ignore]`.
//
// fib is built from source, and its ELF is not reproducible across checkouts
// (rustc embeds absolute source paths: `test_support`), so its identity is
// pinned with the SHA-256 of the build it was recorded from; if the dev
// server's build is another, its hash is recorded too. `mul_free.elf` is
// committed, so its identity holds in every checkout.

/// The SHA-256 of the `test_support::guest_elf("fib")` that [`FIB_IDENTITY`]
/// was recorded from.
const FIB_ELF_SHA256: &str = "32515b4689da52a9ef8ec2bb2a9ee37a27931a0955a52b038cc14950f51f128d";
const FIB_IDENTITY: &str = "unrecorded";
const MUL_FREE_IDENTITY: &str = "unrecorded";

/// What a pin reads before it is recorded.
const UNRECORDED: &str = "unrecorded";

fn hex_identity(image: &ProgramImage) -> String {
    test_support::to_hex(&identity_of(image, &ProgramParams::defaults()).to_bytes())
}

/// `image`'s identity at the defaults, `what`'s, against `pinned`. A pin not
/// yet recorded fails, printing the value to record.
fn check_pin(what: &str, image: &ProgramImage, pinned: &str) {
    let now = hex_identity(image);
    if pinned == UNRECORDED {
        panic!("the stage B identity of {what} at the defaults is not recorded: it is {now}");
    }
    assert_eq!(
        now, pinned,
        "the identity of {what} at the defaults moved from stage B's"
    );
}

/// fib's identity at the defaults is stage B's, on the build it was recorded
/// from. Another build has another identity, which this cannot judge: it says
/// so on stderr and checks nothing, and the `mul_free` pin below stands in.
/// Unrecorded, it prints the build's hash with the identity.
#[test]
#[ignore = "record at the first dev-server run"]
fn fib_at_the_defaults_keeps_its_stage_b_identity() {
    let elf = test_support::guest_elf("fib");
    let build = test_support::to_hex(&test_support::sha256(&elf));
    if build != FIB_ELF_SHA256 && FIB_IDENTITY != UNRECORDED {
        eprintln!(
            "guests/fib is build {build}, not the one its identity was recorded from: unchecked"
        );
        return;
    }
    let image = load_elf(&elf).unwrap();
    check_pin(&format!("fib build {build}"), &image, FIB_IDENTITY);
}

/// The committed `mul_free.elf`'s identity at the defaults is stage B's.
#[test]
#[ignore = "record at the first dev-server run"]
fn mul_free_at_the_defaults_keeps_its_stage_b_identity() {
    let image = load_elf(&common::own_vector("mul_free.elf")).unwrap();
    check_pin("mul_free.elf", &image, MUL_FREE_IDENTITY);
}

/// The digest is exactly the documented recipe, rebuilt here message by
/// message: `PROGRAM_IDENTITY`, `VM_CONFIG`, `PROGRAM_ENTRY`, one
/// `SETUP_COMMITMENT` per family, one `CIRCUIT_DIGEST` per family, its
/// circuit digest's 8 lanes, then `digest()`. Fails if a message moved or one
/// were added.
#[test]
fn the_identity_is_the_documented_recipe() {
    let image = common::guest("fib");
    let (tables, config) = decode_program(&image, &provable()).unwrap();

    let fp = |x: u32| Fp::from_u64(x as u64);
    let mut tr = Transcript::new();
    tr.append_scalars(tags::PROGRAM_IDENTITY, &[fp(family::CODE_VERSION)]);
    let mut vm: Vec<Fp> = config.families.iter().map(|(f, _)| fp(*f)).collect();
    vm.extend(config.families.iter().map(|(_, h)| fp(*h)));
    vm.push(fp(config.bytecode_size_words));
    tr.append_scalars(tags::VM_CONFIG, &vm);
    tr.append_scalar(tags::PROGRAM_ENTRY, fp(image.entry));
    let circuits: Vec<_> = config
        .families
        .iter()
        .map(|&(f, h)| config.circuit(f, h.trailing_zeros()).unwrap())
        .collect();
    let pcs = pcs::shared_setup();
    for opener in program::setup_openers(&image, &tables, &circuits, &pcs) {
        let c = program::setup_commitment(opener.as_ref());
        tr.append_scalars(tags::SETUP_COMMITMENT, &c.0.concat());
    }
    for c in &circuits {
        tr.append_scalars(tags::CIRCUIT_DIGEST, &verifier_core::circuit_digest(c));
    }
    assert_eq!(
        ProgramIdentity(tr.digest()),
        program_identity(&image, &tables, &config).unwrap()
    );
}

/// Each input the identity digests today moves it: the entry pc,
/// `bytecode_size_words`, one height, one family removed from the set.
#[test]
fn every_digested_input_moves_the_identity() {
    let image = common::guest("fib");
    let params = provable();
    let base = identity_of(&image, &params);

    // The entry pc, moved to the next instruction: tables and image unchanged.
    let mut entered = image.clone();
    entered.entry = common::instructions(&image)
        .into_iter()
        .map(|(pc, _, _)| pc)
        .find(|pc| *pc > image.entry)
        .unwrap();
    assert_ne!(identity_of(&entered, &params), base, "the entry pc");

    let mut ceiling = params;
    ceiling.bytecode_size_words -= 1;
    assert_ne!(identity_of(&image, &ceiling), base, "bytecode_size_words");

    let mut taller = params;
    taller.heights[family::MEM_WORD as usize] = 1 << 22;
    assert_ne!(identity_of(&image, &taller), base, "one height");

    // Removing a family from the set: not something derivation will do for a
    // program that uses it, so the pair is edited directly.
    let (mut tables, mut config) = decode_program(&image, &params).unwrap();
    tables.families.retain(|t| t.family != family::MUL_DIV);
    config.families.retain(|(f, _)| *f != family::MUL_DIV);
    assert_ne!(
        program_identity(&image, &tables, &config).unwrap(),
        base,
        "one family"
    );
}

/// What identity is for: one instruction word, one `.rodata` byte and one
/// `.data` byte each move it, through the commitments to the decoded tables
/// and the image column.
#[test]
fn every_code_and_image_byte_moves_the_identity() {
    let image = common::guest("fib");
    let params = provable();
    let base = identity_of(&image, &params);

    // One instruction word: the low immediate bit of the first 32-bit addi.
    let mut flipped = image.clone();
    let i = flipped
        .slots
        .iter()
        .position(|s| {
            matches!(s, Slot::Instruction { word, compressed: false }
                if isa::decode(*word).map(|x| x.mnemonic() == "addi").unwrap_or(false))
        })
        .unwrap();
    let Slot::Instruction { word, .. } = flipped.slots[i] else {
        unreachable!()
    };
    flipped.slots[i] = Slot::Instruction {
        word: word ^ (1 << 20),
        compressed: false,
    };
    assert_ne!(identity_of(&flipped, &params), base, "an instruction word");

    // One `.rodata` byte: fib's `.rodata` starts at 0x12000 (`llvm-objdump -h`).
    assert_ne!(
        identity_of(&flip_byte(&image, 0x1_2000), &params),
        base,
        "a .rodata byte"
    );

    // One `.data` byte. fib has no `.data`; `guests/atomics` is the one guest
    // with one, 20 bytes at 0x15000 (`llvm-objdump -h`).
    let atomics = common::guest("atomics");
    assert_ne!(
        identity_of(&flip_byte(&atomics, 0x1_5000), &params),
        identity_of(&atomics, &params),
        "a .data byte"
    );
}

/// Identity is meant to bind file-backed bytes, not a segment's zero tail:
/// resizing fib's heap-and-stack reservation, the zero tail of its writable
/// segment, does not move it.
#[test]
fn a_segments_zero_tail_does_not_move_the_identity_by_its_size() {
    let image = common::guest("fib");
    let mut resized = image.clone();
    let reservation = resized
        .segments
        .iter_mut()
        .find(|s| s.mem_len as usize > s.bytes.len() + 0x1000)
        .expect("fib's heap-and-stack reservation is a segment's zero tail");
    reservation.mem_len -= 0x1000;
    assert_ne!(resized, image);
    assert_eq!(
        identity_of(&resized, &provable()),
        identity_of(&image, &provable())
    );
}

/// fib rebuilt from source, twice, into fresh target directories, has one
/// identity. `#[ignore]`d because it builds the guest twice more.
#[test]
#[ignore = "builds guests/fib twice from source; run with --ignored"]
fn a_rebuilt_guest_has_the_same_identity() {
    let a = common::build("fib", "identity-a");
    let b = common::build("fib", "identity-b");
    let ia = identity_of(&load_elf(&a).unwrap(), &provable());
    let ib = identity_of(&load_elf(&b).unwrap(), &provable());
    assert_eq!(ia, ib, "two clean builds");
}
