//! A core release's Ethereum files, from a batch proved here
//! (`docs/tools.md` §11):
//!
//!     cargo run --release -p host -- list <elf> <input> <advice> <dir>
//!     cargo run --release -p host -- json <dir> <out>
//!
//! `list` proves the guest's batch over the input and advice files to its
//! final proof, then W over it (`host::eth::list`), and writes in `<dir>`
//! W's op list, `w.ops`, which `wrap compile` compiles, and the batch's data
//! tape and record, `w.data` and `w.record`, which `wrap prove` proves, the
//! reference proof; it prints `fam`, read back from `w.record`, as `0x` and
//! 128 lowercase hex digits. Heavy: the dev server's. The input is the
//! vault's 308 bytes, which alone the circuit takes.
//!
//! `json` reads `<dir>`'s `w.export`, what `wrap export` printed, its key's
//! 28 words, and `w.record` and `w.proof`, `wrap prove`'s proof of it, 384
//! bytes, and writes `<out>/verifier.json` and `<out>/vector.json`. It
//! refuses a record whose `fam` is not the code's, `recursion::prove::fam`,
//! which it builds from the leaf's and the join's setups.
//!
//! Exit 1 on a failure, named; 2 on a usage error.

use std::fs;
use std::path::Path;

use emulator::GuestIo;
use host::eth;
use verifier_core::ProgramIdentity;

const USAGE: &str = "usage: host list <elf> <input> <advice> <dir> | host json <dir> <out>";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let done = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["list", elf, input, advice, dir] => list(elf, input, advice, Path::new(dir)),
        ["json", dir, out] => json(Path::new(dir), Path::new(out)),
        _ => {
            eprintln!("{USAGE}");
            std::process::exit(2);
        }
    };
    if let Err(e) = done {
        eprintln!("host: {e}");
        std::process::exit(1);
    }
}

fn read(path: impl AsRef<Path>) -> Result<Vec<u8>, String> {
    let path = path.as_ref();
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn list(elf: &str, input: &str, advice: &str, dir: &Path) -> Result<(), String> {
    let setup = host::setup(&read(elf)?).map_err(|e| e.to_string())?;
    let io = GuestIo {
        input: read(input)?,
        advice: read(advice)?,
    };
    let run = emulator::run(&setup.program.image, &io);
    let journal = run.map_err(|e| format!("the guest: {e}"))?.io.output;
    let in_flight = host::DEFAULT_MAX_IN_FLIGHT;
    let top =
        eth::prove_final(&setup, &io, in_flight).map_err(|e| format!("the final proof: {e}"))?;
    let listed = eth::list(&top, &io.input, &journal, in_flight)?;
    let written = fs::create_dir_all(dir).and_then(|()| listed.write(dir));
    written.map_err(|e| format!("{}: {e}", dir.display()))?;
    let record = eth::record(&read(dir.join("w.record"))?).ok_or("w.record does not read back")?;
    println!("0x{}", hex(&ProgramIdentity(record.fam).to_bytes()));
    Ok(())
}

fn json(dir: &Path, out: &Path) -> Result<(), String> {
    let record = eth::record(&read(dir.join("w.record"))?).ok_or("w.record: not W's record")?;
    let proof: [u8; eth::PROOF_BYTES] = (read(dir.join("w.proof"))?.try_into())
        .map_err(|p: Vec<u8>| format!("w.proof: {} bytes, not {}", p.len(), eth::PROOF_BYTES))?;
    let export = String::from_utf8(read(dir.join("w.export"))?).map_err(|e| e.to_string())?;
    let fam = ProgramIdentity(record.fam).to_bytes();
    let key = eth::verifier_json(&export, &fam).map_err(|e| format!("w.export: {e}"))?;
    let code = recursion::prove::fam().map_err(|e| format!("the code's fam: {e}"))?;
    if record.fam != code {
        let (got, code) = (hex(&fam), hex(&ProgramIdentity(code).to_bytes()));
        return Err(format!("w.record: fam 0x{got}, not the code's, 0x{code}"));
    }
    for (name, text) in [
        ("verifier.json", key),
        ("vector.json", eth::vector_json(&record, &proof)),
    ] {
        let path = out.join(name);
        fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
