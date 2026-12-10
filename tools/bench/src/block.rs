//! One ordinary block, proved and verified: what it costs at `K = 32`.
//!
//!     cargo run --release -p bench -- block <elf> <input> <advice> [<journal>]
//!
//! The guest's ELF, its public input and its advice are files, the program's
//! heights are `ProgramParams::defaults()`, and the block is proved by
//! `host::prove` at `K = 32`, 32 shards an opening batch, with one shard in
//! flight per thread of rayon's pool, which `RAYON_NUM_THREADS` sets. The
//! proof is written in its wire form, read back, and checked by
//! `host::verify`; with `<journal>`, the statement's output must also be that
//! file's bytes. Any failure panics: a number is printed only for a block that
//! verified.
//!
//! The prover's CPU time is its process's user and system time over the prove
//! call alone, read from `/proc/self/stat`, and the peak memory is the
//! process's whole-life peak resident set, `/proc/self/status`'s `VmHWM`: both
//! Linux's, and `n/a` elsewhere.

use std::time::Instant;

use emulator::GuestIo;
use program::ProgramParams;
use verifier_core::BlockProof;

/// The batch size: an opening batch holds 32 shards.
const K: u32 = 32;

/// The clock ticks a second of `/proc/self/stat`'s times: Linux's `USER_HZ`,
/// 100 on every architecture this runs on.
const USER_HZ: f64 = 100.0;

pub fn run(args: &[String]) {
    let (elf, input, advice, journal) = match args {
        [elf, input, advice] => (elf, input, advice, None),
        [elf, input, advice, journal] => (elf, input, advice, Some(journal)),
        _ => {
            eprintln!(
                "usage: cargo run --release -p bench -- block <elf> <input> <advice> [<journal>]"
            );
            std::process::exit(2);
        }
    };
    let read = |path: &String| std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let elf = read(elf);
    let io = GuestIo {
        input: read(input),
        advice: read(advice),
    };
    let setup = host::setup(&elf, &ProgramParams::defaults()).expect("the guest sets up");
    let in_flight = rayon::current_num_threads();

    let cpu = cpu_seconds();
    let started = Instant::now();
    let proven = host::prove(&setup, &io, K, in_flight).expect("the block proves");
    let wall = started.elapsed();
    let cpu = cpu_seconds().zip(cpu).map(|(after, before)| after - before);
    let peak = peak_rss_bytes();

    let bytes = proven.block.to_bytes();
    let block = BlockProof::from_bytes(&bytes).expect("the proof decodes");
    let started = Instant::now();
    host::verify(&setup.vk, &block).expect("the proof verifies");
    let verify = started.elapsed();
    if let Some(journal) = journal {
        assert_eq!(
            proven.journal,
            read(journal),
            "the journal is the expected one"
        );
    }

    let report = &proven.report;
    println!("K                  {K}");
    println!("threads, in flight {in_flight}");
    println!("shards             {}", report.shards);
    println!("cycles             {}", proven.cycles);
    println!("opening batches    {}", report.batches);
    match cpu {
        Some(cpu) => println!("prover CPU         {cpu:.2} s, user + sys over the prove call"),
        None => println!("prover CPU         n/a"),
    }
    println!("prover wall        {:.3} s", wall.as_secs_f64());
    match peak {
        Some(peak) => println!(
            "peak memory        {:.2} GiB, the process's max RSS (VmHWM)",
            peak as f64 / (1u64 << 30) as f64
        ),
        None => println!("peak memory        n/a"),
    }
    println!(
        "proof              {} bytes, the block's wire form (BlockProof::to_bytes, proof.md §9)",
        bytes.len()
    );
    println!(
        "verify             {:.3} s, host::verify of the decoded proof",
        verify.as_secs_f64()
    );
    println!("journal            {} bytes", proven.journal.len());
}

/// The process's user and system time so far, in seconds: `/proc/self/stat`'s
/// `utime` and `stime`, which sum every thread's.
fn cpu_seconds() -> Option<f64> {
    stat_ticks(&std::fs::read_to_string("/proc/self/stat").ok()?).map(|t| t as f64 / USER_HZ)
}

/// `utime + stime` of a `/proc/<pid>/stat` line: fields 14 and 15, counted
/// after the command's closing parenthesis, as the command may hold spaces.
fn stat_ticks(stat: &str) -> Option<u64> {
    let mut fields = stat.get(stat.rfind(')')? + 1..)?.split_whitespace();
    // The field after the command is the state, field 3; `utime` is field 14.
    let utime: u64 = fields.nth(11)?.parse().ok()?;
    let stime: u64 = fields.next()?.parse().ok()?;
    Some(utime + stime)
}

/// The process's peak resident set so far, in bytes: `/proc/self/status`'s
/// `VmHWM`, which Linux gives in kB.
fn peak_rss_bytes() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kb * 1024)
}

#[cfg(test)]
mod tests {
    use super::stat_ticks;

    #[test]
    fn stat_ticks_reads_utime_and_stime_past_a_command_with_spaces() {
        let stat = "4242 (a (b) c) R 1 4242 4242 0 -1 4194304 100 0 0 0 1234 56 0 0 20 0 13 0";
        assert_eq!(stat_ticks(stat), Some(1234 + 56));
        assert_eq!(stat_ticks("no command"), None);
    }
}
