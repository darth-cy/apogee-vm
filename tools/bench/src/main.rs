//! The benchmark harness. One routine per thing worth measuring, each runnable
//! on its own.
//!
//!     cargo run --release -p bench                        # every routine
//!     cargo run --release -p bench -- zerocheck-verify    # just this one
//!     cargo run --release -p bench -- --list
//!     cargo run --release -p bench -- block <elf> <input> <advice> [<journal>]
//!
//! Routines are independent: each builds its own data from its own stream off
//! the one seed, prints its own table, and shares nothing but the timing
//! helpers. Running one alone gives the same number as running it with the
//! others. That matters because the setup costs are not small — the zerocheck
//! routines each spend seconds digesting a 2^20-row witness before they measure
//! anything — and there is no reason to pay for a routine you did not ask for.
//!
//! `block` is the one routine over files: it proves one block of a guest at
//! `K = 32` and reports its costs (`block.rs`). It needs its files, so a bare
//! run does not run it.
//!
//! Numbers are internal only. Machine-dependent; make no public claims.

mod block;
mod field_arith;
mod gkr_prove;
mod poly_bind;
mod square;
mod timing;
mod zerocheck_prove;
mod zerocheck_verify;

/// Every routine: selector, one line of what it measures, and the entry point.
/// The order here is the order a bare `cargo run` runs them in.
const ROUTINES: [(&str, &str, fn()); 5] = [
    (
        "field-arith",
        "Fp mul, Fp2 mul, Fp2·Fp and Fp2 inverse against ark-ff",
        field_arith::run,
    ),
    (
        "poly-bind",
        "lift plus the full bind chain of a u32 column at 2^20",
        poly_bind::run,
    ),
    (
        "zerocheck-prove",
        "zerocheck prove wall-clock and peak polynomial memory at 2^20",
        zerocheck_prove::run,
    ),
    (
        "zerocheck-verify",
        "sumcheck verification against naive verification at 2^22",
        zerocheck_verify::run,
    ),
    (
        "gkr-prove",
        "GKR forward, self_check, prove and verify over a 339-gate circuit at 2^18",
        gkr_prove::run,
    ),
];

fn usage() {
    println!("usage: cargo run --release -p bench [-- <routine>...]");
    println!("       cargo run --release -p bench -- block <elf> <input> <advice> [<journal>]");
    println!("With no routine, every routine runs in the order listed.\n");
    let width = ROUTINES.iter().map(|r| r.0.len()).max().unwrap_or(0);
    for (name, what, _) in ROUTINES {
        println!("  {name:width$}  {what}");
    }
    println!(
        "  {:width$}  one block of a guest proved at K = 32 and verified, its costs",
        "block"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();

    if args
        .iter()
        .any(|a| a == "--list" || a == "--help" || a == "-h")
    {
        usage();
        return;
    }

    if args.first().map(String::as_str) == Some("block") {
        println!("=== block ===");
        block::run(&args[1..]);
        println!("\nMachine-dependent; internal use only.");
        return;
    }

    let selected: Vec<(&str, &str, fn())> = if args.is_empty() {
        ROUTINES.to_vec()
    } else {
        let mut v = Vec::new();
        for name in &args {
            match ROUTINES.iter().find(|r| r.0 == name) {
                Some(r) => v.push(*r),
                None => {
                    eprintln!("bench: no routine named `{name}`\n");
                    usage();
                    std::process::exit(2);
                }
            }
        }
        v
    };

    for (i, (name, _, run)) in selected.into_iter().enumerate() {
        if i > 0 {
            println!();
        }
        println!("=== {name} ===");
        run();
    }

    println!("\nMachine-dependent; internal use only.");
}
