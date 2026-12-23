//! W's proof (`recursion::prove_wrap`, `docs/spec/proof.md` §10.5):
//! `#[ignore]`d for the dev server. A batch of `guests/echo`, the vault's
//! 308 bytes of input and a 280-byte journal, proved to its final proof,
//! then wrapped: W's block at layer 256, which `verifier::verify_wrap`
//! accepts under W's key, its record the claim's; another statement, or the
//! key without its prefix group, refused. W's whole check as one op list
//! (`recursion::ops::akita::wrap`) accepts and refuses alike, and its files
//! are written for the Go CLI, in `target/tmp/wrap`; the list is held to the
//! full list it keeps what its checks need of (`Ops::whole`). Given `wrap`,
//! `w.circuit` and a proving key `w.pk` in `$APOGEE_WRAP` (`docs/tools.md`
//! §11), the batch's Ethereum proof (`host::eth::prove`), `w.proof`, and that
//! key's `vector.json` are written to `target/tmp/wrap` too. Without
//! `$APOGEE_WRAP`, the list's checks that a value is below `p` are counted
//! through its pruning pass in their place (`canon`), as lines that start
//! `CANON:`, written to `w.canon` as well.

mod canon;
mod whole;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use emulator::GuestIo;
use recursion::ops::{self, Op, Ops};
use verifier_core::{BlockProof, PublicInputs, VerifyingKey};

/// The record lanes W's windows hold, seven bytes of each eight past the
/// length word: a record's, or what the list's `Ops::record` refuses.
fn record(p: &PublicInputs) -> Vec<u64> {
    let lanes = |w: &[u8]| -> Vec<u64> {
        (w.get(4..).unwrap_or_default().chunks(8))
            .map(|c| c.iter().rev().fold(0, |a, &b| a << 8 | u64::from(b)))
            .collect()
    };
    [lanes(&p.input), lanes(&p.output)].concat()
}

/// A list, its data tape and its record lanes.
type Listed = (Vec<Op>, Vec<u64>, Vec<u64>);

/// W's list of `block` under `vk`, its data tape and record lanes, or where
/// it refuses: at its plan or an op.
fn listed(vk: &VerifyingKey, block: &BlockProof) -> Result<Listed, String> {
    let (mut o, lanes) = (Ops::new(), record(&block.statement));
    ops::akita::wrap(&mut o, vk, block, lanes.clone()).map_err(|e| format!("plan: {e:?}"))?;
    let data = o.data().to_vec();
    let list = o.finish();
    ops::eval(&list, &data, &lanes).map_err(|r| format!("{r:?}"))?;
    Ok((list, data, lanes))
}

/// Each kind of op `list` holds and how many, by name.
fn kinds(list: &[Op]) -> std::collections::BTreeMap<String, usize> {
    let mut counts = std::collections::BTreeMap::new();
    for op in list {
        let name = format!("{op:?}");
        *counts
            .entry(name.split('(').next().unwrap().to_string())
            .or_insert(0) += 1;
    }
    counts
}

/// **W's list is the full list but what no check needs** (`Ops::whole`).
/// Over one data tape and `block`'s record, the full list and W's list each
/// accept `block`; W's keeps every equality and every lane, and holds every
/// quotient it reads; and it refuses, moved by one, a spread of its hints
/// and its data lanes and the first lane of each memory and witness
/// commitment `block` carries, on the tape where it lies. The full list's
/// op count and its ops by kind.
fn whole_holds(vk: &VerifyingKey, block: &BlockProof) -> String {
    let (mut o, lanes) = (Ops::new(), record(&block.statement));
    ops::akita::wrap(&mut o, vk, block, lanes.clone()).expect("W's plan");
    let (data, full) = (o.data().to_vec(), o.recorded().to_vec());
    let list = o.finish();
    assert!(ops::eval(&full, &data, &lanes).is_ok(), "the full list");
    assert!(ops::eval(&list, &data, &lanes).is_ok(), "W's list");
    let count = |l: &[Op], f: fn(&Op) -> bool| l.iter().filter(|&op| f(op)).count();
    let equal: fn(&Op) -> bool = |op| matches!(op, Op::Equal(..));
    let lane: fn(&Op) -> bool = |op| matches!(op, Op::Input(_) | Op::Record(_));
    assert_eq!(count(&list, equal), count(&full, equal), "every equality");
    assert_eq!(count(&list, lane), count(&full, lane), "every lane");
    let held = whole::quotients_held(&list);
    assert!(held.as_ref().is_ok_and(|&n| n > 0), "{held:?}");
    let report = format!("full list: ops {}\n{:?}\n", full.len(), kinds(&full));
    drop(full);

    let commitments = (block.statement.memory_commitments.iter())
        .chain(block.shards.iter().map(|s| &s.witness_commitment));
    let mut moved: Vec<usize> = (0..data.len()).step_by(data.len() / 32 + 1).collect();
    for c in commitments {
        let run: Vec<u64> = c.0.iter().flatten().map(|x| x.to_u64()).collect();
        if !run.is_empty() {
            let at = whole::find(&data, &run);
            moved.push(*at.first().expect("a commitment's lanes on the tape"));
        }
    }
    let hints: Vec<usize> = (0..list.len())
        .filter(|&i| matches!(list[i], Op::Div(..) | Op::Inv(_)))
        .collect();
    let jobs: Vec<(bool, usize)> = (moved.into_iter().map(|j| (true, j)))
        .chain(
            hints
                .iter()
                .step_by(hints.len() / 32 + 1)
                .map(|&i| (false, i)),
        )
        .collect();
    let (next, kept) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                while let Some(&(lane, at)) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let refused = match lane {
                        true => {
                            let mut data = data.clone();
                            data[at] += 1;
                            ops::eval(&list, &data, &lanes).is_err()
                        }
                        false => ops::eval_with(&list, &data, &lanes, Some(at)).is_err(),
                    };
                    if !refused {
                        kept.lock().unwrap().push((lane, at));
                    }
                }
            });
        }
    });
    let kept = kept.into_inner().unwrap();
    assert!(kept.is_empty(), "accepted, moved (lane, at): {kept:?}");
    report
}

/// **The full-size list keeps every check below `p` a kept op needs**
/// (`canon`). The wrap step's list of `block`, built anew: its ops, checks
/// and quotient hints, its range checks by width and by kind, its checks
/// that a value is below `p` and the ones of them tied to a reduction's
/// quotient, before and after its pruning pass, printed as lines that start
/// `CANON:` and written to `w.canon` in `dir`. What holds of each list
/// counted holds (`Canon::hold`): the counts find what they count; the pass
/// keeps what its rule keeps, over the ties the builder recorded; it drops
/// no check below `p` whose value a kept op reads; and each check it drops
/// is a reduction's own. The list is the shipping release's: its ops, range
/// checks and quotient hints before and after the pass are those its run
/// measured (`w.full`, `w.counts`, at e2ccee2, whose library this is), and
/// the list the pass leaves is byte for byte the `w.ops` this run wrote. The
/// pass does drop checks below `p` tied to a reduction no kept op reads, with
/// that reduction, as the statement's list shows at small size
/// (`tests/statement.rs`); the lines report how many, at most the 2,978
/// range checks it drops less twice its 1,134 quotients by `p`, 710. A last
/// line, `CANON: every check on the counts above passed`, is printed and
/// written only once all of it holds.
fn canon_holds(vk: &VerifyingKey, block: &BlockProof, dir: &str) {
    let start = std::time::Instant::now();
    let mut o = Ops::new();
    let lanes = record(&block.statement);
    ops::akita::wrap(&mut o, vk, block, lanes).expect("the wrap step's plan");
    let (c, list) = canon::Canon::of(o);
    let report = format!("{c}CANON: built and counted in {:?}\n", start.elapsed());
    print!("{report}");
    let path = format!("{dir}/w.canon");
    std::fs::write(&path, &report).unwrap();
    c.hold();
    assert_eq!(c.ops, [12_136_531, 12_099_844], "the shipping list's ops");
    assert_eq!(c.ranges, [1_631_728, 1_628_750], "its range checks");
    assert_eq!(c.divs, [192_792, 191_658], "its quotient hints");
    assert!(
        c.tied_below_p[0] > 0,
        "its checks below p tied to a reduction"
    );
    let written = std::fs::read(format!("{dir}/w.ops")).unwrap();
    assert!(
        ops::encode(&list) == written,
        "the list is the w.ops this run wrote"
    );
    let passed = "CANON: every check on the counts above passed\n";
    print!("{passed}");
    std::fs::write(&path, report + passed).unwrap();
}

#[test]
#[ignore = "proves a final proof, W and its Ethereum proof: the dev server, --release --test-threads=1"]
fn a_final_proof_wraps() {
    let setup = host::setup(&test_support::guest_elf("echo"))
        .unwrap_or_else(|e| panic!("echo at the standard heights: {e}"));
    let io = GuestIo {
        input: (0..308u32).map(|i| (i * 7) as u8).collect(),
        advice: (0..280u32).map(|i| (i * 13 + 5) as u8).collect(),
    };
    let journal = emulator::run(&setup.program.image, &io)
        .expect("echo runs")
        .io
        .output;
    assert_eq!(journal, io.advice, "echo's journal");
    let top = recursion::prove_final(&setup, &io, prover::DEFAULT_MAX_IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the final proof: {e}"));
    let w = host::eth::setup().unwrap_or_else(|e| panic!("{e}"));
    let in_flight = prover::DEFAULT_MAX_IN_FLIGHT;
    let (block, record) = recursion::prove_wrap(w, &top, &io.input, &journal, in_flight)
        .unwrap_or_else(|e| panic!("W's proof: {e}"));
    let public = block.statement();
    assert_eq!(
        verifier::verify_wrap(w.vk(), &block, public),
        Ok(record.clone())
    );
    assert_eq!(record.identity, top.claim.identity, "the claim's identity");
    assert_eq!(record.journal, journal, "the app's journal");
    // The record carries the code's `fam`, the one `wrap/verifier.json` names
    // (`crates/host/tests/eth.rs`'s `the_release_fam_is_the_codes`).
    assert_eq!(
        record.fam,
        recursion::prove::fam().expect("the node setups"),
        "the record's fam is recursion::prove::fam's"
    );

    let mut other = block.clone();
    other.statement.input[4 + 8 * 72] ^= 1;
    assert!(verifier::verify_wrap(w.vk(), &other, &other.statement).is_err());
    let mut key = w.vk().clone();
    key.prefix = None;
    assert!(verifier::verify_wrap(&key, &block, public).is_err());

    // The list: its files and op counts in `target/tmp/wrap`, then the twins.
    let (list, data, lanes) = listed(w.vk(), &block).expect("W's list accepts W's block");
    let dir = concat!(env!("CARGO_TARGET_TMPDIR"), "/wrap");
    std::fs::create_dir_all(dir).unwrap();
    let words = |xs: &[u64]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let counts = kinds(&list);
    let terms: usize = (list.iter())
        .map(|op| if let Op::Lin(t) = op { t.len() } else { 0 })
        .sum();
    let report = format!(
        "ops {}, LIN terms {terms}, data lanes {}\n{counts:?}\n",
        list.len(),
        data.len()
    );
    for (name, bytes) in [
        ("w.ops", ops::encode(&list)),
        ("w.data", words(&data)),
        ("w.record", words(&lanes)),
        ("w.counts", report.into_bytes()),
    ] {
        std::fs::write(format!("{dir}/{name}"), bytes).unwrap();
    }
    drop((list, data, lanes));
    // The op list is the release's, the one its circuit (`wrap/verifier.json`'s `circuit`) was
    // compiled from (`docs/tools.md` §11): another list needs another circuit and key.
    let written = std::fs::read(format!("{dir}/w.ops")).unwrap();
    let sha = test_support::to_hex(&test_support::sha256(&written));
    drop(written);
    assert_eq!(
        sha, "dd99b739ea9943326800f3edc33456415f2148a546d29c824f68e880a8832e04",
        "w.ops is the release's op list"
    );
    let full = whole_holds(w.vk(), &block);
    std::fs::write(format!("{dir}/w.full"), full).unwrap();
    let mut bent = block.clone();
    bent.openings[0].opening.terminal.partials[0][0] += field::Fp::ONE;
    assert!(verifier::verify_wrap(w.vk(), &bent, &bent.statement).is_err());
    assert!(listed(w.vk(), &bent).is_err(), "a terminal partial");
    assert!(listed(w.vk(), &other).is_err(), "another statement");
    assert!(
        listed(&key, &block).is_err(),
        "the key without its prefix group"
    );

    // The checks below `p` are counted in a run with no Ethereum proof, so a
    // run that makes one pays nothing for them and is never stopped by them.
    let Some(go) = std::env::var_os("APOGEE_WRAP").map(std::path::PathBuf::from) else {
        canon_holds(w.vk(), &block, dir);
        return eprintln!("no Ethereum proof: APOGEE_WRAP is unset");
    };
    let prover = host::eth::Prover {
        binary: go.join("wrap"),
        circuit: go.join("w.circuit"),
        proving_key: go.join("w.pk"),
    };
    let proof = host::eth::prove(&top, &io.input, &journal, &prover, in_flight)
        .unwrap_or_else(|e| panic!("the Ethereum proof: {e}"));
    let vector = host::eth::vector_json(&record, &proof);
    std::fs::write(format!("{dir}/w.proof"), proof).unwrap();
    std::fs::write(format!("{dir}/vector.json"), vector).unwrap();
}
