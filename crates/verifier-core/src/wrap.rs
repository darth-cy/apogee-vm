//! W's record (`docs/spec/proof.md` §10.5, W17): the wrap layer's statement,
//! seven bytes a lane, each lane's top byte zero, as `append_bytes` absorbs a
//! string. Its 504 fixed bytes first — `fam`, the top claim's identity, the
//! setup claim `(ρ*, s*)` W's opening discharges, the input's and the
//! journal's byte lengths, a `u32` each — then the app's input in 44 lanes,
//! then its journal, from W's input window on into its output window. Each
//! window's payload is a zero word, then its lanes of eight bytes.

use alloc::vec;
use alloc::vec::Vec;

use field::Fp2;
use pcs_verify::{SetupClaim, SETUP_VARS};
use transcript::Digest;

use crate::ProgramIdentity;

/// The fixed fields' lanes, 504 bytes.
pub const FIXED_LANES: usize = 72;
/// The input's lanes, from lane 72: 308 bytes at most.
pub const INPUT_LANES: usize = 44;
/// The journal's lanes, from lane 116: a window's 16,380 bytes at most.
pub const JOURNAL_LANES: usize = 2_340;
/// The journal's most bytes.
pub const JOURNAL_MAX: usize = 16_380;
/// The lanes of W's input window; the rest, its output window's.
pub const IN_LANES: usize = 2_047;
pub const OUT_LANES: usize = FIXED_LANES + INPUT_LANES + JOURNAL_LANES - IN_LANES;

const LANE: usize = 7;

/// What W's statement holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub fam: Digest,
    pub identity: ProgramIdentity,
    pub claim: SetupClaim,
    pub input: Vec<u8>,
    pub journal: Vec<u8>,
}

impl Record {
    /// Its lanes, each below `2^56`; `None` for a string too long.
    pub fn lanes(&self) -> Option<Vec<u64>> {
        let n_in = (self.input.len() <= LANE * INPUT_LANES).then_some(self.input.len())?;
        let n_out = (self.journal.len() <= JOURNAL_MAX).then_some(self.journal.len())?;
        let mut fixed = Vec::with_capacity(LANE * FIXED_LANES);
        fixed.extend_from_slice(&ProgramIdentity(self.fam).to_bytes());
        fixed.extend_from_slice(&self.identity.to_bytes());
        for x in self.claim.rho.iter().chain([&self.claim.s]) {
            fixed.extend_from_slice(&x.to_bytes());
        }
        fixed.extend_from_slice(&(n_in as u32).to_le_bytes());
        fixed.extend_from_slice(&(n_out as u32).to_le_bytes());
        let mut lanes = pack(&fixed, FIXED_LANES);
        lanes.extend(pack(&self.input, INPUT_LANES));
        lanes.extend(pack(&self.journal, JOURNAL_LANES));
        Some(lanes)
    }

    /// W's two payloads, its input window's and its output window's.
    pub fn windows(&self) -> Option<[Vec<u8>; 2]> {
        let lanes = self.lanes()?;
        let (a, b) = lanes.split_at(IN_LANES);
        Some([payload(a), payload(b)])
    }

    /// The record W's payloads hold, in the one form [`Record::windows`]
    /// writes, or `None`.
    pub fn read(input: &[u8], output: &[u8]) -> Option<Record> {
        let mut bytes = Vec::with_capacity(LANE * (IN_LANES + OUT_LANES));
        for window in [input, output] {
            for lane in window.get(4..)?.chunks(8) {
                bytes.extend_from_slice(lane.get(..LANE)?);
            }
        }
        let fixed = bytes.get(..LANE * FIXED_LANES)?;
        let id = |at: usize| ProgramIdentity::from_bytes(fixed[at..at + 64].try_into().ok()?);
        let ext = |at: usize| Fp2::from_bytes(fixed[at..at + 16].try_into().ok()?);
        let word = |at: usize| u32::from_le_bytes(fixed[at..at + 4].try_into().unwrap()) as usize;
        let mut rho = [Fp2::ZERO; SETUP_VARS];
        for (j, x) in rho.iter_mut().enumerate() {
            *x = ext(128 + 16 * j)?;
        }
        let strings = &bytes[LANE * FIXED_LANES..];
        let record = Record {
            fam: id(0)?.0,
            identity: id(64)?,
            claim: SetupClaim { rho, s: ext(480)? },
            input: strings.get(..word(496))?.to_vec(),
            journal: strings
                .get(LANE * INPUT_LANES..)?
                .get(..word(500))?
                .to_vec(),
        };
        (record.windows()? == [input, output]).then_some(record)
    }
}

/// `bytes` in `n` lanes of seven bytes, zero past them.
fn pack(bytes: &[u8], n: usize) -> Vec<u64> {
    let mut lanes: Vec<u64> = bytes
        .chunks(LANE)
        .map(|c| {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(b)
        })
        .collect();
    lanes.resize(n, 0);
    lanes
}

/// A zero word, then `lanes`, eight bytes each.
fn payload(lanes: &[u64]) -> Vec<u8> {
    let mut out = vec![0u8; 4];
    for lane in lanes {
        out.extend_from_slice(&lane.to_le_bytes());
    }
    out
}
