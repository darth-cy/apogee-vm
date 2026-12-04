//! The claims' one record (`docs/spec/orchestration.md` §3.1, §4.3): each
//! block's claim persisted once, by its block's job, at its place in
//! submission order, in storage; the claims chain's value before each block,
//! computed in one pass in submission order as stage 2 begins; and the claims
//! streamed, one at a time, through `Final`'s F6 and into the final proof's
//! `.claims`. Nothing here holds the list: a claim is read where it is used.

use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, Read};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use transcript::Digest;
use verifier_core::{claim_link, BlockClaim, ProgramIdentity, CLAIM_BYTES, ZERO_DIGEST};

/// A run's storage: a directory of its own, removed when the last holder of
/// it drops — the run, or the final proof whose claims it holds.
#[derive(Debug)]
pub struct Storage {
    dir: PathBuf,
    owned: bool,
}

impl Storage {
    /// A new directory under the system's temporary one.
    pub fn temp() -> io::Result<Arc<Storage>> {
        static RUN: AtomicU64 = AtomicU64::new(0);
        let n = RUN.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("apogee-tree-{}-{n}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Arc::new(Storage { dir, owned: true }))
    }

    /// `dir`, which the caller keeps: it is never removed.
    pub fn at(dir: &Path) -> io::Result<Arc<Storage>> {
        fs::create_dir_all(dir)?;
        Ok(Arc::new(Storage {
            dir: dir.to_path_buf(),
            owned: false,
        }))
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }
}

impl Drop for Storage {
    fn drop(&mut self) {
        if self.owned {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }
}

/// A file of fixed-size records, each written at its place.
#[derive(Debug)]
struct Records {
    file: File,
    path: PathBuf,
    count: u64,
}

impl Records {
    fn create(path: PathBuf, count: u64) -> io::Result<Records> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&path)?;
        file.set_len(count * CLAIM_BYTES as u64)?;
        Ok(Records { file, path, count })
    }

    fn write(&self, i: u64, bytes: &[u8]) -> io::Result<()> {
        debug_assert_eq!(bytes.len(), CLAIM_BYTES);
        self.file.write_all_at(bytes, i * CLAIM_BYTES as u64)
    }

    fn read(&self, i: u64) -> io::Result<[u8; CLAIM_BYTES]> {
        let mut out = [0u8; CLAIM_BYTES];
        self.file.read_exact_at(&mut out, i * CLAIM_BYTES as u64)?;
        Ok(out)
    }
}

/// The workload's claims, one record a block, in submission order, each
/// written once.
#[derive(Debug)]
pub struct Claims {
    records: Records,
    /// Which blocks' claims are written: a bit a block.
    written: Mutex<Vec<u64>>,
    storage: Arc<Storage>,
}

/// Why the claims' record refuses.
#[derive(Debug)]
pub enum ClaimsError {
    Io(io::Error),
    /// Block `block`'s claim written twice: the server's own error.
    Twice {
        block: u64,
    },
    /// Block `block` past the workload.
    Outside {
        block: u64,
    },
    /// Block `block`'s claim never written.
    Missing {
        block: u64,
    },
}

impl std::fmt::Display for ClaimsError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            ClaimsError::Io(e) => write!(f, "the claims' record: {e}"),
            ClaimsError::Twice { block } => write!(f, "block {block}'s claim written twice"),
            ClaimsError::Outside { block } => write!(f, "block {block} is past the workload"),
            ClaimsError::Missing { block } => write!(f, "block {block}'s claim was never written"),
        }
    }
}

impl From<io::Error> for ClaimsError {
    fn from(e: io::Error) -> ClaimsError {
        ClaimsError::Io(e)
    }
}

impl Claims {
    /// The record of `blocks` claims in `storage`, none written yet.
    pub fn create(storage: &Arc<Storage>, blocks: u64) -> Result<Claims, ClaimsError> {
        let records = Records::create(storage.dir().join("claims"), blocks)?;
        Ok(Claims {
            records,
            written: Mutex::new(vec![0; blocks.div_ceil(64) as usize]),
            storage: Arc::clone(storage),
        })
    }

    /// The workload's blocks.
    pub fn blocks(&self) -> u64 {
        self.records.count
    }

    /// Persist block `block`'s claim, once.
    pub fn write(&self, block: u64, claim: &BlockClaim) -> Result<(), ClaimsError> {
        if block >= self.records.count {
            return Err(ClaimsError::Outside { block });
        }
        {
            let mut w = self.written.lock().unwrap_or_else(|e| e.into_inner());
            let (word, bit) = ((block / 64) as usize, block % 64);
            if w[word] >> bit & 1 == 1 {
                return Err(ClaimsError::Twice { block });
            }
            w[word] |= 1 << bit;
        }
        self.records.write(block, &claim.to_bytes())?;
        Ok(())
    }

    /// The first block whose claim is not written, if any.
    pub fn missing(&self) -> Option<u64> {
        let w = self.written.lock().unwrap_or_else(|e| e.into_inner());
        (0..self.records.count).find(|&b| w[(b / 64) as usize] >> (b % 64) & 1 == 0)
    }

    /// Block `block`'s claim, read from storage.
    pub fn get(&self, block: u64) -> Result<BlockClaim, ClaimsError> {
        if block >= self.records.count {
            return Err(ClaimsError::Outside { block });
        }
        let bytes = self.records.read(block)?;
        BlockClaim::from_bytes(&bytes).map_err(|e| ClaimsError::Io(io::Error::other(e)))
    }

    /// The claims in submission order, read one at a time: what `Final`
    /// streams through F6 and into the final proof's `.claims`.
    pub fn stream(&self) -> Result<ClaimStream, ClaimsError> {
        Ok(ClaimStream {
            reader: BufReader::new(File::open(&self.records.path)?),
            left: self.records.count,
            _storage: Arc::clone(&self.storage),
        })
    }

    /// The claims chain's value before each block, `h_b`, in one pass in
    /// submission order (`docs/spec/orchestration.md` §3.1): `h_0 = 0` and
    /// `h_{b+1} = claim_link(h_b, claim_b)`, each stored at its block's place.
    pub fn chain(&self) -> Result<Chain, ClaimsError> {
        if let Some(block) = self.missing() {
            return Err(ClaimsError::Missing { block });
        }
        let records = Records::create(self.storage.dir().join("chain"), self.records.count)?;
        let mut h = ZERO_DIGEST;
        for (b, claim) in self.stream()?.enumerate() {
            let claim = claim.map_err(|e| ClaimsError::Io(io::Error::other(e)))?;
            records.write(b as u64, &digest_record(&h))?;
            h = claim_link(&h, &claim);
        }
        Ok(Chain { records, end: h })
    }
}

/// A chain value as a claim-sized record: the digest in the identity's lanes.
fn digest_record(h: &Digest) -> Vec<u8> {
    BlockClaim {
        identity: ProgramIdentity(*h),
        io: ZERO_DIGEST,
    }
    .to_bytes()
}

/// The claims chain's value before each block, in storage.
#[derive(Debug)]
pub struct Chain {
    records: Records,
    end: Digest,
}

impl Chain {
    /// `h_b`, the chain's value before block `block`.
    pub fn before(&self, block: u64) -> Result<Digest, ClaimsError> {
        if block >= self.records.count {
            return Err(ClaimsError::Outside { block });
        }
        let bytes = self.records.read(block)?;
        let record =
            BlockClaim::from_bytes(&bytes).map_err(|e| ClaimsError::Io(io::Error::other(e)))?;
        Ok(record.identity.0)
    }

    /// The chain's value after the last block: the top's `h_end`.
    pub fn end(&self) -> Digest {
        self.end
    }
}

/// The claims in submission order, read from storage one at a time.
pub struct ClaimStream {
    reader: BufReader<File>,
    left: u64,
    _storage: Arc<Storage>,
}

impl Iterator for ClaimStream {
    type Item = Result<BlockClaim, &'static str>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let mut bytes = [0u8; CLAIM_BYTES];
        Some(match self.reader.read_exact(&mut bytes) {
            Ok(()) => BlockClaim::from_bytes(&bytes),
            Err(_) => Err("the claims' record is short"),
        })
    }
}

/// A value a run keeps in storage between its jobs (`docs/spec/orchestration.md`
/// §4.3): a node proof and its lists, from its job's end until its reader
/// starts, and a block's closing inputs and key, until the join closing it
/// starts. Written whole and read back whole; nothing of it stays in memory
/// between.
pub trait Stored: Sized + Send {
    fn store(&self, out: &mut dyn std::io::Write) -> io::Result<()>;
    fn restore(input: &mut dyn Read) -> io::Result<Self>;
}

/// Write `bytes` behind their length.
pub fn put_bytes(out: &mut dyn std::io::Write, bytes: &[u8]) -> io::Result<()> {
    out.write_all(&(bytes.len() as u64).to_le_bytes())?;
    out.write_all(bytes)
}

/// [`put_bytes`]'s reader.
pub fn get_bytes(input: &mut dyn Read) -> io::Result<Vec<u8>> {
    let mut len = [0u8; 8];
    input.read_exact(&mut len)?;
    let len = usize::try_from(u64::from_le_bytes(len))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "a stored length past memory"))?;
    let mut out = vec![0u8; len];
    input.read_exact(&mut out)?;
    Ok(out)
}

/// A run's node store: one file a stored value, under the run's storage,
/// removed as its reader takes it.
#[derive(Debug)]
pub struct NodeStore {
    dir: PathBuf,
    _storage: Arc<Storage>,
}

impl NodeStore {
    pub fn create(storage: &Arc<Storage>) -> io::Result<NodeStore> {
        let dir = storage.dir().join("nodes");
        fs::create_dir_all(&dir)?;
        Ok(NodeStore {
            dir,
            _storage: Arc::clone(storage),
        })
    }

    /// Store `value` as `name`.
    pub fn put<T: Stored>(&self, name: &str, value: &T) -> io::Result<()> {
        let file = File::create(self.dir.join(name))?;
        let mut out = std::io::BufWriter::new(file);
        value.store(&mut out)?;
        std::io::Write::flush(&mut out)
    }

    /// Take `name` back, removing it from storage.
    pub fn take<T: Stored>(&self, name: &str) -> io::Result<T> {
        let path = self.dir.join(name);
        let value = T::restore(&mut BufReader::new(File::open(&path)?))?;
        fs::remove_file(&path)?;
        Ok(value)
    }

    /// The values it holds.
    pub fn len(&self) -> io::Result<usize> {
        Ok(fs::read_dir(&self.dir)?.count())
    }

    pub fn is_empty(&self) -> io::Result<bool> {
        Ok(self.len()? == 0)
    }
}
