//! Persistent reuse of checked results and build products across
//! invocations [MOD-8].
//!
//! A record is addressed by the SHA-256 of its key material: every input the
//! producing computation read, in a canonical encoding, preceded by the
//! identity of the compiler that produced it. A read trusts a record only
//! when its framing and checksum hold and its stored key material equals the
//! requested material byte for byte, so a hash collision, a truncated write,
//! a record from another compiler or a corrupted file is a miss and the
//! computation runs again. A record is published by writing a temporary file
//! and renaming it into place, so a reader sees a complete record or none.
//! Deleting the directory, or a failed write, changes only the work a later
//! invocation performs, never a verdict.
//!
//! A record that holds a whole program's output, or one object of it, is
//! addressed by its slot instead: the identity of the program, of the
//! compiler and of the build options, without the source content. A new
//! record for a slot is published over the old one. An object's key material
//! holds what it was built from, which no longer matches any read of the old
//! record; a program's output holds the table of the source records it was
//! built from, which a read compares with its own records. The cache
//! therefore holds one such record for each program, option set, toolchain and
//! fragment name that has been built, and never one for each edit; a program
//! whose structure or options change leaves the slots of the old ones behind.
//! No record is ever deleted.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use sha2::{Digest, Sha256};

use super::{CompilationFailure, CompilerLimits, check_with_cache, check_with_proof_receipts};
use crate::SourceInput;
use crate::semantic::ProofReceipts;

/// Runtime hashing uses the host implementation behind a safe API; the
/// specification's constant-evaluation SHA-256 remains independent.
fn digest(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

/// The first bytes of every record.
const MAGIC: &[u8; 8] = b"WFCACHE1";

/// Distinguishes the temporary files of concurrent publications within one
/// process.
static PUBLICATIONS: AtomicU64 = AtomicU64::new(0);

/// The cache family of proof receipts [MOD-8].
const PROOF_RECEIPTS: &str = "proof-receipts";

/// One cache directory, scoped to the compiler that reads and writes it.
/// Checks running on several threads share one handle.
#[derive(Debug)]
pub struct BuildCache {
    root: PathBuf,
    compiler: [u8; 32],
    /// Proof receipts this handle found and recorded, for the build report,
    /// and the analyses no receipt stood for: with a key, and with none.
    receipts_reused: AtomicU64,
    receipts_recorded: AtomicU64,
    receipts_missed: AtomicU64,
    receipts_keyless: AtomicU64,
    /// Whether each verdict this handle already settled for exact inputs
    /// was an acceptance, by the digest of its key material: one
    /// invocation's checks consult each module's interface verdict once for
    /// every module whose closure holds it [MOD-8].
    settled: Mutex<HashMap<[u8; 32], bool>>,
}

impl Clone for BuildCache {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
            compiler: self.compiler,
            receipts_reused: AtomicU64::new(self.receipts_reused.load(Ordering::Relaxed)),
            receipts_recorded: AtomicU64::new(self.receipts_recorded.load(Ordering::Relaxed)),
            receipts_missed: AtomicU64::new(self.receipts_missed.load(Ordering::Relaxed)),
            receipts_keyless: AtomicU64::new(self.receipts_keyless.load(Ordering::Relaxed)),
            settled: Mutex::new(self.settled_verdicts().clone()),
        }
    }
}

impl BuildCache {
    /// Opens a cache directory, creating it when absent, for records of the
    /// compiler whose identity is `compiler`.
    ///
    /// # Errors
    ///
    /// Returns the I/O error that prevented creating the directory.
    pub fn open(root: &Path, compiler: [u8; 32]) -> std::io::Result<Self> {
        std::fs::create_dir_all(root)?;
        Ok(Self {
            root: root.to_path_buf(),
            compiler,
            receipts_reused: AtomicU64::new(0),
            receipts_recorded: AtomicU64::new(0),
            receipts_missed: AtomicU64::new(0),
            receipts_keyless: AtomicU64::new(0),
            settled: Mutex::new(HashMap::new()),
        })
    }

    /// Whether the verdict this handle settled for exactly `material` was
    /// an acceptance, when it settled one.
    pub(crate) fn settled(&self, material: &[u8]) -> Option<bool> {
        self.settled_verdicts().get(&digest(material)).copied()
    }

    /// Notes the verdict settled for exactly `material`.
    pub(crate) fn settle(&self, material: &[u8], accepted: bool) {
        self.settled_verdicts().insert(digest(material), accepted);
    }

    /// The settled verdicts. A thread that panicked while holding them left
    /// only complete insertions behind, so a poisoned lock is still read.
    fn settled_verdicts(&self) -> std::sync::MutexGuard<'_, HashMap<[u8; 32], bool>> {
        self.settled
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// How many analyses this handle's checks took from proof receipts, and
    /// how many accepted analyses they recorded [MOD-8]. A function's
    /// judgment, its permissions and each answer about how it accumulates are
    /// one analysis each.
    #[must_use]
    pub fn receipt_counts(&self) -> (u64, u64) {
        (
            self.receipts_reused.load(Ordering::Relaxed),
            self.receipts_recorded.load(Ordering::Relaxed),
        )
    }

    /// How many analyses this handle's checks ran afresh because no receipt
    /// stood for them [MOD-8]: those whose key had no usable receipt,
    /// and those that built no key.
    #[must_use]
    pub fn receipt_misses(&self) -> (u64, u64) {
        (
            self.receipts_missed.load(Ordering::Relaxed),
            self.receipts_keyless.load(Ordering::Relaxed),
        )
    }

    /// Keeps a batch's reads only if it had no receipts to publish.
    fn try_without_receipt_publication<T>(
        &self,
        check: impl FnOnce(&ReadOnlyProofReceipts<'_>) -> T,
    ) -> Option<T> {
        let receipts = ReadOnlyProofReceipts {
            cache: self,
            reused: AtomicU64::new(0),
            missed: AtomicU64::new(0),
            keyless: AtomicU64::new(0),
            publication_attempted: AtomicBool::new(false),
        };
        let result = check(&receipts);
        if receipts.publication_attempted.into_inner() {
            return None;
        }
        self.receipts_reused
            .fetch_add(receipts.reused.into_inner(), Ordering::Relaxed);
        self.receipts_missed
            .fetch_add(receipts.missed.into_inner(), Ordering::Relaxed);
        self.receipts_keyless
            .fetch_add(receipts.keyless.into_inner(), Ordering::Relaxed);
        Some(result)
    }

    /// The payload of the complete record of `family` whose key material is
    /// exactly `material`, when one is present.
    #[must_use]
    pub fn load(&self, family: &str, material: &[u8]) -> Option<Vec<u8>> {
        let scoped = self.scoped(material);
        let bytes = std::fs::read(self.record_path(family, &scoped)).ok()?;
        decode(&bytes, &scoped)
    }

    /// Publishes the record of `family` for `material`, replacing any record
    /// already published for it.
    ///
    /// # Errors
    ///
    /// Returns the I/O error that prevented the publication; no partial
    /// record is left under the record's name.
    pub fn store(&self, family: &str, material: &[u8], payload: &[u8]) -> std::io::Result<()> {
        let scoped = self.scoped(material);
        let path = self.record_path(family, &scoped);
        self.publish(family, &path, &scoped, &[payload])
    }

    /// The payload of the record held in `slot` of `family` when its key
    /// material is exactly `material`. A slot holding a record for other
    /// material, such as an object built from the program's previous sources,
    /// is a miss.
    #[must_use]
    pub fn load_slot(&self, family: &str, slot: &[u8], material: &[u8]) -> Option<Vec<u8>> {
        let scoped = self.scoped(material);
        let bytes = std::fs::read(self.slot_path(family, slot)).ok()?;
        decode(&bytes, &scoped)
    }

    /// Publishes the record for `material` in `slot` of `family`, replacing
    /// whatever record the slot held.
    ///
    /// # Errors
    ///
    /// Returns the I/O error that prevented the publication; no partial
    /// record is left under the slot's name.
    pub fn store_slot(
        &self,
        family: &str,
        slot: &[u8],
        material: &[u8],
        payload: &[u8],
    ) -> std::io::Result<()> {
        self.store_slot_parts(family, slot, material, &[payload])
    }

    /// Publishes the record for `material` in `slot` of `family` whose payload
    /// is `parts` one after the other. The encoder assembles the header and
    /// payload into a single buffer before writing the temporary record.
    ///
    /// # Errors
    ///
    /// Returns the I/O error that prevented the publication; no partial
    /// record is left under the slot's name.
    pub fn store_slot_parts(
        &self,
        family: &str,
        slot: &[u8],
        material: &[u8],
        parts: &[&[u8]],
    ) -> std::io::Result<()> {
        let scoped = self.scoped(material);
        self.publish(family, &self.slot_path(family, slot), &scoped, parts)
    }

    /// Writes a record to a temporary file and renames it over `path`.
    fn publish(
        &self,
        family: &str,
        path: &Path,
        scoped: &[u8],
        payload: &[&[u8]],
    ) -> std::io::Result<()> {
        let directory = self.root.join(family);
        std::fs::create_dir_all(&directory)?;
        let temporary = directory.join(format!(
            ".{}-{}.partial",
            std::process::id(),
            PUBLICATIONS.fetch_add(1, Ordering::Relaxed)
        ));
        let written = std::fs::write(&temporary, encode(scoped, payload))
            .and_then(|()| std::fs::rename(&temporary, path));
        if written.is_err() {
            let _ = std::fs::remove_file(&temporary);
        }
        written
    }

    /// A directory of this cache for a tool that keeps its own
    /// content-addressed store, such as LLVM's ThinLTO object cache, created
    /// when absent.
    ///
    /// # Errors
    ///
    /// Returns the I/O error that prevented creating the directory.
    pub fn area(&self, name: &str) -> std::io::Result<PathBuf> {
        let area = self.root.join(name);
        std::fs::create_dir_all(&area)?;
        Ok(area)
    }

    /// The key material with the compiler identity in front of it: every
    /// record is the product of one exact compiler.
    fn scoped(&self, material: &[u8]) -> Vec<u8> {
        let mut scoped = Vec::with_capacity(material.len() + 42);
        scoped.extend_from_slice(b"compiler ");
        scoped.extend_from_slice(&self.compiler);
        scoped.push(b'\n');
        scoped.extend_from_slice(material);
        scoped
    }

    fn record_path(&self, family: &str, scoped: &[u8]) -> PathBuf {
        self.root.join(family).join(hex(&digest(scoped)))
    }

    /// The file of a slot: named by the compiler's identity and the slot
    /// alone, so every record the slot ever holds replaces the one before.
    fn slot_path(&self, family: &str, slot: &[u8]) -> PathBuf {
        let mut named = b"slot\n".to_vec();
        named.extend_from_slice(slot);
        self.record_path(family, &self.scoped(&named))
    }
}

/// [MOD-8] a check's proof receipts live in its build cache, each record
/// keyed by the complete canonical inputs of one function's analysis.
impl crate::semantic::ProofReceipts for BuildCache {
    fn load(&self, key: &[u8]) -> Option<Vec<u8>> {
        let receipt = BuildCache::load(self, PROOF_RECEIPTS, key);
        if receipt.is_some() {
            self.receipts_reused.fetch_add(1, Ordering::Relaxed);
        }
        receipt
    }

    fn store(&self, key: &[u8], receipt: &[u8]) {
        // A failed publication costs only a later analysis.
        if BuildCache::store(self, PROOF_RECEIPTS, key, receipt).is_ok() {
            self.receipts_recorded.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn missed(&self, keyed: bool) {
        if keyed {
            self.receipts_missed.fetch_add(1, Ordering::Relaxed);
        } else {
            self.receipts_keyless.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// Workers read the same receipts and keep their counts apart until they all
/// finish. A worker cannot publish a receipt for another worker to read.
struct ReadOnlyProofReceipts<'cache> {
    cache: &'cache BuildCache,
    reused: AtomicU64,
    missed: AtomicU64,
    keyless: AtomicU64,
    publication_attempted: AtomicBool,
}

impl crate::semantic::ProofReceipts for ReadOnlyProofReceipts<'_> {
    fn load(&self, key: &[u8]) -> Option<Vec<u8>> {
        let receipt = self.cache.load(PROOF_RECEIPTS, key);
        if receipt.is_some() {
            self.reused.fetch_add(1, Ordering::Relaxed);
        }
        receipt
    }

    fn store(&self, _key: &[u8], _receipt: &[u8]) {
        self.publication_attempted.store(true, Ordering::Relaxed);
    }

    fn missed(&self, keyed: bool) {
        if keyed {
            self.missed.fetch_add(1, Ordering::Relaxed);
        } else {
            self.keyless.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// Holds one input's turn on the shared cache, including inputs that never
/// reach the cache. Completion passes from one input to the next in order.
struct OrderedProofReceipts<'a> {
    cache: &'a BuildCache,
    predecessor: &'a OnceLock<()>,
    complete: &'a OnceLock<()>,
}

impl Drop for OrderedProofReceipts<'_> {
    fn drop(&mut self) {
        self.predecessor.wait();
        self.complete
            .set(())
            .expect("each receipt input completes once");
    }
}

impl ProofReceipts for OrderedProofReceipts<'_> {
    fn load(&self, key: &[u8]) -> Option<Vec<u8>> {
        self.predecessor.wait();
        ProofReceipts::load(self.cache, key)
    }

    fn store(&self, key: &[u8], receipt: &[u8]) {
        self.predecessor.wait();
        ProofReceipts::store(self.cache, key, receipt);
    }

    fn missed(&self, keyed: bool) {
        self.predecessor.wait();
        ProofReceipts::missed(self.cache, keyed);
    }
}

/// Checks separate single-source programs with overlapping preparation and
/// ordered access to one writable receipt cache. The caller excludes outside
/// writes until the batch returns.
#[doc(hidden)]
pub fn check_ordered_receipt_batch(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
) -> Vec<Result<(), CompilationFailure>> {
    let completion: Vec<_> = std::iter::once(OnceLock::from(()))
        .chain(std::iter::repeat_with(OnceLock::new).take(inputs.len()))
        .collect();
    let turns: Vec<_> = inputs.iter().zip(completion.windows(2)).collect();
    // in_parallel claims inputs by increasing index. A worker waiting here
    // holds no cache lock, and its predecessor was already claimed. Even a
    // rejection or panic drops its turn and releases its successor in order.
    crate::in_parallel(&turns, |&(input, slots)| {
        let receipts = OrderedProofReceipts {
            cache,
            predecessor: &slots[0],
            complete: &slots[1],
        };
        check_with_proof_receipts(std::slice::from_ref(input), limits, &receipts)
    })
}

#[cfg(test)]
mod ordered_receipt_tests {
    use std::panic::catch_unwind;
    use std::sync::mpsc::{RecvTimeoutError, channel};
    use std::time::Duration;

    use super::super::tests::CacheDirectory;
    use super::{OnceLock, OrderedProofReceipts, ProofReceipts};

    #[test]
    fn a_receipt_reader_waits_for_its_predecessor() {
        let directory = CacheDirectory::new("receipt-turn-reader");
        let cache = directory.open();
        let start = OnceLock::from(());
        let published = OnceLock::new();
        let read = OnceLock::new();
        let publisher = OrderedProofReceipts {
            cache: &cache,
            predecessor: &start,
            complete: &published,
        };
        let reader = OrderedProofReceipts {
            cache: &cache,
            predecessor: &published,
            complete: &read,
        };
        let (preparing, preparation_started) = channel();
        let (result, observed) = channel();
        std::thread::scope(|scope| {
            scope.spawn(move || {
                preparing.send(()).expect("announce prepared input");
                result
                    .send(reader.load(b"key"))
                    .expect("report loaded receipt");
            });
            preparation_started.recv().expect("reader started");
            let premature = observed.recv_timeout(Duration::from_millis(25));
            publisher.store(b"key", b"receipt");
            drop(publisher);
            assert_eq!(premature, Err(RecvTimeoutError::Timeout));
            assert_eq!(
                observed.recv().expect("reader finishes").as_deref(),
                Some(&b"receipt"[..])
            );
        });
        assert_eq!(cache.receipt_counts(), (1, 1));
        assert_eq!(read.get(), Some(&()));
    }

    #[test]
    fn an_unwinding_receipt_input_releases_its_successor_in_order() {
        let directory = CacheDirectory::new("receipt-turn-unwind");
        let cache = directory.open();
        let start = OnceLock::from(());
        let before = OnceLock::new();
        let after = OnceLock::new();
        let end = OnceLock::new();
        let previous = OrderedProofReceipts {
            cache: &cache,
            predecessor: &start,
            complete: &before,
        };
        let panicking = OrderedProofReceipts {
            cache: &cache,
            predecessor: &before,
            complete: &after,
        };
        let (began, entered) = channel();
        let (caught, completed) = channel();
        std::thread::scope(|scope| {
            scope.spawn(move || {
                let error = catch_unwind(move || {
                    let _turn = panicking;
                    began.send(()).expect("announce panicking input");
                    panic!("receipt input panic");
                })
                .expect_err("the input's panic escapes");
                caught.send(error).expect("report original panic");
            });
            entered.recv().expect("panicking input starts");
            let premature = completed.recv_timeout(Duration::from_millis(25));
            drop(previous);
            assert!(matches!(premature, Err(RecvTimeoutError::Timeout)));
            let error = completed.recv().expect("unwind finishes");
            assert_eq!(error.downcast_ref::<&str>(), Some(&"receipt input panic"));
        });
        assert_eq!(after.get(), Some(&()), "unwind completed the turn");
        let next = OrderedProofReceipts {
            cache: &cache,
            predecessor: &after,
            complete: &end,
        };
        next.missed(false);
        drop(next);
        assert_eq!(end.get(), Some(&()));
        assert_eq!(cache.receipt_misses(), (0, 1));
    }
}

/// Checks each single-source input as its own program for the receipt corpus
/// test. The caller keeps the cache free of outside writes until this returns.
/// A batch that would publish receipts runs in input order on the writable
/// cache, so each input can read what the preceding inputs recorded.
#[doc(hidden)]
pub fn check_receipt_batch(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
) -> Vec<Result<(), CompilationFailure>> {
    check_receipt_batch_using(inputs, limits, cache, || {})
}

pub(super) fn check_receipt_batch_using(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
    mut retry_progress: impl FnMut(),
) -> Vec<Result<(), CompilationFailure>> {
    if let Some(results) = cache.try_without_receipt_publication(|receipts| {
        crate::in_parallel(inputs, |input| {
            check_with_proof_receipts(std::slice::from_ref(input), limits, receipts)
        })
    }) {
        return results;
    }
    retry_progress();
    inputs
        .iter()
        .map(|input| {
            let result = check_with_cache(std::slice::from_ref(input), limits, cache);
            retry_progress();
            result
        })
        .collect()
}

/// The identity of the running compiler: the SHA-256 of its executable.
///
/// A record another build of the compiler wrote is never read as this one's.
/// Inputs discovered at run time belong in their consumers' keys as well:
/// emitted LLVM modules include the host toolchain's probed forms, and native
/// objects include the host compiler's identity.
///
/// # Errors
///
/// Returns the I/O error that prevented reading the executable.
pub fn running_compiler_identity() -> std::io::Result<[u8; 32]> {
    let executable = std::env::current_exe()?;
    Ok(digest(&std::fs::read(executable)?))
}

/// The SHA-256 of `bytes`, for key material built from inputs too large to
/// repeat in every record, such as a runtime unit set.
#[must_use]
pub fn content_digest(bytes: &[u8]) -> [u8; 32] {
    digest(bytes)
}

/// Lowercase hexadecimal of a digest, a record's file name.
fn hex(bytes: &[u8]) -> String {
    use core::fmt::Write;
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let _ = write!(text, "{byte:02x}");
    }
    text
}

fn encode(material: &[u8], parts: &[&[u8]]) -> Vec<u8> {
    let length = parts.iter().map(|part| part.len()).sum::<usize>();
    let mut bytes = Vec::with_capacity(MAGIC.len() + 16 + material.len() + length + 32);
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&(material.len() as u64).to_le_bytes());
    bytes.extend_from_slice(material);
    bytes.extend_from_slice(&(length as u64).to_le_bytes());
    for part in parts {
        bytes.extend_from_slice(part);
    }
    let checksum = digest(&bytes);
    bytes.extend_from_slice(&checksum);
    bytes
}

fn decode(bytes: &[u8], material: &[u8]) -> Option<Vec<u8>> {
    let (body, checksum) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
    if digest(body) != checksum {
        return None;
    }
    let body = body.strip_prefix(MAGIC.as_slice())?;
    let (stored, body) = length_prefixed(body)?;
    if stored != material {
        return None;
    }
    let (payload, rest) = length_prefixed(body)?;
    rest.is_empty().then(|| payload.to_vec())
}

fn length_prefixed(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let (length, rest) = bytes.split_at_checked(8)?;
    let length = usize::try_from(u64::from_le_bytes(length.try_into().ok()?)).ok()?;
    rest.split_at_checked(length)
}

/// The fields of one record payload, each length-prefixed so no field's bytes
/// can be mistaken for another's.
#[derive(Default)]
pub(crate) struct Fields {
    bytes: Vec<u8>,
}

impl Fields {
    pub(crate) fn push(&mut self, field: &[u8]) -> &mut Self {
        self.bytes
            .extend_from_slice(&(field.len() as u64).to_le_bytes());
        self.bytes.extend_from_slice(field);
        self
    }

    pub(crate) fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// The fields of `bytes` in order, or `None` when they are not exactly a
    /// sequence of complete fields.
    pub(crate) fn parse(mut bytes: &[u8]) -> Option<Vec<&[u8]>> {
        let mut fields = Vec::new();
        while !bytes.is_empty() {
            let (field, rest) = length_prefixed(bytes)?;
            fields.push(field);
            bytes = rest;
        }
        Some(fields)
    }
}

#[cfg(test)]
mod tests {
    use super::BuildCache;

    #[test]
    fn runtime_sha256_preserves_published_vectors_and_constant_identity() {
        assert_eq!(
            super::hex(&super::digest(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let million = vec![b'a'; 1_000_000];
        assert_eq!(
            super::hex(&super::digest(&million)),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
        // Every short padding boundary and the actual specification bytes
        // must match the independently maintained constant implementation.
        let bytes = (0..=255).collect::<Vec<u8>>();
        for length in 0..=bytes.len() {
            assert_eq!(
                super::digest(&bytes[..length]),
                crate::spec::sha256::digest(&bytes[..length])
            );
        }
        let specification = crate::spec::ACTIVE_KERNEL_SPEC_BYTES;
        assert_eq!(
            super::digest(specification),
            crate::spec::sha256::digest(specification)
        );
    }

    fn directory(name: &str) -> std::path::PathBuf {
        let path = std::env::temp_dir().join(format!(
            "whitefoot-cache-test-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        path
    }

    #[test]
    fn a_record_is_read_back_only_for_its_exact_material_and_compiler() {
        let root = directory("exact");
        let cache = BuildCache::open(&root, [1; 32]).expect("open");
        cache.store("family", b"key", b"payload").expect("store");
        assert_eq!(
            cache.load("family", b"key").as_deref(),
            Some(&b"payload"[..])
        );
        assert_eq!(cache.load("family", b"other"), None);
        assert_eq!(cache.load("other", b"key"), None);
        let other_compiler = BuildCache::open(&root, [2; 32]).expect("open");
        assert_eq!(other_compiler.load("family", b"key"), None);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_corrupted_or_truncated_record_is_a_miss() {
        let root = directory("corrupt");
        let cache = BuildCache::open(&root, [3; 32]).expect("open");
        cache.store("family", b"key", b"payload").expect("store");
        let record = std::fs::read_dir(root.join("family"))
            .expect("family directory")
            .map(|entry| entry.expect("entry").path())
            .next()
            .expect("one record");
        let mut bytes = std::fs::read(&record).expect("read");
        let middle = bytes.len() / 2;
        bytes[middle] ^= 0xff;
        std::fs::write(&record, &bytes).expect("corrupt");
        assert_eq!(cache.load("family", b"key"), None);
        std::fs::write(&record, &bytes[..bytes.len() / 3]).expect("truncate");
        assert_eq!(cache.load("family", b"key"), None);
        cache
            .store("family", b"key", b"payload")
            .expect("republish");
        assert_eq!(
            cache.load("family", b"key").as_deref(),
            Some(&b"payload"[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The files of one family directory, temporary files excluded.
    fn records(root: &std::path::Path, family: &str) -> Vec<std::path::PathBuf> {
        std::fs::read_dir(root.join(family))
            .expect("family directory")
            .map(|entry| entry.expect("entry").path())
            .filter(|path| {
                !path
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with('.'))
            })
            .collect()
    }

    #[test]
    fn a_new_record_replaces_the_one_its_slot_held() {
        let root = directory("slot-replaced");
        let cache = BuildCache::open(&root, [4; 32]).expect("open");
        cache
            .store_slot("family", b"program", b"sources 1", b"first")
            .expect("store");
        assert_eq!(
            cache
                .load_slot("family", b"program", b"sources 1")
                .as_deref(),
            Some(&b"first"[..])
        );
        cache
            .store_slot("family", b"program", b"sources 2", b"second")
            .expect("store");
        assert_eq!(records(&root, "family").len(), 1);
        assert_eq!(cache.load_slot("family", b"program", b"sources 1"), None);
        assert_eq!(
            cache
                .load_slot("family", b"program", b"sources 2")
                .as_deref(),
            Some(&b"second"[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A record published from parts reads back as the one payload their
    /// bytes make, empty parts and a slot's replaced record included, and
    /// bytes that join to the same payload are the same record.
    #[test]
    fn a_record_published_from_parts_reads_back_as_their_bytes_joined() {
        let root = directory("slot-parts");
        let cache = BuildCache::open(&root, [8; 32]).expect("open");
        cache
            .store_slot_parts("family", b"program", b"material", &[b"head ", b"", b"body"])
            .expect("store");
        assert_eq!(
            cache
                .load_slot("family", b"program", b"material")
                .as_deref(),
            Some(&b"head body"[..])
        );
        let first = std::fs::read(records(&root, "family").remove(0)).expect("read");
        cache
            .store_slot("family", b"program", b"material", b"head body")
            .expect("store");
        assert_eq!(
            std::fs::read(records(&root, "family").remove(0)).expect("read"),
            first,
            "one payload, however it was split"
        );
        cache
            .store_slot_parts("family", b"program", b"material", &[])
            .expect("store");
        assert_eq!(
            cache
                .load_slot("family", b"program", b"material")
                .as_deref(),
            Some(&b""[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn slots_of_different_programs_and_families_are_kept_apart() {
        let root = directory("slot-apart");
        let cache = BuildCache::open(&root, [5; 32]).expect("open");
        cache
            .store_slot("family", b"one", b"material", b"first")
            .expect("store");
        cache
            .store_slot("family", b"two", b"material", b"second")
            .expect("store");
        cache
            .store_slot("other", b"one", b"material", b"third")
            .expect("store");
        assert_eq!(records(&root, "family").len(), 2);
        assert_eq!(
            cache.load_slot("family", b"one", b"material").as_deref(),
            Some(&b"first"[..])
        );
        assert_eq!(
            cache.load_slot("family", b"two", b"material").as_deref(),
            Some(&b"second"[..])
        );
        assert_eq!(
            cache.load_slot("other", b"one", b"material").as_deref(),
            Some(&b"third"[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_slot_of_another_compiler_is_neither_read_nor_replaced() {
        let root = directory("slot-compiler");
        let first = BuildCache::open(&root, [6; 32]).expect("open");
        let second = BuildCache::open(&root, [7; 32]).expect("open");
        first
            .store_slot("family", b"program", b"material", b"first")
            .expect("store");
        assert_eq!(second.load_slot("family", b"program", b"material"), None);
        second
            .store_slot("family", b"program", b"material", b"second")
            .expect("store");
        assert_eq!(records(&root, "family").len(), 2);
        assert_eq!(
            first
                .load_slot("family", b"program", b"material")
                .as_deref(),
            Some(&b"first"[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_corrupted_or_truncated_slot_is_a_miss_and_the_next_store_replaces_it() {
        let root = directory("slot-corrupt");
        let cache = BuildCache::open(&root, [8; 32]).expect("open");
        cache
            .store_slot("family", b"program", b"material", b"payload")
            .expect("store");
        let record = records(&root, "family").pop().expect("one record");
        let mut bytes = std::fs::read(&record).expect("read");
        let middle = bytes.len() / 2;
        bytes[middle] ^= 0xff;
        std::fs::write(&record, &bytes).expect("corrupt");
        assert_eq!(cache.load_slot("family", b"program", b"material"), None);
        std::fs::write(&record, &bytes[..bytes.len() / 3]).expect("truncate");
        assert_eq!(cache.load_slot("family", b"program", b"material"), None);
        cache
            .store_slot("family", b"program", b"material", b"payload")
            .expect("republish");
        assert_eq!(records(&root, "family").len(), 1);
        assert_eq!(
            cache
                .load_slot("family", b"program", b"material")
                .as_deref(),
            Some(&b"payload"[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }
}
