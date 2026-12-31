//! Every analysis an accepted program's check runs is one a proof receipt
//! can stand for [MOD-8].
//!
//! A receipt is found by a key built from what the analysis reads, so a
//! function whose key cannot be built, or whose key carries something the
//! analysis does not read, such as the path a host spelled its source by, is
//! analyzed afresh on every later check. Nothing about a verdict shows that,
//! so this test reads it from the cache's own counts, across every case the
//! conformance corpus declares accepted: it checks each case once into an
//! empty cache, and then again under other display paths against a cache
//! that holds only the proof receipts the first check recorded, so that no
//! module or composition verdict lets the second check skip its analyses.
//! The second check must run no analysis afresh, and in both checks every
//! entry the case's module graph names must be accepted: a composition the
//! front end rejects comes back from `entry_verdict` as a verdict, not as an
//! error, so each verdict's outcome is read.
//!
//! With `WHITEFOOT_CONFORMANCE_SHARD=INDEX/COUNT` the test takes every
//! COUNT-th accepted case from the INDEX-th, so that the walk parts of
//! the gate run each accepted case once between them; unset it takes them all.
//!
//! What it cannot see is a key that changes only when the unit's dense
//! numbering changes, since both checks read the same bytes; the compiler's
//! own tests of the key's spelling cover that.

use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use whitefoot::{
    BuildCache, CheckOutcome, CompilerLimits, ModuleEntry, SourceInput,
    check_module_program_with_cache, check_with_cache, discover_module_sources, entry_verdict,
    form_module_program_graph,
};

use crate::conformance::corpus::{self, Case, Expectation};

/// The cache directory family that holds proof receipts, the one family the
/// second check is given.
const PROOF_RECEIPTS: &str = "proof-receipts";

/// How one spelling of a case's paths is checked.
#[derive(Clone, Copy)]
enum Spelling {
    /// The paths as the corpus reader names them.
    AsRead,
    /// Every host path through its parent and back, and every display path
    /// a host path.
    Elsewhere,
}

/// Checks `case` through `cache`, a one-record case by the cached check and
/// a module-form case by the cached program check and then each named
/// entry's composition, as a build does. Panics on a failure: every case
/// here is declared accepted.
fn check(case: &Case, cache: &BuildCache, spelling: Spelling) {
    let limits = CompilerLimits::default();
    let Some(root) = case.module_root() else {
        let source = case.source();
        let logical = case.logical_path();
        let display = corpus::corpus_directory()
            .join("cases")
            .join(&logical)
            .display()
            .to_string();
        let input = match spelling {
            Spelling::AsRead => SourceInput::new(&logical, &source),
            Spelling::Elsewhere => SourceInput::from_host_path(&logical, &display, &source),
        };
        if let Err(failure) = check_with_cache(&[input], limits, cache) {
            panic!("{}: {failure}", case.id);
        }
        return;
    };
    let root = match spelling {
        Spelling::AsRead => root,
        Spelling::Elsewhere => {
            let name = root.file_name().expect("a case directory has a name");
            root.join("..").join(name)
        }
    };
    check_module_case(&case.id, &root, cache, limits);
}

/// Checks the module program at `root` and then every entry its graph names,
/// panicking, with `id`, the entry's name and the rendered diagnostic, on a
/// check that fails or on an entry that is rejected.
fn check_module_case(id: &str, root: &Path, cache: &BuildCache, limits: CompilerLimits) {
    let graph = form_module_program_graph(&root.join("modules.wfg"), limits)
        .unwrap_or_else(|failure| panic!("{id}: {failure:?}"));
    let sources = discover_module_sources(root, &graph)
        .unwrap_or_else(|failure| panic!("{id}: {failure}"));
    let inputs = sources
        .iter()
        .map(|source| {
            SourceInput::from_host_path(&source.logical_path, &source.display_path, &source.bytes)
                .in_module(source.module, source.role)
        })
        .collect::<Vec<_>>();
    if let Err(failure) = check_module_program_with_cache(&graph, &inputs, limits, cache) {
        panic!("{id}: {failure}");
    }
    for entry in graph.entries() {
        let name = entry.name();
        let verdict = entry_verdict(
            &graph,
            &inputs,
            ModuleEntry::Named(name),
            limits,
            Some(cache),
            &[],
        )
        .unwrap_or_else(|failure| panic!("{id}: entry {name} check failed: {failure}"));
        match verdict.outcome() {
            CheckOutcome::Accepted { .. } => {}
            CheckOutcome::Rejected { failure, .. } => {
                panic!("{id}: entry {name} rejected\n{failure}");
            }
        }
    }
}

/// Copies the proof receipts of the cache at `from` into `to`.
fn copy_receipts(from: &Path, to: &Path) {
    let source = from.join(PROOF_RECEIPTS);
    let target = to.join(PROOF_RECEIPTS);
    std::fs::create_dir_all(&target).expect("the receipt family directory is created");
    let Ok(records) = std::fs::read_dir(&source) else {
        return;
    };
    for record in records {
        let record = record.expect("a receipt record is listed").path();
        let name = record.file_name().expect("a record has a name");
        std::fs::copy(&record, target.join(name)).expect("a receipt record is copied");
    }
}

/// What the second check of one case did with the receipts the first left.
struct Coverage {
    id: String,
    /// Analyses the first check ran afresh.
    first: u64,
    /// Analyses the second check took from receipts.
    reused: u64,
    /// Analyses the second check ran afresh with a key, and with none.
    missed: (u64, u64),
}

fn coverage(case: &Case, directory: &Path) -> Coverage {
    let (first, second) = (directory.join("first"), directory.join("second"));
    let cache = BuildCache::open(&first, [0x5b; 32]).expect("the first cache opens");
    check(case, &cache, Spelling::AsRead);
    let (missed, keyless) = cache.receipt_misses();
    copy_receipts(&first, &second);
    let cache = BuildCache::open(&second, [0x5b; 32]).expect("the second cache opens");
    check(case, &cache, Spelling::Elsewhere);
    let _ = std::fs::remove_dir_all(directory);
    Coverage {
        id: case.id.clone(),
        first: missed + keyless,
        reused: cache.receipt_counts().0,
        missed: cache.receipt_misses(),
    }
}

/// A rejected entry fails the coverage check, even after an accepted one.
///
/// No accepted case in the corpus names a rejected entry, so the full walk
/// below cannot show that its entry loop reads each verdict. This builds the
/// one module program that can: the rejected `STOR-8` case's records under a
/// graph whose first entry accepts the function that the second, `no_heap`,
/// entry rejects. It runs one small program through `check_module_case`, the
/// helper both passes of the walk use, and costs one module check and two
/// entry compositions.
#[test]
#[should_panic(expected = "stor8-neg-entry-closure-allocates: entry small rejected")]
fn fails_when_a_named_entry_is_rejected() {
    let case = corpus::load()
        .into_iter()
        .find(|case| case.id == "stor8-neg-entry-closure-allocates")
        .expect("the composition rejection case is in the manifest");
    let source = case.module_root().expect("the case has a module graph");
    let directory = crate::programs::support::fixture_directory();
    let root = directory.path().join("program");
    std::fs::create_dir(&root).expect("create the module program directory");
    for record in ["module.wfm", "main.wf"] {
        std::fs::copy(source.join(record), root.join(record)).expect("copy the module record");
    }
    // The first entry accepts the same function that the second rejects.
    std::fs::write(
        root.join("modules.wfg"),
        "pkg: [std::process];\n\n\
         entry ordinary = pkg::main;\n\n\
         entry small = pkg::main {\n  no_heap;\n}\n",
    )
    .expect("write the two-entry module graph");
    let cache = BuildCache::open(&directory.path().join("cache"), [0x5b; 32])
        .expect("the receipt cache opens");
    check_module_case(&case.id, &root, &cache, CompilerLimits::default());
}

/// [MOD-8] every analysis of every accepted case builds a key that ignores
/// the display path, so a check under other paths takes each analysis from
/// the receipt an earlier check recorded.
#[test]
fn every_accepted_analysis_is_taken_from_its_receipt_under_other_paths() {
    // Every accepted case, or the part of them `WHITEFOOT_CONFORMANCE_SHARD`
    // names (`corpus::shard`), as the conformance walk's part of the cases.
    let cases = corpus::shard(
        corpus::load()
            .into_iter()
            .filter(|case| matches!(case.expect, Expectation::Accept | Expectation::Run(_))),
    );
    let directory =
        std::env::temp_dir().join(format!("whitefoot-receipt-coverage-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    let next = AtomicUsize::new(0);
    let results = Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(case) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let result = coverage(case, &directory.join(&case.id));
                    results.lock().expect("no worker panicked").push(result);
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&directory);
    let mut results = results.into_inner().expect("no worker panicked");
    results.sort_by(|left, right| left.id.cmp(&right.id));
    assert_eq!(results.len(), cases.len(), "every case was checked");
    let mut reports = Vec::new();
    for result in &results {
        if result.missed != (0, 0) {
            reports.push(format!(
                "  {}: {} analyses ran afresh under other paths, {} of them with no key",
                result.id,
                result.missed.0 + result.missed.1,
                result.missed.1
            ));
        } else if result.first > 0 && result.reused == 0 {
            reports.push(format!(
                "  {}: the second check took no analysis from a receipt",
                result.id
            ));
        }
    }
    let (first, reused) = results.iter().fold((0, 0), |(first, reused), result| {
        (first + result.first, reused + result.reused)
    });
    println!(
        "receipt coverage: {} accepted cases, {first} analyses afresh, then {reused} from receipts",
        results.len()
    );
    for report in &reports {
        println!("{report}");
    }
    assert!(
        reports.is_empty(),
        "{} of {} accepted cases analyzed afresh what a receipt should stand for",
        reports.len(),
        results.len()
    );
    assert!(reused > 0, "the corpus exercised reuse");
}

#[test]
fn cursor_receipt_probe() {
    let cases = corpus::load();
    for id in ["ref1-pos-wildcard-range-descent", "ref4-pos-loop-cursor-length-kept-across-a-field-write"] {
        let case = cases.iter().find(|case| case.id == id).unwrap();
        let directory = crate::programs::support::fixture_directory();
        let result = coverage(case, &directory.path().join(id));
        assert_eq!(result.missed, (0, 0), "{id}");
        assert!(result.reused > 0);
    }
}
