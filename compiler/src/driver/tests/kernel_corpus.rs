//! One check of every conformance case with the new checker's recordings on,
//! shared by the tests that read them: the relation formation (C5) and the
//! state (C2) each beside the active checker, which stays the acceptance
//! path. These tests read only what the recordings saw, never the verdict.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use super::{CompilerLimits, check};
use crate::SourceInput;
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations};
use crate::semantic::kernel::state::recording::{Recording as States, StateRecord};

/// What one case's check recorded.
pub(super) struct CaseRecords {
    pub(super) case: PathBuf,
    pub(super) relations: Vec<FormationRecord>,
    pub(super) states: Vec<StateRecord>,
}

/// Every conformance case, each a single file or a module program's
/// directory, checked once per test process.
pub(super) fn corpus() -> &'static [CaseRecords] {
    static CORPUS: OnceLock<Vec<CaseRecords>> = OnceLock::new();
    CORPUS.get_or_init(walk)
}

fn cases() -> Vec<PathBuf> {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/cases");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&cases).expect("the cases directory reads") {
        let path = entry.expect("a case entry reads").path();
        if path.is_dir() || path.extension().is_some_and(|extension| extension == "wf") {
            found.push(path);
        }
    }
    found.sort();
    found
}

fn walk() -> Vec<CaseRecords> {
    let cases = cases();
    let threads = std::thread::available_parallelism().map_or(4, usize::from);
    let chunk = cases.len().div_ceil(threads).max(1);
    std::thread::scope(|scope| {
        cases
            .chunks(chunk)
            .map(|chunk| {
                // As deep as the compiler driver's own stack: each thread
                // runs the same recursive checks.
                std::thread::Builder::new()
                    .stack_size(crate::WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || chunk.iter().map(|case| case_records(case)).collect::<Vec<_>>())
                    .expect("the host starts a checking thread")
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flat_map(|handle| handle.join().expect("a case's check does not panic"))
            .collect()
    })
}

/// Everything one case's check records.
fn case_records(path: &Path) -> CaseRecords {
    let limits = CompilerLimits::default();
    let relations = Relations::start();
    let states = States::start();
    if path.is_dir() {
        if let Ok(graph) = crate::form_module_program_graph(&path.join("modules.wfg"), limits)
            && let Ok(sources) = crate::discover_module_sources(path, &graph)
        {
            let inputs = sources
                .iter()
                .map(|source| {
                    SourceInput::new(&source.logical_path, &source.bytes)
                        .in_module(source.module, source.role)
                })
                .collect::<Vec<_>>();
            let _ = crate::check_module_program(&graph, &inputs, limits);
            for entry in graph.entries() {
                let _ = crate::check_module_entry(
                    &graph,
                    &inputs,
                    crate::ModuleEntry::Named(entry.name()),
                    limits,
                );
            }
        }
    } else {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("case.wf");
        let bytes = std::fs::read(path).expect("a case reads");
        let _ = check(&[SourceInput::new(name, &bytes)], limits);
    }
    let (states, _) = states.finish();
    CaseRecords {
        case: path.to_path_buf(),
        relations: relations.finish(),
        states,
    }
}

/// [STATE-1] the state answers for every form: for every function of every
/// conformance case that builds an analysis phase, at any instance, the
/// state forms, gives a value for every value and place, a value for each
/// binding and parameter a relation could read at each proof instruction,
/// and the facts where each block begins, and passes its own checks.
#[test]
fn the_state_builds_for_every_form_of_the_corpus() {
    let mut formed = 0_usize;
    let mut failures = Vec::new();
    for case in corpus() {
        for record in &case.states {
            match &record.outcome {
                Ok(()) => formed += 1,
                Err(failure) => failures.push(format!(
                    "{}\t{}\t{}",
                    case.case
                        .file_name()
                        .and_then(|name| name.to_str())
                        .unwrap_or("?"),
                    record.function,
                    failure.0
                )),
            }
        }
    }
    failures.sort();
    failures.dedup();
    // Each kind of failure once, its numbers masked, with how many functions
    // fail that way and the first of them, so that one kind hides no other.
    let mut kinds = std::collections::BTreeMap::<String, (usize, &String)>::new();
    for failure in &failures {
        let kind = failure
            .rsplit('\t')
            .next()
            .unwrap_or_default()
            .chars()
            .map(|character| if character.is_ascii_digit() { '#' } else { character })
            .collect::<String>();
        kinds.entry(kind).or_insert((0, failure)).0 += 1;
    }
    assert!(
        failures.is_empty(),
        "{} functions' states fail ({formed} form), in {} kinds, the first 40 each with its count and first function:\n{}",
        failures.len(),
        kinds.len(),
        kinds
            .values()
            .take(40)
            .map(|(count, first)| format!("{count}\t{first}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(formed > 3000, "the corpus reaches functions: {formed}");
}
