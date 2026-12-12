//! A walk over the conformance cases for the tests that record what the
//! active checker does on each, beside a block of the new checker.

use std::path::{Path, PathBuf};

use super::{CompilerLimits, check};
use crate::SourceInput;

/// The conformance cases `keep` selects, each a single file or a module
/// program's directory, in name order.
pub(super) fn conformance_cases(keep: impl Fn(&Path) -> bool) -> Vec<PathBuf> {
    cases_in("tests/conformance/cases", keep)
}

/// The entries of `directory`, a path below the repository root, that
/// `keep` keeps, in path order.
pub(super) fn cases_in(directory: &str, keep: impl Fn(&Path) -> bool) -> Vec<PathBuf> {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join(directory);
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&cases).expect("the cases directory reads") {
        let path = entry.expect("a case entry reads").path();
        if keep(&path) {
            found.push(path);
        }
    }
    found.sort();
    found
}

/// Checks one case as the compiler does, a module program's every entry
/// included, and gives the first refusal's text, or `None` where every check
/// accepts. What a recording saw meanwhile is the caller's to read.
pub(super) fn check_case(path: &Path) -> Option<String> {
    let limits = CompilerLimits::default();
    let mut refusal = None;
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
            if let Err(failure) = crate::check_module_program(&graph, &inputs, limits) {
                refusal = Some(failure.to_string());
            }
            for entry in graph.entries() {
                if let Err(failure) = crate::check_module_entry(
                    &graph,
                    &inputs,
                    crate::ModuleEntry::Named(entry.name()),
                    limits,
                ) {
                    refusal.get_or_insert(failure.to_string());
                }
            }
        }
    } else {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("case.wf");
        let bytes = std::fs::read(path).expect("a case reads");
        if let Err(failure) = check(&[SourceInput::new(name, &bytes)], limits) {
            refusal = Some(failure.to_string());
        }
    }
    refusal
}

/// `each` over every case, on as many threads as the host gives, in case
/// order.
pub(super) fn over_cases<T: Send>(
    cases: &[PathBuf],
    each: impl Fn(&Path) -> T + Sync,
) -> Vec<(PathBuf, T)> {
    let started = std::time::Instant::now();
    let results = if std::env::var("ASSIGNMENT").unwrap() == "parallel" {
        crate::in_parallel(cases, |case| (case.clone(), each(case)))
    } else {
        chunked_cases(cases, each)
    };
    let elapsed = started.elapsed();
    std::fs::write(
        std::path::PathBuf::from(std::env::var_os("TRACE_DIR").unwrap()).join("walk"),
        format!("case walk {elapsed:?} for {} cases\n", results.len()),
    ).unwrap();
    results
}

fn chunked_cases<T: Send>(
    cases: &[PathBuf],
    each: impl Fn(&Path) -> T + Sync,
) -> Vec<(PathBuf, T)> {
    let threads = std::thread::available_parallelism().map_or(4, usize::from);
    let chunk = cases.len().div_ceil(threads).max(1);
    let each = &each;
    std::thread::scope(|scope| {
        cases
            .chunks(chunk)
            .map(|chunk| {
                // As deep as the compiler driver's own stack: each thread
                // runs the same recursive checks.
                std::thread::Builder::new()
                    .stack_size(crate::WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        chunk
                            .iter()
                            .map(|case| (case.clone(), each(case)))
                            .collect::<Vec<_>>()
                    })
                    .expect("the host starts a checking thread")
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flat_map(|handle| handle.join().expect("a case's check does not panic"))
            .collect()
    })
}
