//! Every accepted source outside the program corpus generates code in every
//! overlap lowering: accept-only conformance cases, the codegen cases and
//! the single-file research probes the checker accepts.
//!
//! Acceptance is the front end's verdict, and a compiler limitation is never
//! a source verdict, so an accepted source that stops in lowering is a gap
//! of the generation path.

use std::path::{Path, PathBuf};

use crate::{CallGrain, CompilerLimits, OverlapLowering, RecursionBudget, SourceInput};

const MODES: [OverlapLowering; 6] = [
    OverlapLowering::Off,
    OverlapLowering::On,
    OverlapLowering::OnWithCallGrain,
    OverlapLowering::OnWithSequentialRefusal {
        call_grain: CallGrain::WorkUnit,
    },
    OverlapLowering::OnWithRecursionBudget {
        budget: RecursionBudget::Off,
        call_grain: CallGrain::Every,
        sequential_refusal: true,
    },
    OverlapLowering::OnWithRecursionBudget {
        budget: RecursionBudget::RuntimeDerived,
        call_grain: CallGrain::WorkUnit,
        sequential_refusal: false,
    },
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .to_path_buf()
}

/// The accept-only conformance cases, single files and module programs.
fn accept_cases() -> Vec<PathBuf> {
    let root = root();
    let manifest = std::fs::read_to_string(root.join("tests/conformance/manifest.jsonl"))
        .expect("the manifest reads");
    let mut cases = Vec::new();
    for line in manifest.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') || !line.contains("\"kind\": \"accept\"") {
            continue;
        }
        let id = line
            .split("\"id\": \"")
            .nth(1)
            .and_then(|rest| rest.split('"').next())
            .expect("an entry has an id");
        let directory = root.join("tests/conformance/cases").join(id);
        if directory.join("modules.wfg").exists() {
            cases.push(directory);
        } else {
            cases.push(
                root.join("tests/conformance/cases")
                    .join(format!("{id}.wf")),
            );
        }
    }
    cases.sort();
    cases
}

/// The single-file sources below `directory`, outside any module program.
fn files_below(directory: &str) -> Vec<PathBuf> {
    fn walk(directory: &Path, found: &mut Vec<PathBuf>) {
        if directory.join("modules.wfg").exists() {
            return;
        }
        let Ok(entries) = std::fs::read_dir(directory) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "wf") {
                found.push(path);
            }
        }
    }
    let mut found = Vec::new();
    walk(&root().join(directory), &mut found);
    found.sort();
    found
}

/// The modes in which accepted `path` does not generate, each with the
/// failure; nothing for a source the front end refuses.
fn generation_failures(path: &Path) -> Vec<String> {
    let limits = CompilerLimits::default();
    let mut failures = Vec::new();
    if path.is_dir() {
        let Ok(graph) = crate::form_module_program_graph(&path.join("modules.wfg"), limits) else {
            return failures;
        };
        let Ok(sources) = crate::discover_module_sources(path, &graph) else {
            return failures;
        };
        let inputs = sources
            .iter()
            .map(|source| {
                SourceInput::new(&source.logical_path, &source.bytes)
                    .in_module(source.module, source.role)
            })
            .collect::<Vec<_>>();
        for entry in graph.entries() {
            let named = crate::ModuleEntry::Named(entry.name());
            if crate::check_module_entry(&graph, &inputs, named, limits).is_err() {
                continue;
            }
            for mode in MODES {
                if let Err(failure) =
                    crate::compile_module_program(&graph, &inputs, named, limits, mode)
                {
                    failures.push(format!(
                        "{}:{} {mode:?}: {failure}",
                        path.display(),
                        entry.name()
                    ));
                }
            }
        }
    } else {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("case.wf");
        let Ok(bytes) = std::fs::read(path) else {
            return failures;
        };
        let inputs = [SourceInput::new(name, &bytes)];
        if crate::check(&inputs, limits).is_err() {
            return failures;
        }
        for mode in MODES {
            if let Err(failure) = crate::compile_with_overlap(&inputs, limits, mode) {
                failures.push(format!("{} {mode:?}: {failure}", path.display()));
            }
        }
    }
    failures
}

const PARTS: usize = 8;

fn part_generates(sources: &[PathBuf], part: usize) {
    let mine: Vec<PathBuf> = sources.iter().skip(part).step_by(PARTS).cloned().collect();
    let failures: Vec<String> = crate::in_parallel(&mine, |path| generation_failures(path))
        .into_iter()
        .flatten()
        .collect();
    assert!(
        failures.is_empty(),
        "{} accepted sources of {} do not generate:\n{}",
        failures.len(),
        mine.len(),
        failures.join("\n")
    );
}

macro_rules! parts {
    ($sources:expr, $($name:ident = $part:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                part_generates(&$sources, $part);
            }
        )*
    };
}

mod accept_cases {
    use super::*;
    parts!(
        accept_cases(),
        part_0 = 0,
        part_1 = 1,
        part_2 = 2,
        part_3 = 3,
        part_4 = 4,
        part_5 = 5,
        part_6 = 6,
        part_7 = 7
    );
}

mod codegen_cases {
    use super::*;
    parts!(
        files_below("tests/codegen"),
        part_0 = 0,
        part_1 = 1,
        part_2 = 2,
        part_3 = 3,
        part_4 = 4,
        part_5 = 5,
        part_6 = 6,
        part_7 = 7
    );
}

mod research_probes {
    use super::*;
    parts!(
        files_below("research"),
        part_0 = 0,
        part_1 = 1,
        part_2 = 2,
        part_3 = 3,
        part_4 = 4,
        part_5 = 5,
        part_6 = 6,
        part_7 = 7
    );
}
