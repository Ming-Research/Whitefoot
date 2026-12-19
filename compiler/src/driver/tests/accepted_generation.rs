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
        if line.is_empty()
            || line.starts_with('#')
            || !line
                .replace(' ', "")
                .contains("\"expect\":{\"kind\":\"accept\"}")
        {
            continue;
        }
        let id = line
            .split("\"id\":\"")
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

fn part_generates(sources: &[PathBuf], part: usize, parts: usize) {
    let mine: Vec<PathBuf> = sources.iter().skip(part).step_by(parts).cloned().collect();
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
    ($sources:expr, $parts:literal, $($name:ident = $part:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                part_generates(&$sources, $part, $parts);
            }
        )*
    };
}

mod accept_cases {
    use super::*;
    parts!(
        accept_cases(),
        8,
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
        32,
        part_4 = 4,
        part_12 = 12,
        part_20 = 20,
        part_28 = 28
    );
}

/// One accepted case, on a thread whose stack is the compiler driver's
/// eight times over, so a failure is the compiler's and not the test
/// thread's stack.
fn case_generates(sources: &[PathBuf], index: usize) {
    let Some(path) = sources.get(index).cloned() else {
        return;
    };
    let shown = path.display().to_string();
    let failures = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || generation_failures(&path))
        .expect("the case's thread starts")
        .join()
        .unwrap_or_else(|_| vec![format!("{shown}: the compilation panicked")]);
    assert!(failures.is_empty(), "{shown}:\n{}", failures.join("\n"));
}

macro_rules! cases {
    ($sources:expr, $($name:ident = $index:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                case_generates(&$sources, $index);
            }
        )*
    };
}

mod accept_case {
    use super::*;
    cases!(
        accept_cases(),
        case_6 = 6,
        case_14 = 14,
        case_22 = 22,
        case_30 = 30,
        case_38 = 38,
        case_46 = 46,
        case_54 = 54,
        case_62 = 62,
        case_70 = 70,
        case_78 = 78,
        case_86 = 86,
        case_94 = 94,
        case_102 = 102,
        case_110 = 110,
        case_118 = 118,
        case_126 = 126,
        case_134 = 134,
        case_142 = 142,
        case_150 = 150,
        case_158 = 158,
        case_166 = 166,
        case_174 = 174,
        case_182 = 182,
        case_190 = 190,
        case_198 = 198,
        case_206 = 206,
        case_214 = 214,
        case_222 = 222,
        case_230 = 230,
        case_238 = 238,
        case_246 = 246,
        case_254 = 254,
        case_262 = 262,
        case_270 = 270,
        case_278 = 278,
        case_286 = 286,
        case_294 = 294,
        case_302 = 302,
        case_310 = 310,
        case_318 = 318,
        case_326 = 326,
        case_334 = 334,
        case_342 = 342,
        case_350 = 350,
        case_358 = 358,
        case_366 = 366,
        case_374 = 374,
        case_382 = 382,
        case_390 = 390,
        case_398 = 398,
        case_406 = 406,
        case_414 = 414,
        case_422 = 422,
        case_430 = 430,
        case_438 = 438,
        case_446 = 446,
        case_454 = 454,
        case_462 = 462,
        case_470 = 470,
        case_478 = 478,
        case_486 = 486,
        case_494 = 494,
        case_502 = 502,
        case_510 = 510,
        case_518 = 518,
        case_526 = 526,
        case_534 = 534,
        case_542 = 542,
        case_550 = 550,
        case_558 = 558,
        case_566 = 566,
        case_574 = 574,
        case_582 = 582,
        case_590 = 590,
        case_598 = 598,
        case_606 = 606,
        case_614 = 614,
        case_622 = 622,
        case_630 = 630,
        case_638 = 638,
        case_646 = 646,
        case_654 = 654,
        case_662 = 662,
        case_670 = 670,
        case_678 = 678,
        case_686 = 686,
        case_694 = 694,
        case_702 = 702,
        case_710 = 710,
        case_718 = 718,
        case_726 = 726
    );
}

/// What every mode gives for accepted `path`: each module's text, or its
/// failure, one line per mode.
fn generated(path: &Path) -> Vec<String> {
    let limits = CompilerLimits::default();
    let mut given = Vec::new();
    let mut record =
        |label: String, result: Result<crate::LlvmModule, crate::CompilationFailure>| {
            given.push(match result {
                Ok(module) => format!("{label}\n{}", module.into_string()),
                Err(failure) => format!("{label} failed: {failure}"),
            });
        };
    if path.is_dir() {
        let Ok(graph) = crate::form_module_program_graph(&path.join("modules.wfg"), limits) else {
            return given;
        };
        let Ok(sources) = crate::discover_module_sources(path, &graph) else {
            return given;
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
                record(
                    format!("{} {mode:?}", entry.name()),
                    crate::compile_module_program(&graph, &inputs, named, limits, mode),
                );
            }
        }
    } else {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("case.wf");
        let Ok(bytes) = std::fs::read(path) else {
            return given;
        };
        let inputs = [SourceInput::new(name, &bytes)];
        if crate::check(&inputs, limits).is_err() {
            return given;
        }
        for mode in MODES {
            record(
                format!("{mode:?}"),
                crate::compile_with_overlap(&inputs, limits, mode),
            );
        }
    }
    given
}

fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The digest of everything the part's sources generate, each source on a
/// thread with a large stack, shown by failing.
fn part_digest(sources: &[PathBuf], part: usize, parts: usize) {
    let mine: Vec<PathBuf> = sources.iter().skip(part).step_by(parts).cloned().collect();
    let digests = crate::in_parallel(&mine, |path| {
        let path = path.clone();
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(move || {
                let text = generated(&path).join("\n");
                (text.len(), fnv(text.as_bytes()))
            })
            .expect("the source's thread starts")
            .join()
            .unwrap_or((0, 0))
    });
    let whole = digests.iter().fold(0_u64, |hash, (length, digest)| {
        fnv(&[
            hash.to_le_bytes(),
            (*length as u64).to_le_bytes(),
            digest.to_le_bytes(),
        ]
        .concat())
    });
    let generating = digests.iter().filter(|(length, _)| *length > 0).count();
    panic!(
        "digest {whole:016x} of {generating} generating sources of {}",
        mine.len()
    );
}

macro_rules! digests {
    ($sources:expr, $parts:literal, $($name:ident = $part:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                part_digest(&$sources, $part, $parts);
            }
        )*
    };
}

mod accept_digest {
    use super::*;
    digests!(
        accept_cases(),
        8,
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

mod research_digest {
    use super::*;
    digests!(
        files_below("research"),
        32,
        part_0 = 0,
        part_1 = 1,
        part_2 = 2,
        part_3 = 3,
        part_4 = 4,
        part_5 = 5,
        part_6 = 6,
        part_7 = 7,
        part_8 = 8,
        part_9 = 9,
        part_10 = 10,
        part_11 = 11,
        part_12 = 12,
        part_13 = 13,
        part_14 = 14,
        part_15 = 15,
        part_16 = 16,
        part_17 = 17,
        part_18 = 18,
        part_19 = 19,
        part_21 = 21,
        part_22 = 22,
        part_23 = 23,
        part_24 = 24,
        part_25 = 25,
        part_26 = 26,
        part_27 = 27,
        part_28 = 28,
        part_29 = 29,
        part_30 = 30,
        part_31 = 31
    );
}
