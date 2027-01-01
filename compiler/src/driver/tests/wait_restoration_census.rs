//! On-demand corpus census for the wait restoration prototype (#1390).

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::driver::{
    admit_entry, composition_inputs, entry_selection, with_checked_program, with_library_records,
};
use crate::semantic::kernel::state::recording::{Recording, WaitObservation, WaitSummary};
use crate::semantic::kernel::wait_restoration::{
    Assessment, RestorationAnnotation, assess, assess_annotated, check_annotated_forwarder,
    check_repeated_guard_coverage,
};
use crate::{
    CompilationFailure, CompilerLimits, ModuleEntry, SourceInput, check, check_module_entry,
    discover_module_sources, form_module_program_graph,
};

use super::kernel_corpus::json_string;

#[derive(Clone, Debug)]
struct Input {
    corpus: &'static str,
    id: String,
    path: PathBuf,
    entry: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Verdict {
    Accepted,
    Rejected,
    Undetermined,
}

struct Report {
    input: Input,
    stopped: Option<String>,
    assessment: Assessment,
    annotated: Option<Assessment>,
}

impl Verdict {
    fn of(stopped: bool, assessment: &Assessment) -> Self {
        if stopped {
            Verdict::Undetermined
        } else if !assessment.rejected.is_empty() {
            Verdict::Rejected
        } else if !assessment.undetermined.is_empty() {
            Verdict::Undetermined
        } else {
            Verdict::Accepted
        }
    }
}

fn signature_annotations(input: &Input) -> &'static [RestorationAnnotation] {
    match (input.corpus, input.id.as_str()) {
        ("programs", "lone_timer_writer.wf") => &[RestorationAnnotation {
            callable: "timer_writer",
            parameter: "started",
            guard_function: "main",
            guard_line: 36,
        }],
        ("conformance", "share-pos-guard") => &[RestorationAnnotation {
            callable: "produce",
            parameter: "cell",
            guard_function: "main",
            guard_line: 13,
        }],
        ("conformance", "share-pos-guard-admits-requirement") => &[RestorationAnnotation {
            callable: "fill",
            parameter: "queue",
            guard_function: "main",
            guard_line: 14,
        }],
        (
            "conformance",
            "share-pos-guard-progress-bound-result"
            | "share-pos-guard-progress-through-relay"
            | "share-pos-guard-waits-for-starter",
        ) => &[RestorationAnnotation {
            callable: "run",
            parameter: "cell",
            guard_function: "consume",
            guard_line: 3,
        }],
        _ => &[],
    }
}

#[test]
#[ignore = "research census run on demand with a pinned Firn checkout"]
fn wait_restoration_census() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repository root");
    let out = PathBuf::from(std::env::var_os("WHITEFOOT_WAIT_REPORT").expect("output TSV path"));
    let corpus = std::env::var("WHITEFOOT_WAIT_CORPUS").expect("corpus to count");
    let mut inputs = Vec::new();
    match corpus.as_str() {
        "firn" => {
            let firn = PathBuf::from(
                std::env::var_os("WHITEFOOT_WAIT_FIRN").expect("pinned Firn source directory"),
            );
            inputs.push(Input {
                corpus: "firn",
                id: "firn".to_owned(),
                path: firn.join("firn/modules.wfg"),
                entry: Some("firn".to_owned()),
            });
        }
        "programs" => {
            let programs = root.join("tests/programs");
            program_inputs(&programs, &programs, &mut inputs);
        }
        "conformance" => conformance_inputs(&root.join("tests/conformance"), &mut inputs),
        _ => panic!("unknown wait restoration corpus {corpus}"),
    }
    inputs.sort_by(|left, right| left.id.cmp(&right.id));
    assert!(
        inputs.windows(2).all(|pair| pair[0].id != pair[1].id),
        "each input is counted once"
    );
    assert!(!inputs.is_empty(), "no inputs for {corpus}");
    check_original_timer_writer(root);
    check_missing_forwarder_form();
    check_repeated_guard_coverage();
    check_annotated_forwarder();
    println!("WAIT CENSUS self-tests passed");
    println!("WAIT CENSUS {corpus} inventory={}", inputs.len());

    let mut report = BufWriter::new(fs::File::create(out).expect("the report opens"));
    writeln!(report, "kind\tcorpus\tinput\tresult\tdetail").expect("the report writes");
    report.flush().expect("the report header is written");
    let mut totals = BTreeMap::new();
    let mut annotated_totals = BTreeMap::new();
    let mut guard_totals = BTreeMap::new();
    for batch in inputs.chunks(32) {
        for record in crate::in_parallel(batch, run_input) {
            let stopped = record.stopped.is_some();
            let verdict = Verdict::of(stopped, &record.assessment);
            *totals.entry(verdict).or_insert(0_usize) += 1;
            row(
                &mut report,
                "result",
                &record.input,
                &format!("{verdict:?}"),
                &format!("{} guarded statements recorded", record.assessment.guards),
            );
            let outcome = record.stopped.as_deref().map_or("accepted", |_| "stopped");
            row(
                &mut report,
                "frontend",
                &record.input,
                outcome,
                record.stopped.as_deref().unwrap_or_default(),
            );
            for (kind, findings) in [
                ("rejected", record.assessment.rejected),
                ("undetermined", record.assessment.undetermined),
                ("condition", record.assessment.annotations),
            ] {
                for finding in findings {
                    row(&mut report, kind, &record.input, "", &finding);
                }
            }
            assert_eq!(
                record.assessment.guard_coverage.len(),
                record.assessment.guards,
                "{} baseline guard coverage",
                record.input.id
            );
            for (status, location) in record.assessment.guard_coverage {
                *guard_totals.entry(("baseline", status)).or_insert(0_usize) += 1;
                row(
                    &mut report,
                    "guard-coverage",
                    &record.input,
                    status,
                    &location,
                );
            }
            if let Some(annotated) = record.annotated {
                let verdict = Verdict::of(stopped, &annotated);
                *annotated_totals.entry(verdict).or_insert(0_usize) += 1;
                row(
                    &mut report,
                    "annotated-result",
                    &record.input,
                    &format!("{verdict:?}"),
                    "signature annotation trial",
                );
                for (kind, findings) in [
                    ("annotated-rejected", annotated.rejected),
                    ("annotated-undetermined", annotated.undetermined),
                    ("signature", annotated.signatures),
                ] {
                    for finding in findings {
                        row(&mut report, kind, &record.input, "", &finding);
                    }
                }
                assert_eq!(
                    annotated.guard_coverage.len(),
                    annotated.guards,
                    "{} annotated guard coverage",
                    record.input.id
                );
                for (status, location) in annotated.guard_coverage {
                    *guard_totals.entry(("annotated", status)).or_insert(0_usize) += 1;
                    row(
                        &mut report,
                        "annotated-guard-coverage",
                        &record.input,
                        status,
                        &location,
                    );
                }
            }
        }
        report.flush().expect("the batch is written");
    }
    let counts = [Verdict::Accepted, Verdict::Rejected, Verdict::Undetermined]
        .map(|status| totals.get(&status).copied().unwrap_or(0));
    assert_eq!(counts.iter().sum::<usize>(), inputs.len());
    println!(
        "WAIT CENSUS {corpus} accepted={} rejected={} undetermined={}",
        counts[0], counts[1], counts[2]
    );
    let annotated = [Verdict::Accepted, Verdict::Rejected, Verdict::Undetermined]
        .map(|status| annotated_totals.get(&status).copied().unwrap_or(0));
    assert_eq!(
        annotated.iter().sum::<usize>(),
        inputs
            .iter()
            .filter(|input| !signature_annotations(input).is_empty())
            .count()
    );
    println!(
        "WAIT CENSUS {corpus} annotated accepted={} rejected={} undetermined={}",
        annotated[0], annotated[1], annotated[2]
    );
    for ((trial, status), count) in guard_totals {
        println!("WAIT CENSUS {corpus} guard coverage {trial} {status}={count}");
    }
}

fn conformance_inputs(conformance: &Path, inputs: &mut Vec<Input>) {
    let manifest = fs::read_to_string(conformance.join("manifest.jsonl"))
        .expect("the conformance manifest reads");
    for (index, line) in manifest.lines().map(str::trim).enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        // Coverage annotations live in annotations.jsonl, so every row here is a case.
        let Some(id) = json_string(line, "id") else {
            panic!(
                "manifest line {} has no case id; coverage annotations belong in annotations.jsonl",
                index + 1
            );
        };
        let directory = conformance.join("cases").join(&id);
        let path = if directory.is_dir() {
            directory.join("modules.wfg")
        } else {
            directory.with_extension("wf")
        };
        assert!(path.is_file(), "missing conformance input {id}");
        inputs.push(Input {
            corpus: "conformance",
            id,
            path,
            entry: None,
        });
    }
}

fn row(report: &mut impl Write, kind: &str, input: &Input, verdict: &str, detail: &str) {
    let detail = detail
        .replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
        .replace('\t', "\\t");
    writeln!(
        report,
        "{kind}\t{}\t{}\t{verdict}\t{detail}",
        input.corpus, input.id
    )
    .expect("a report row writes");
}

fn program_inputs(root: &Path, directory: &Path, inputs: &mut Vec<Input>) {
    let graph = directory.join("modules.wfg");
    if graph.is_file() {
        let id = directory
            .strip_prefix(root)
            .expect("a program lies below its corpus")
            .display()
            .to_string();
        let entries = form_module_program_graph(&graph, CompilerLimits::default())
            .expect("a maintained graph forms");
        for entry in entries.entries() {
            inputs.push(Input {
                corpus: "programs",
                id: format!("{id}/{}", entry.name()),
                path: graph.clone(),
                entry: Some(entry.name().to_owned()),
            });
        }
        return;
    }
    for entry in fs::read_dir(directory).expect("program directory reads") {
        let path = entry.expect("program entry reads").path();
        if path.is_dir() {
            program_inputs(root, &path, inputs);
        } else if path.extension().is_some_and(|extension| extension == "wf") {
            let source = fs::read_to_string(&path).expect("program source reads");
            if source
                .lines()
                .any(|line| line.starts_with("fn main(") || line.starts_with("public fn main("))
            {
                let id = path
                    .strip_prefix(root)
                    .expect("a program lies below its corpus")
                    .display()
                    .to_string();
                inputs.push(Input {
                    corpus: "programs",
                    id,
                    path,
                    entry: None,
                });
            }
        }
    }
}

fn run_input(input: &Input) -> Report {
    if input
        .path
        .extension()
        .is_some_and(|extension| extension == "wfg")
    {
        let limits = CompilerLimits::default();
        let graph = match form_module_program_graph(&input.path, limits) {
            Ok(graph) => graph,
            Err(error) => return unavailable(input, format!("{error:?}")),
        };
        let Some(directory) = input.path.parent() else {
            return unavailable(input, "module graph has no parent".to_owned());
        };
        let sources = match discover_module_sources(directory, &graph) {
            Ok(sources) => sources,
            Err(error) => return unavailable(input, error.to_string()),
        };
        let has_guards = sources
            .iter()
            .any(|source| could_have_guards(&source.bytes));
        let sources = sources
            .iter()
            .map(|source| {
                SourceInput::new(&source.logical_path, &source.bytes)
                    .in_module(source.module, source.role)
            })
            .collect::<Vec<_>>();
        let entries = graph
            .entries()
            .iter()
            .filter(|entry| {
                input
                    .entry
                    .as_deref()
                    .is_none_or(|name| entry.name() == name)
            })
            .collect::<Vec<_>>();
        if entries.is_empty() {
            return observe(input, has_guards, |_| {
                crate::check_module_program(&graph, &sources, limits)
            });
        }
        let mut report = Report {
            input: input.clone(),
            stopped: None,
            assessment: Assessment::default(),
            annotated: None,
        };
        for entry in entries {
            let record = observe(input, has_guards, |record| {
                if record {
                    record_wait_restoration_entry(
                        &graph,
                        &sources,
                        ModuleEntry::Named(entry.name()),
                        limits,
                    )
                } else {
                    check_module_entry(&graph, &sources, ModuleEntry::Named(entry.name()), limits)
                }
            });
            let stopped = record.stopped.is_some();
            report.stopped = report.stopped.or(record.stopped);
            report.assessment.guards += record.assessment.guards;
            report
                .assessment
                .guard_coverage
                .extend(record.assessment.guard_coverage);
            report
                .assessment
                .rejected
                .extend(record.assessment.rejected);
            report
                .assessment
                .undetermined
                .extend(record.assessment.undetermined);
            report
                .assessment
                .annotations
                .extend(record.assessment.annotations);
            if let Some(annotated) = record.annotated {
                let merged = report.annotated.get_or_insert_with(Assessment::default);
                merged.guards += annotated.guards;
                merged.guard_coverage.extend(annotated.guard_coverage);
                merged.rejected.extend(annotated.rejected);
                merged.undetermined.extend(annotated.undetermined);
                merged.signatures.extend(annotated.signatures);
                if stopped {
                    merged
                        .undetermined
                        .insert("the check stopped for a selected entry".to_owned());
                }
            }
        }
        report
    } else {
        let source = fs::read(&input.path).expect("an inventoried input reads");
        let name = input
            .path
            .file_name()
            .and_then(|name| name.to_str())
            .expect("UTF-8 input filename");
        observe(input, could_have_guards(&source), |_| {
            check(
                &[SourceInput::new(name, &source)],
                CompilerLimits::default(),
            )
        })
    }
}

/// Observe the entry's composition once, apart from the verdict the driver
/// reaches for it, which also checks each module.
fn record_wait_restoration_entry(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
) -> Result<(), CompilationFailure> {
    let selection = entry_selection(graph, entry)?;
    let inputs = &with_library_records(graph, inputs);
    let (_, selected) = composition_inputs(graph, inputs, selection.module);
    with_checked_program(
        &selected,
        Some(graph.modules()),
        limits,
        crate::VerdictScope::Composition,
        |checked, resolved| admit_entry(&checked, resolved, &selection),
    )
}

fn unavailable(input: &Input, reason: String) -> Report {
    Report {
        input: input.clone(),
        stopped: Some(reason),
        assessment: Assessment::default(),
        annotated: (!signature_annotations(input).is_empty()).then(Assessment::default),
    }
}

fn could_have_guards(source: &[u8]) -> bool {
    source.windows(4).any(|word| word == b"when")
}

fn check_original_timer_writer(root: &Path) {
    let input = Input {
        corpus: "programs",
        id: "lone_timer_writer.wf".to_owned(),
        path: root.join("tests/programs/lone_timer_writer.wf"),
        entry: None,
    };
    let report = run_input(&input);
    assert_eq!(report.stopped, None);
    assert_eq!(Verdict::of(false, &report.assessment), Verdict::Rejected);
    let annotated = report
        .annotated
        .expect("the catalog selects an annotated trial");
    assert_eq!(
        annotated.signatures.len(),
        1,
        "{:?}",
        annotated.undetermined
    );
    assert_eq!(
        Verdict::of(false, &annotated),
        Verdict::Accepted,
        "{:?} {:?}",
        annotated.rejected,
        annotated.undetermined
    );
}

fn check_missing_forwarder_form() {
    let failure = crate::semantic::SemanticCompilerFailure::AnalysisFormBuild { function: 27 };
    let error = crate::semantic::kernel::state::StateFailure(format!("{failure:?}"));
    let observations = [WaitObservation {
        summary: WaitSummary {
            function: crate::semantic::model::FunctionId(27),
            callable: "forward".to_owned(),
            guards: Vec::new(),
            has_start: false,
            callees: Vec::new(),
        },
        prototype: Err(error),
    }];
    let baseline = assess(&observations);
    let annotated = assess_annotated(
        &observations,
        &[RestorationAnnotation {
            callable: "forward",
            parameter: "cell",
            guard_function: "waiter",
            guard_line: 1,
        }],
    );
    assert_eq!(Verdict::of(false, &baseline), Verdict::Undetermined);
    assert_eq!(Verdict::of(false, &annotated), Verdict::Undetermined);
    assert!(
        baseline
            .undetermined
            .contains("forward: AnalysisFormBuild { function: 27 }")
    );
    assert!(baseline.undetermined.is_subset(&annotated.undetermined));
}

fn add_recording_findings(
    findings: Vec<String>,
    baseline: &mut Assessment,
    annotated: Option<&mut Assessment>,
) {
    if let Some(annotated) = annotated {
        annotated.undetermined.extend(findings.iter().cloned());
    }
    baseline.undetermined.extend(findings);
}

fn observe(
    input: &Input,
    could_have_guards: bool,
    check: impl Fn(bool) -> Result<(), CompilationFailure>,
) -> Report {
    if input.corpus == "firn" {
        println!("WAIT CENSUS firn front end");
    }
    let stopped = check(false).err().map(|error| error.to_string());
    let mut assessment = Assessment::default();
    let annotations = signature_annotations(input);
    let mut annotated = (!annotations.is_empty()).then(Assessment::default);
    if could_have_guards {
        if input.corpus == "firn" {
            println!("WAIT CENSUS firn record analysis forms");
        }
        let callables = annotations
            .iter()
            .map(|annotation| annotation.callable)
            .collect::<Vec<_>>();
        let recording = Recording::wait_restoration_census(&callables);
        let recorded = check(true);
        let observations = recording.finish_wait_restoration();
        if input.corpus == "firn" {
            println!(
                "WAIT CENSUS firn judge {} of {} recorded analyses",
                observations
                    .iter()
                    .filter(|observation| observation.form().is_some())
                    .count(),
                observations.len()
            );
        }
        let captured = !observations.is_empty();
        if !annotations.is_empty() {
            annotated = Some(assess_annotated(&observations, annotations));
        }
        assessment = assess(&observations);
        let mut recording_findings = Vec::new();
        if let Err(error) = recorded {
            recording_findings.push(format!("recording stopped: {error}"));
        }
        if !captured && stopped.is_none() {
            recording_findings.push("guard candidate reached no analysis form".to_owned());
        }
        add_recording_findings(recording_findings, &mut assessment, annotated.as_mut());
    } else if let Some(annotated) = &mut annotated {
        annotated
            .undetermined
            .insert("the annotated input has no guard candidate".to_owned());
    }
    Report {
        input: input.clone(),
        stopped,
        assessment,
        annotated,
    }
}
