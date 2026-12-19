//! Research extraction for the carried invariant comparison (#1106).
//! prepare.sh stages it as a child of the compiler's adversarial invariant
//! tests in a throwaway copy of the sources, beside probe.rs and
//! probe.patch, so that it can check that fixture's own sources.
//!
//! `carry_extract` checks each input named in `$CARRY_INPUTS`, keeps every
//! function's analysis form, walks each form's fact sources again under the
//! compiler's one derivation with the probe started, and writes one JSON
//! line per type instance, carried set, written root and form to
//! `$CARRY_DUMP/<input>.jsonl`. `carry_calibrate` runs the boxed fork of
//! the investigation through the same walk and writes its counters to
//! `$CARRY_DUMP/calibration.jsonl`.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use super::super::super::{MAIN, TYPES, with_semantics};
use super::super::{LEAVES, NEED, RUNS};
use super::{CHOICE, LOOK, MEND, NESTED, TWICE};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrTerminator};
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::invariant::probe::{self, Graphs, quoted};
use crate::semantic::kernel::invariant::{Subject, carried, lift};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Root, Version};
use crate::semantic::kernel::sources::obligations::DraftKind;
use crate::semantic::kernel::sources::{Answer, Sources};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::{CheckedMode, CheckedType, FunctionId};
use crate::{CompilerLimits, SourceInput};

/// The adversarial fixture's programs, composed as its tests compose them.
fn fixture(name: &str) -> Option<String> {
    let items = match name {
        "twice" => format!("{LEAVES}{TWICE}"),
        "choice" => format!("{LEAVES}{CHOICE}"),
        "nested" => format!("{LEAVES}{NESTED}"),
        "mend" => format!("{LEAVES}{MEND}"),
        "need" => format!("{LEAVES}{NEED}"),
        "look" => format!("{RUNS}\n{LOOK}"),
        _ => return None,
    };
    Some(format!("{TYPES}{items}{MAIN}"))
}

/// Checks one input with every form kept, and gives the first refusal.
fn check_input(kind: &str, paths: &[&str]) -> Option<String> {
    let limits = CompilerLimits::default();
    match kind {
        "fixture" => {
            let source = fixture(paths[0]).unwrap_or_else(|| panic!("no fixture {}", paths[0]));
            with_semantics(source.as_bytes(), |outcome| match outcome {
                crate::SemanticOutcome::Complete(_) => None,
                other => Some(format!("{other:?}")),
            })
        }
        "files" => {
            let read: Vec<(String, Vec<u8>)> = paths
                .iter()
                .map(|path| {
                    let name = Path::new(path).file_name().and_then(|name| name.to_str()).unwrap_or("input.wf");
                    (name.to_owned(), std::fs::read(path).unwrap_or_else(|error| panic!("{path}: {error}")))
                })
                .collect();
            let inputs: Vec<_> = read.iter().map(|(name, bytes)| SourceInput::new(name, bytes)).collect();
            crate::check(&inputs, limits).err().map(|failure| failure.to_string())
        }
        "module" => {
            let directory = Path::new(paths[0]);
            let graph = match crate::form_module_program_graph(&directory.join("modules.wfg"), limits) {
                Ok(graph) => graph,
                Err(_) => return Some("the module graph does not form".to_owned()),
            };
            let sources = match crate::discover_module_sources(directory, &graph) {
                Ok(sources) => sources,
                Err(_) => return Some("the module sources are not found".to_owned()),
            };
            let inputs: Vec<_> = sources
                .iter()
                .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
                .collect();
            let mut refusal = crate::check_module_program(&graph, &inputs, limits).err().map(|failure| failure.to_string());
            for entry in graph.entries() {
                if let Err(failure) = crate::check_module_entry(&graph, &inputs, crate::ModuleEntry::Named(entry.name()), limits) {
                    refusal.get_or_insert(failure.to_string());
                }
            }
            refusal
        }
        other => panic!("unknown input kind {other}"),
    }
}

/// The node path of the instruction at `point`, as text.
fn site(form: &KeptForm, point: Option<Point>) -> String {
    let Some(point) = point else {
        return "none".to_owned();
    };
    let node = form
        .form
        .blocks
        .get(point.block.index())
        .and_then(|block| block.origins.get(point.index))
        .and_then(|origin| form.form.analysis.nodes.get(origin.node.index()));
    match node {
        Some(node) => format!("{:?}", node.components()),
        None => format!("end {}", point.block.index()),
    }
}

fn point_text(point: Option<Point>) -> String {
    point.map_or_else(|| "null".to_owned(), |point| format!("[{},{}]", point.block.index(), point.index))
}

/// A written root a boundary position names: the class of boundary function
/// that owes or gives it, its point, and its type, `None` where the callee's
/// signature is not among the kept forms.
struct Written {
    class: &'static str,
    point: Option<Point>,
    root: Option<CheckedType>,
}

/// The roots the function's signature and its calls' signatures name, as
/// [REL-3] places them, apart from the walk: each parameter at entry, the
/// result and each written reference at each return, each callee's
/// parameters at a call and its result and written references after it
/// unless the build supplies it, each formed value's type, and each held
/// state's type. The positions the walk does not judge are counted apart:
/// range and run parameters and arguments, and calls through a
/// function-kind formal.
fn written(form: &KeptForm, state: &State<'_>, signatures: &HashMap<FunctionId, (Vec<(CheckedMode, CheckedType)>, CheckedMode, CheckedType)>) -> (Vec<Written>, usize) {
    let function = &form.function;
    let mut roots = Vec::new();
    let mut skipped = 0;
    let entry = state.order().first().and_then(|block| {
        let ir = form.form.blocks.get(*block)?;
        Point::at(*block, crate::semantic::kernel::invariant::boundary::entry_index(ir)).ok()
    });
    for parameter in &function.parameters {
        match parameter.mode {
            CheckedMode::Own | CheckedMode::Reference => roots.push(Written { class: "entry", point: entry, root: Some(parameter.ty) }),
            CheckedMode::Range | CheckedMode::Run => skipped += 1,
        }
    }
    let supplied = |id: FunctionId| form.names.supplied.contains(&id);
    let own_writes = state.callee(function.id).map(|row| row.parameter_writes.clone()).unwrap_or_default();
    let mut exit_roots = Vec::new();
    if !supplied(function.id) {
        if function.result_mode == CheckedMode::Own {
            exit_roots.push(function.result);
        }
        for (position, parameter) in function.parameters.iter().enumerate() {
            if parameter.mode == CheckedMode::Reference && own_writes.get(position).is_some_and(|writes| !writes.is_empty()) {
                exit_roots.push(parameter.ty);
            }
        }
    }
    for (block, ir) in form.form.blocks.iter().enumerate() {
        for (index, instruction) in ir.instructions.iter().enumerate() {
            let point = Point::at(block, index).ok();
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            match instruction {
                IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => {
                    // A call through a function-kind formal owes the
                    // formal's contract, which the walk lists as not formed.
                    if call.formal_effects.is_some() {
                        skipped += 1;
                        continue;
                    }
                    let modes = state.callee(call.callee).map(|row| row.parameter_modes.clone()).unwrap_or_default();
                    let signature = signatures.get(&call.callee);
                    for (position, _) in call.arguments.iter().enumerate() {
                        match modes.get(position) {
                            Some(CheckedMode::Own | CheckedMode::Reference) => roots.push(Written {
                                class: "launch",
                                point,
                                root: signature.and_then(|(parameters, _, _)| parameters.get(position)).map(|(_, ty)| *ty),
                            }),
                            Some(CheckedMode::Range | CheckedMode::Run) => skipped += 1,
                            None => {}
                        }
                    }
                    if matches!(instruction, IrAnalysisInstruction::Call { .. }) && !supplied(call.callee) {
                        if call.returned_borrow_argument.is_none() {
                            roots.push(Written { class: "deliver", point, root: signature.map(|(_, _, result)| *result) });
                        }
                        for (position, argument) in call.arguments.iter().enumerate() {
                            if modes.get(position) == Some(&CheckedMode::Reference)
                                && argument.reference.as_ref().is_some_and(|reference| reference.written)
                            {
                                roots.push(Written {
                                    class: "deliver",
                                    point,
                                    root: signature.and_then(|(parameters, _, _)| parameters.get(position)).map(|(_, ty)| *ty),
                                });
                            }
                        }
                    }
                }
                IrAnalysisInstruction::Construct { nominal, .. } => {
                    roots.push(Written { class: "construction", point, root: Some(CheckedType::Nominal(*nominal)) });
                }
                IrAnalysisInstruction::Hold { new_content, .. } => {
                    let ty = form.form.values.get(new_content.index()).and_then(|ty| state.checked(*ty));
                    roots.push(Written { class: "hold", point, root: ty });
                }
                _ => {}
            }
        }
        if let IrTerminator::Return { .. } = &ir.terminator {
            let end = Point::at(block, ir.instructions.len()).ok();
            for root in &exit_roots {
                roots.push(Written { class: "exit", point: end, root: Some(*root) });
            }
        }
    }
    (roots, skipped)
}

fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Proved => "proved",
        Outcome::Refuted => "refuted",
        Outcome::Open { .. } => "open",
        Outcome::OverCeiling(_) => "over-ceiling",
    }
}

/// The draft answers the walk gave at each carried site, in walk order.
fn carried_answers(sources: &Sources) -> Vec<(Point, &Answer)> {
    sources
        .draft_only
        .iter()
        .filter(|drafted| drafted.kind == DraftKind::CarriedInvariant)
        .map(|drafted| (drafted.point, &drafted.answer))
        .collect()
}

fn answer_text(form: &KeptForm, point: Point, answer: &Answer) -> String {
    let payload = answer.payload.as_ref().map_or_else(
        || "null".to_owned(),
        |payload| {
            quoted(&format!(
                "{} at {} clause {:?} atom {:?} {:?}",
                payload.rule, payload.construct, payload.clause, payload.first_not_derived, payload.disposition
            ))
        },
    );
    format!(
        "{{\"point\":{},\"site\":{},\"order\":{},\"outcome\":\"{}\",\"claim\":{},\"payload\":{payload}}}",
        point_text(Some(point)),
        quoted(&site(form, Some(point))),
        answer.order,
        outcome_name(&answer.outcome),
        quoted(&format!("{:?}", answer.goal.claim)),
    )
}

#[test]
fn carry_extract() {
    let Some(list) = std::env::var_os("CARRY_INPUTS") else {
        return;
    };
    let dump = std::env::var_os("CARRY_DUMP").expect("CARRY_DUMP names the output directory");
    let list = std::fs::read_to_string(list).expect("the input list reads");
    for line in list.lines().filter(|line| !line.trim().is_empty() && !line.starts_with('#')) {
        let fields: Vec<&str> = line.split('\t').collect();
        let (name, kind, paths) = (fields[0], fields[1], &fields[2..]);
        let started = Instant::now();
        let relations = Relations::start();
        let recording = Recording::keeping_all();
        let refusal = check_input(kind, paths);
        let (_, mut forms) = recording.finish();
        drop(relations.finish());
        let checked = started.elapsed();
        forms.sort_by_key(|form| (form.function.name.clone(), form.function.id.0));
        let signatures: HashMap<FunctionId, _> = forms
            .iter()
            .map(|form| {
                let function = &form.function;
                (
                    function.id,
                    (function.parameters.iter().map(|parameter| (parameter.mode, parameter.ty)).collect::<Vec<_>>(), function.result_mode, function.result),
                )
            })
            .collect();
        let mut graphs = Graphs::default();
        let mut out = String::new();
        let mut failures = 0_usize;
        for (index, form) in forms.iter().enumerate() {
            graphs.next_form();
            let types = form.types();
            let mut state = match form.state() {
                Ok(state) => state,
                Err(failure) => {
                    failures += 1;
                    writeln!(out, "{{\"kind\":\"form\",\"form\":{index},\"function\":{},\"fid\":{},\"state\":{}}}", quoted(&form.function.name), form.function.id.0, quoted(&failure.0)).unwrap();
                    continue;
                }
            };
            probe::start();
            let judged = form.judged(&mut state, Shortcuts::On);
            let calls = probe::finish();
            let (sources, work) = match judged {
                Ok(judged) => judged,
                Err(failure) => {
                    failures += 1;
                    writeln!(out, "{{\"kind\":\"form\",\"form\":{index},\"function\":{},\"fid\":{},\"walk\":{}}}", quoted(&form.function.name), form.function.id.0, quoted(&failure.0)).unwrap();
                    continue;
                }
            };
            for (ordinal, call) in calls.iter().enumerate() {
                let root = graphs.intern(call.root, types, &form.contracts);
                let mut items = String::new();
                for (position, (path, declaring, rank)) in call.items.iter().enumerate() {
                    let declaring = graphs.intern(CheckedType::Nominal(*declaring), types, &form.contracts);
                    let places = probe::ordinals(call.root, path, types)
                        .map_or_else(|| "null".to_owned(), |places| format!("{places:?}"));
                    if position > 0 {
                        items.push(',');
                    }
                    let rank = rank.map_or_else(|| "null".to_owned(), |rank| rank.to_string());
                    write!(items, "{{\"path\":{places},\"declaring\":{declaring},\"rank\":{rank}}}").unwrap();
                }
                writeln!(
                    out,
                    "{{\"kind\":\"call\",\"form\":{index},\"ordinal\":{ordinal},\"file\":{},\"line\":{},\"point\":{},\"site\":{},\"root\":{root},\"prefixes\":{},\"items\":[{items}]}}",
                    quoted(call.file),
                    call.line,
                    point_text(call.point),
                    quoted(&site(form, call.point)),
                    call.prefixes,
                )
                .unwrap();
            }
            let (roots, skipped) = written(form, &state, &signatures);
            for root in &roots {
                let id = root.root.map_or_else(|| "null".to_owned(), |ty| graphs.intern(ty, types, &form.contracts).to_string());
                writeln!(out, "{{\"kind\":\"written\",\"form\":{index},\"class\":\"{}\",\"point\":{},\"root\":{id}}}", root.class, point_text(root.point)).unwrap();
            }
            let answers = carried_answers(&sources);
            let texts: Vec<String> = answers.iter().map(|(point, answer)| answer_text(form, *point, answer)).collect();
            writeln!(
                out,
                "{{\"kind\":\"form\",\"form\":{index},\"function\":{},\"fid\":{},\"calls\":{},\"skipped\":{skipped},\"unformed\":{},\"work\":{},\"answers\":[{}]}}",
                quoted(&form.function.name),
                form.function.id.0,
                calls.len(),
                quoted(&format!("{:?}", sources.unformed)),
                quoted(&format!("{work:?}")),
                texts.join(","),
            )
            .unwrap();
        }
        for row in graphs.rows() {
            writeln!(out, "{{\"kind\":\"type\",{}", &row[1..]).unwrap();
        }
        writeln!(
            out,
            "{{\"kind\":\"input\",\"name\":{},\"input_kind\":\"{kind}\",\"paths\":{},\"refusal\":{},\"forms\":{},\"failures\":{failures},\"conflicts\":{},\"check_ms\":{}}}",
            quoted(name),
            quoted(&paths.join(" ")),
            refusal.as_deref().map_or_else(|| "null".to_owned(), quoted),
            forms.len(),
            quoted(&graphs.conflicts.join(" | ")),
            checked.as_millis(),
        )
        .unwrap();
        let target = Path::new(&dump).join(format!("{name}.jsonl"));
        std::fs::write(&target, out).unwrap_or_else(|error| panic!("{}: {error}", target.display()));
        eprintln!("extracted {name}: {} forms, refusal {:?}, {failures} failures", forms.len(), refusal.as_deref().map(|text| text.lines().next().unwrap_or("")));
    }
}

/// The boxed fork of depth `depth` over `Leaf`, whose one field is a
/// scalar, with or without `Leaf`'s invariant, and two calls of one type.
fn fork(depth: usize, declared: bool) -> String {
    let invariant = if declared { "\n  invariant small(leaf): leaf.v <= 9_u64;" } else { "" };
    let ty = format!("{}Leaf{}", "Fork<".repeat(depth), ">".repeat(depth));
    format!(
        "struct Leaf {{\n  v: u64;{invariant}\n}}\n\nstruct Fork<T: drop> {{\n  left: Box<T>;\n  right: Box<T>;\n}}\n\nfn need(x: &{ty}) -> r: unit pure {{\n  return unit;\n}}\n\nfn pass(x: {ty}) -> r: unit pure {{\n  need(x: &x);\n  need(x: &x);\n  return unit;\n}}\n{MAIN}"
    )
}

/// Three elapsed samples of `run`, after one counted run: requests, bytes
/// and nanoseconds. The samples only size later batches.
fn sample<T>(mut run: impl FnMut() -> T) -> (usize, usize, [u128; 3]) {
    let (result, (requests, bytes)) = carry_meter::measure(&mut run);
    drop(black_box(result));
    let times: [u128; 3] = std::array::from_fn(|_| {
        let start = Instant::now();
        let result = black_box(run());
        let elapsed = start.elapsed().as_nanos();
        drop(result);
        elapsed
    });
    (requests, bytes, times)
}

#[test]
fn carry_calibrate() {
    let Some(depths) = std::env::var_os("CARRY_CALIBRATE") else {
        return;
    };
    let dump = std::env::var_os("CARRY_DUMP").expect("CARRY_DUMP names the output directory");
    let depths: Vec<usize> = depths.to_str().unwrap().split(',').map(|depth| depth.trim().parse().unwrap()).collect();
    assert_eq!(carry_meter::measure(|| ()).1, (0, 0));
    let (bytes, reading) = carry_meter::measure(|| Vec::<u8>::with_capacity(black_box(41)));
    drop(black_box(bytes));
    assert_eq!(reading, (1, 41));
    let target = Path::new(&dump).join("calibration.jsonl");
    std::fs::write(&target, "").unwrap();
    for &depth in &depths {
        for declared in [false, true] {
            let source = fork(depth, declared);
            let relations = Relations::start();
            let recording = Recording::keeping(&["pass", "need"]);
            let started = Instant::now();
            let refusal = with_semantics(source.as_bytes(), |outcome| match outcome {
                crate::SemanticOutcome::Complete(_) => None,
                other => Some(format!("{other:?}")),
            });
            let checked = started.elapsed().as_millis();
            let (_, forms) = recording.finish();
            drop(relations.finish());
            let mut line = format!("{{\"depth\":{depth},\"declared\":{declared},\"check_ms\":{checked},\"refusal\":{}", refusal.as_deref().map_or_else(|| "null".to_owned(), quoted));
            for name in ["pass", "need"] {
                let Some(form) = forms.iter().find(|form| form.function.name == name) else {
                    write!(line, ",\"{name}\":null").unwrap();
                    continue;
                };
                let root = form.function.parameters[0].ty;
                let types = form.types();
                let mut state = form.state().expect("the state forms");
                probe::start();
                let (sources, work) = form.judged(&mut state, Shortcuts::On).expect("the walk forms");
                let calls = probe::finish();
                let answers = carried_answers(&sources);
                let calls_text: Vec<String> = calls.iter().map(|call| format!("[{},{},{}]", call.line, call.prefixes, call.items.len())).collect();
                let call_points: Vec<Point> = form
                    .form
                    .blocks
                    .iter()
                    .enumerate()
                    .flat_map(|(block, ir)| {
                        ir.instructions.iter().enumerate().filter_map(move |(index, instruction)| {
                            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })).then(|| Point::at(block, index).ok()).flatten()
                        })
                    })
                    .collect();
                let goals: Vec<usize> = call_points.iter().map(|at| answers.iter().filter(|(point, _)| point == at).count()).collect();
                let refuted = answers.iter().filter(|(_, answer)| answer.outcome != Outcome::Proved).count();
                let facts = match call_points.first() {
                    Some(at) => state.facts(*at).map(|facts| facts.len()).unwrap_or(usize::MAX),
                    None => state.facts(Point::at(0, 0).unwrap()).map(|facts| facts.len()).unwrap_or(usize::MAX),
                };
                let items = carried(root, types, &form.contracts);
                let subject = Subject {
                    root: Root::Parameter(0),
                    version: Version::Entry,
                    referent: form.function.parameters[0].mode == CheckedMode::Reference,
                };
                let enumerate = sample(|| carried(root, types, &form.contracts));
                let lifting = sample(|| items.iter().map(|item| lift(item, &subject).map(|lifted| lifted.is_ok())).collect::<Vec<_>>());
                let walk = sample(|| {
                    let mut state = form.state().unwrap();
                    form.judged(&mut state, Shortcuts::On).unwrap()
                });
                write!(
                    line,
                    ",\"{name}\":{{\"calls\":[{}],\"items\":{},\"goals\":{goals:?},\"answers\":{},\"refuted\":{refuted},\"facts\":{facts},\"unformed\":{},\"work\":{},\"enumerate\":[{},{},{:?}],\"lift\":[{},{},{:?}],\"walk\":[{},{},{:?}]}}",
                    calls_text.join(","),
                    items.len(),
                    answers.len(),
                    quoted(&format!("{:?}", sources.unformed)),
                    quoted(&format!("{work:?}")),
                    enumerate.0, enumerate.1, enumerate.2,
                    lifting.0, lifting.1, lifting.2,
                    walk.0, walk.1, walk.2,
                )
                .unwrap();
            }
            line.push('}');
            eprintln!("calibration {line}");
            let mut text = std::fs::read_to_string(&target).unwrap();
            text.push_str(&line);
            text.push('\n');
            std::fs::write(&target, text).unwrap();
        }
    }
}
