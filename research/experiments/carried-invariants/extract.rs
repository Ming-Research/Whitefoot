//! Research extraction for the carried invariant comparison (#1106).
//! prepare.sh stages it as a child of the compiler's adversarial invariant
//! tests in a throwaway copy of the sources, beside probe.rs and
//! probe.patch, so that it can check that fixture's own sources.
//!
//! `carry_extract` checks each input named in `$CARRY_INPUTS`, borrows each
//! analysis form, walks its fact sources again under the
//! compiler's one derivation with the probe started, and writes one JSON
//! line per type instance, carried set, written root and form to
//! `$CARRY_DUMP/<input>.jsonl`. `carry_calibrate` runs the boxed fork of
//! the investigation through the same walk and writes its counters to
//! `$CARRY_DUMP/calibration.jsonl`.

use std::sync::Mutex;
use crate::semantic::check::carry;
use crate::semantic::kernel::state::recording::stream::{self, View};
use std::fmt::Write as _;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use super::super::super::{MAIN, TYPES, with_semantics};
use super::super::{LEAVES, NEED, RUNS};
use super::{CHOICE, LOOK, MEND, NESTED, TWICE};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof, IrTerminator};
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::invariant::probe::{self, Arm, Graphs, quoted};
use crate::semantic::kernel::invariant::{Subject, carried, lift};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Root, Version};
use crate::semantic::kernel::sources::obligations::DraftKind;
use crate::semantic::kernel::sources::{Answer, Sources};
use crate::semantic::kernel::state::recording::Recording;
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::{CheckedMode, CheckedType, FunctionId};
use crate::{CompilerLimits, SourceInput};

/// The calibration source and the invariant tests' own compositions.
fn fixture(name: &str) -> Option<String> {
    let items = match name {
        "fork" => return Some(fork(2, true)),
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
        "module" | "verdict" => {
            let directory = Path::new(paths[0]);
            let graph = match crate::form_module_program_graph(&directory.join("modules.wfg"), limits) {
                Ok(graph) => graph,
                Err(error) => return Some(format!("the module graph does not form {error:?}")),
            };
            let sources = match crate::discover_module_sources(directory, &graph) {
                Ok(sources) => sources,
                Err(error) => return Some(format!("the module sources are not found {error}")),
            };
            let inputs: Vec<_> = sources
                .iter()
                .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
                .collect();
            let entry = crate::ModuleEntry::Named(paths[1]);
            eprintln!("{} {} sources={} entry={}", directory.display(), kind, sources.len(), paths[1]);
            // Each module verdict has its own instance inventory. Observe
            // only the selected entry composition, as the wait census does.
            let result = if kind == "verdict" {
                crate::check_module_entry(&graph, &inputs, entry, limits)
            } else {
                crate::driver::draft_rules::record_wait_restoration_entry(&graph, &inputs, entry, limits, crate::RuleSet::Active)
            };
            result.err().map(|failure| failure.to_string())
        }
        other => panic!("unknown input kind {other}"),
    }
}

/// The node path of the instruction at `point`, as text.
fn site(form: &View<'_>, point: Option<Point>) -> String {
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

/// Recover the guarded boundary from the analysis form too. The proof
/// instruction is where the extra walk starts, not the boundary itself.
fn check_guard(form: &View<'_>, state: &State<'_>, call: &probe::Call) {
    let Some(target) = call.guard else { return };
    let point = call.point.expect("a record has an instruction");
    assert_eq!(point.block, target.block);
    let block = &form.form.blocks[point.block.index()];
    let IrInstruction::Analysis(instruction) = &block.instructions[point.index] else {
        panic!("record outside analysis")
    };
    match instruction {
        IrAnalysisInstruction::Proof(IrProof::Postcondition { .. }) => assert_eq!(target, state.end(point.block)),
        IrAnalysisInstruction::Hold { .. } => assert_eq!(target, point),
        IrAnalysisInstruction::Proof(IrProof::Obligation { record }) => {
            assert!(target.index > point.index);
            if let IrInstruction::Analysis(IrAnalysisInstruction::Construct { .. }) = &block.instructions[target.index] {
                let node = &form.form.analysis.nodes[block.origins[target.index].node.index()];
                let site = &form.function.obligations[*record as usize].site;
                assert!(node.components().starts_with(site.components()) || site.components().starts_with(node.components()));
            } else {
                let (index, _, _) = crate::semantic::kernel::sources::contracts::next_call(state, point).unwrap();
                assert_eq!(index, target.index);
            }
        }
        _ => panic!("unexpected guard at {point:?}"),
    }
}

/// A written root a boundary position names: the class of boundary function
/// that owes or gives it, its point, and its type, `None` where the callee's
/// signature is not among the observed signatures.
struct Written {
    slot: Option<usize>,
    class: &'static str,
    point: Option<Point>,
    root: Option<CheckedType>,
    gap: Option<&'static str>,
}

// A signature names a referent even where the argument supplies no
// single usable window. Resolve this independently of the probe log.
fn reference_gap(state: &mut State<'_>, call: &crate::ir::IrAnalysisCall, position: usize) -> Option<&'static str> {
    let Some((root, path)) = state.window(call, position).expect("argument window") else {
        return Some("no-window");
    };
    state.path_type(root, &path).expect("referent type").is_none().then_some("no-path-type")
}

/// The roots the function's signature and its calls' signatures name, as
/// [REL-3] places them, apart from the walk: each parameter at entry, the
/// result and each written reference at each return, each callee's
/// parameters at a call and its result and written references after it
/// unless the build supplies it, each formed value's type, and each held
/// state's type. The positions the walk does not judge are counted apart:
/// range and run parameters and arguments, and calls through a
/// function-kind formal.
fn written(form: &View<'_>, state: &mut State<'_>, signatures: &carry::Signatures) -> (Vec<Written>, usize) {
    let function = &form.function;
    let mut roots = Vec::new();
    let mut skipped = 0;
    let entry = state.order().first().and_then(|block| {
        let ir = form.form.blocks.get(*block)?;
        Point::at(*block, crate::semantic::kernel::invariant::boundary::entry_index(ir)).ok()
    });
    for (position, parameter) in function.parameters.iter().enumerate() {
        match parameter.mode {
            CheckedMode::Own | CheckedMode::Reference => roots.push(Written { slot: Some(position), class: "entry", point: entry, root: Some(parameter.ty), gap: None }),
            CheckedMode::Range | CheckedMode::Run => skipped += 1,
        }
    }
    let supplied = |id: FunctionId| form.names.supplied.contains(&id);
    let own_writes = state.callee(function.id).map(|row| row.parameter_writes.clone()).unwrap_or_default();
    let mut exit_roots = Vec::new();
    if !supplied(function.id) {
        if function.result_mode == CheckedMode::Own {
            exit_roots.push((None, function.result));
        }
        for (position, parameter) in function.parameters.iter().enumerate() {
            if parameter.mode == CheckedMode::Reference && own_writes.get(position).is_some_and(|writes| !writes.is_empty()) {
                exit_roots.push((Some(position), parameter.ty));
            }
        }
    }
    let mut reached = vec![false; form.form.blocks.len()];
    for &block in state.order() {
        reached[block] = true;
    }
    for (block, ir) in form.form.blocks.iter().enumerate() {
        let inactive = (!reached[block]).then_some("unreachable");
        for (index, instruction) in ir.instructions.iter().enumerate() {
            let point = Point::at(block, index).ok();
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            match instruction {
                IrAnalysisInstruction::Call { .. } | IrAnalysisInstruction::ContextStart { .. }
                | IrAnalysisInstruction::ContextAwait { .. } => {
                    // A bound start launches at its own point. Only its
                    // matching await delivers the result and written arguments.
                    let (call, launch, result) = match instruction {
                        IrAnalysisInstruction::Call { call, result } => (call, true, Some(*result)),
                        IrAnalysisInstruction::ContextStart { call, .. } => (call, true, None),
                        IrAnalysisInstruction::ContextAwait { start, result, .. } => {
                            let (b, Some(i)) = state.definition(*start).expect("await start") else {
                                panic!("await without a defining instruction");
                            };
                            let IrInstruction::Analysis(IrAnalysisInstruction::ContextStart { call, bound: true, .. }) =
                                &form.form.blocks[b].instructions[i] else { panic!("await without a bound start") };
                            (call, false, Some(*result))
                        }
                        _ => unreachable!(),
                    };
                    // A call through a function-kind formal owes the
                    // formal's contract, which the walk lists as not formed.
                    if call.formal_effects.is_some() {
                        skipped += 1;
                        continue;
                    }
                    let modes = &state.callee(call.callee).expect("signature modes").parameter_modes;
                    let signature = signatures.get(&call.callee);
                    let parameter = |position: usize| signature.and_then(|(parameters, _, _)|
                        parameters.get(position)).map(|(_, ty)| *ty);
                    if launch {
                        for (position, argument) in call.arguments.iter().enumerate() {
                            let gap = match modes[position] {
                                CheckedMode::Own => inactive.or_else(|| state.checked(form.form.values[argument.value.index()])
                                    .is_none().then_some("no-value-type")),
                                CheckedMode::Reference => inactive.or_else(|| reference_gap(state, call, position)),
                                CheckedMode::Range | CheckedMode::Run => {
                                    skipped += 1;
                                    continue;
                                }
                            };
                            roots.push(Written { slot: Some(position), class: "launch", point, root: parameter(position), gap });
                        }
                    }
                    if let Some(result) = result.filter(|_| !supplied(call.callee)) {
                        if call.returned_borrow_argument.is_none() {
                            let gap = inactive.or_else(|| state.checked(form.form.values[result.index()])
                                .is_none().then_some("no-value-type"));
                            roots.push(Written { slot: None, class: "deliver", point, root: signature.map(|(_, _, result)| *result), gap });
                        }
                        for (position, argument) in call.arguments.iter().enumerate() {
                            if modes.get(position) == Some(&CheckedMode::Reference)
                                && argument.reference.as_ref().is_some_and(|reference| reference.written)
                            {
                                roots.push(Written {
                                    slot: Some(position),
                                    class: "deliver",
                                    point,
                                    root: parameter(position),
                                    gap: inactive.or_else(|| reference_gap(state, call, position)),
                                });
                            }
                        }
                    }
                }
                IrAnalysisInstruction::Construct { nominal, .. } => {
                    roots.push(Written { slot: None, class: "construction", point, root: Some(CheckedType::Nominal(*nominal)), gap: inactive });
                }
                IrAnalysisInstruction::Hold { new_content, .. } => {
                    let ty = form.form.values.get(new_content.index()).and_then(|ty| state.checked(*ty));
                    roots.push(Written { slot: None, class: "hold", point, root: ty, gap: inactive });
                }
                _ => {}
            }
        }
        if let IrTerminator::Return { .. } = &ir.terminator {
            let end = Point::at(block, ir.instructions.len()).ok();
            for &(slot, root) in &exit_roots {
                roots.push(Written { slot, class: "exit", point: end, root: Some(root), gap: inactive });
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

fn answer_text(form: &View<'_>, point: Point, answer: &Answer) -> String {
    let payload = answer.payload.as_ref().map_or_else(|| "null".to_owned(), |payload| quoted(&format!("{payload:?}")));
    format!(
        "{{\"point\":{},\"site\":{},\"order\":{},\"outcome\":\"{}\",\"claim\":{},\"payload\":{payload}}}",
        point_text(Some(point)),
        quoted(&site(form, Some(point))),
        answer.order,
        outcome_name(&answer.outcome),
        quoted(&format!("{:?}", answer.goal)),
    )
}

/// These rewrites pass their own parameters by reference in ordinal
/// order. Resolve the original reads on the caller's storage independently
/// of the actual argument window. Only after checking the bound problem
/// may we express it in the single owner's coordinates for comparison.
fn mapped_goal(
    name: &str, form: &View<'_>, state: &mut State<'_>, call: &probe::Call, question: &probe::Question,
) -> Option<String> {
    use crate::semantic::kernel::invariant::Carried;
    use crate::semantic::kernel::relation::{DomainSide, Formed, Linear, Read, Step};
    use crate::semantic::kernel::sources::Claim;
    let width = if let Some(spec) = name.strip_prefix("boundary-") {
        if spec.split('-').next().unwrap().len() == 2 { 1 } else { 2 }
    } else if matches!(name, "derived" | "derived-split" | "fork-whole" | "fork-split") {
        1
    } else {
        return None;
    };
    let slot = call.slot.expect("owner parameter");
    let subject = Subject { root: Root::Parameter(slot), version: Version::Entry, referent: true };
    let (path, declaring, rank) = &call.items[question.item];
    let mut item = Carried {
        path: path.clone(), declaring: *declaring,
        invariant: form.contracts.invariants(*declaring)[rank.expect("declaration")].clone(),
    };
    assert!(question.draft && question.goal.assuming.is_empty());
    assert_eq!(Some(question.at), call.point);
    match (lift(&item, &subject).unwrap().unwrap(), &question.goal.claim) {
        (Formed::Plain(relation), Claim::Relation(actual)) => {
            let expected = relation.map_keys(&mut |read| {
                assert_eq!(read.root, subject.root);
                let storage = Read { version: Version::AtPoint, ..read.clone() };
                let value = state.value_of(question.at, &storage).unwrap().expect("owner field");
                Linear { terms: vec![(value, 1)], constant: 0 }
            }).unwrap();
            assert_eq!(actual, &expected, "{name} wrong claim binding");
        }
        (Formed::Forall(expected), Claim::Clause { clause, at, roots }) => {
            assert_eq!(clause, &expected, "{name} changed clause");
            assert_eq!(*at, question.at);
            let storage = Read {
                root: subject.root.clone(), steps: vec![], version: Version::AtPoint, domain: DomainSide::HoldsWhereDefined,
            };
            let value = state.value_of(*at, &storage).unwrap().expect("owner storage");
            assert_eq!(roots, &vec![(subject.root.clone(), Version::Entry, value)], "{name} wrong clause binding");
        }
        _ => panic!("{name} changed claim kind"),
    }
    let Step::Field(field) = &mut item.path[0] else { panic!("missing owner field") };
    *field += slot * width;
    let whole = Subject { root: Root::Parameter(0), ..subject };
    Some(format!("{:?}", lift(&item, &whole).unwrap().unwrap()))
}

fn question_text(question: &probe::Question, mapped: Option<String>) -> String {
    let mapped = mapped.as_deref().map_or_else(|| "null".to_owned(), quoted);
    format!(r#"{{"sequence":{},"item":{},"point":{},"draft":{},"answered":{},"goal":{},"mapped":{mapped}}}"#,
        question.sequence, question.item, point_text(Some(question.at)), question.draft, question.answered,
        quoted(&format!("{:?}", question.goal)))
}

/// Change one thing at a time, always starting with a fresh state. Compare
/// the complete source records, including guards, unanswered goals, selected
/// exits, draft order, the residual in the payload and all repairs.
fn compare_arms(
    form: &View<'_>,
    calls: &[probe::Call],
    sources: &Sources,
    work: crate::semantic::kernel::derive::search::Work,
) {
    let arms = [Arm::Reverse, Arm::Cached, Arm::Grouped];
    let compare = |arm| {
        let mut state = form.state().expect("the state forms");
        probe::start_arm(arm);
        let (actual, spent) = form.judged(&mut state, Shortcuts::On).expect("the replay forms");
        let hits = probe::hits();
        let replay = probe::finish();
        assert_eq!(replay.len(), calls.len());
        for (old, new) in calls.iter().zip(&replay) {
            assert_eq!((old.point, old.line, old.root), (new.point, new.line, new.root));
            assert_eq!((old.slot, old.guard), (new.slot, new.guard));
            assert_eq!(old.items, new.items, "{arm:?} {}", form.function.name);
            assert_eq!(old.questions, new.questions, "carried problems differ for {arm:?} {}", form.function.name);
        }
        assert_eq!(&actual, sources, "{arm:?} {}", form.function.name);
        if arm != Arm::Grouped || hits == 0 {
            assert_eq!(spent, work, "{arm:?} {}", form.function.name);
        }
        if arm == Arm::Cached {
            let unique: std::collections::HashSet<_> = calls.iter().map(|c| c.root).collect();
            assert_eq!(hits, calls.len() - unique.len());
        }
        let visits: usize = replay.iter().map(|c| c.prefixes).sum();
        eprintln!("replay {} {arm:?} hits={hits} prefixes={visits} work={spent:?}", form.function.name);
    };
    // The time-consuming comparisons at depth ten can share the read-only
    // form. Each uses fresh state and its own thread-local probe, after
    // all samples. Keep this mode out of elapsed measurements.
    if std::env::var_os("CARRY_PARALLEL_REPLAY").is_some() {
        assert!(std::env::var_os("CARRY_ELAPSED").is_none());
        std::thread::scope(|scope| {
            for arm in arms {
                scope.spawn(move || compare(arm));
            }
        });
    } else {
        for arm in arms {
            compare(arm);
        }
    }
}

#[derive(Default)]
struct Collector {
    name: String,
    count: usize,
    graphs: Graphs,
    failures: usize,
    out: String,
}

static COLLECTOR: Mutex<Option<Collector>> = Mutex::new(None);

fn collect(form: &View<'_>) {
    let mut collector = COLLECTOR.lock().unwrap();
    let Collector { name, count, graphs, failures, out } = collector.as_mut().unwrap();
    let index = *count;
    *count += 1;
    let active = carry::ACTIVE.lock().unwrap();
    let inventory = active.as_ref().unwrap();
    let phase = inventory.phase;
    if index % 50 == 0 {
        eprintln!("{name} form {index} {}", form.function.name);
    }
    graphs.next_form();
    let types = form.types();
    let mut state = match form.state() {
        Ok(state) => state,
        Err(failure) => {
            *failures += 1;
            writeln!(out, "{{\"kind\":\"form\",\"form\":{index},\"phase\":\"{phase}\",\"function\":{},\"fid\":{},\"state\":{}}}", quoted(&form.function.name), form.function.id.0, quoted(&failure.0)).unwrap();
            return;
        }
    };
    probe::start();
    let judged = form.judged(&mut state, Shortcuts::On);
    let calls = probe::finish();
    let (sources, work) = match judged {
        Ok(judged) => judged,
        Err(failure) => {
            *failures += 1;
            writeln!(out, "{{\"kind\":\"form\",\"form\":{index},\"phase\":\"{phase}\",\"function\":{},\"fid\":{},\"walk\":{}}}", quoted(&form.function.name), form.function.id.0, quoted(&failure.0)).unwrap();
            return;
        }
    };
    if std::env::var_os("CARRY_COMPARE").is_some() {
        compare_arms(form, &calls, &sources, work);
    }
    for (ordinal, call) in calls.iter().enumerate() {
        check_guard(form, &state, call);
        let questions = call.questions.iter().map(|q| {
            question_text(q, mapped_goal(name, form, &mut state, call, q))
        }).collect::<Vec<_>>().join(",");
        let root = graphs.intern(call.root, types, form.contracts);
        let mut items = String::new();
        for (position, (path, declaring, rank)) in call.items.iter().enumerate() {
            let declaring = graphs.intern(CheckedType::Nominal(*declaring), types, form.contracts);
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
            "{{\"kind\":\"call\",\"form\":{index},\"ordinal\":{ordinal},\"slot\":{},\"guard\":{},\"file\":{},\"line\":{},\"point\":{},\"site\":{},\"root\":{root},\"prefixes\":{},\"items\":[{items}],\"questions\":[{questions}]}}",
            call.slot.map_or(-1, i64::from),
            point_text(call.guard),
            quoted(call.file),
            call.line,
            point_text(call.point),
            quoted(&site(form, call.point)),
            call.prefixes,
        )
        .unwrap();
    }
    let (roots, skipped) = written(form, &mut state, &inventory.signatures);
    for (position, root) in roots.iter().enumerate() {
        let id = root.root.map_or_else(|| "null".to_owned(), |ty| graphs.intern(ty, types, form.contracts).to_string());
        let gap = root.gap.map_or_else(|| "null".to_owned(), quoted);
        writeln!(out, "{{\"kind\":\"written\",\"form\":{index},\"position\":{position},\"slot\":{},\"class\":\"{}\",\"point\":{},\"root\":{id},\"gap\":{gap}}}", root.slot.map_or(-1, |n| n as i64), root.class, point_text(root.point)).unwrap();
    }
    let answers = carried_answers(&sources);
    let texts: Vec<String> = answers.iter().map(|(point, answer)| answer_text(form, *point, answer)).collect();
    writeln!(
        out,
        "{{\"kind\":\"form\",\"form\":{index},\"phase\":\"{phase}\",\"function\":{},\"fid\":{},\"calls\":{},\"positions\":{},\"skipped\":{skipped},\"unformed\":{},\"work\":{},\"answers\":[{}]}}",
        quoted(&form.function.name),
        form.function.id.0,
        calls.len(),
        roots.len(),
        quoted(&format!("{:?}", sources.unformed)),
        quoted(&format!("{work:?}")),
        texts.join(","),
    )
    .unwrap();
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
        eprintln!("checking {name} ({kind})");
        if kind == "module" {
            let verdict = check_input("verdict", paths);
            eprintln!("ordinary entry verdict for {name}: {verdict:?}");
        }
        *COLLECTOR.lock().unwrap() = Some(Collector { name: name.into(), ..Collector::default() });
        *carry::ACTIVE.lock().unwrap() = Some(carry::Inventory::default());
        *stream::CONSUMER.lock().unwrap() = Some(collect);
        let relations = Relations::start();
        let recording = Recording::keeping_all();
        let refusal = check_input(kind, paths);
        let (_, kept) = recording.finish();
        drop(relations.finish());
        assert!(kept.is_empty());
        *stream::CONSUMER.lock().unwrap() = None;
        let inventory = carry::ACTIVE.lock().unwrap().take().unwrap();
        let Collector { mut out, graphs, failures, count, .. } = COLLECTOR.lock().unwrap().take().unwrap();
        out.push_str(&inventory.rows);
        for row in graphs.rows(&inventory) {
            writeln!(out, "{{\"kind\":\"type\",{}", &row[1..]).unwrap();
        }
        writeln!(
            out,
            "{{\"kind\":\"input\",\"name\":{},\"input_kind\":\"{kind}\",\"paths\":{},\"refusal\":{},\"forms\":{},\"links\":{},\"failures\":{failures},\"conflicts\":{}}}",
            quoted(name),
            quoted(&paths.join(" ")),
            refusal.as_deref().map_or_else(|| "null".to_owned(), quoted),
            count,
            inventory.links,
            quoted(&graphs.conflicts.join(" | ")),
        )
        .unwrap();
        let target = Path::new(&dump).join(format!("{name}.jsonl"));
        std::fs::write(&target, out).unwrap_or_else(|error| panic!("{}: {error}", target.display()));
        eprintln!("extracted {name}: {} forms, refusal {:?}, {failures} failures", count, refusal.as_deref().map(|text| text.lines().next().unwrap_or("")));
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

/// A single allocation reading, followed only on the NUC by 11 batches.
/// Choose the batch in the first executable and replay its size verbatim
/// in the control. Each repetition includes dropping the fresh result.
fn sample<T>(plan: &mut std::collections::VecDeque<usize>, mut run: impl FnMut() -> T) -> String {
    let (result, (requests, bytes)) = carry_meter::measure(&mut run);
    drop(black_box(result));
    let allocated = if carry_meter::ENABLED { format!("{requests},{bytes}") } else { "null,null".into() };
    let mut times = Vec::new();
    if std::env::var_os("CARRY_ELAPSED").is_some() {
        let mut batch = |count: usize| {
            let start = Instant::now();
            for _ in 0..count {
                drop(black_box(run()));
            }
            start.elapsed().as_nanos()
        };
        let mut count = 1;
        if carry_meter::ENABLED {
            while batch(count) < 1_000_000 && count < 65536 { count *= 2; }
        } else {
            count = plan.pop_front().expect("one batch length per sample");
            assert!(count.is_power_of_two() && count <= 65536);
            let mut warm = 1;
            while warm <= count {
                batch(warm);
                warm *= 2;
            }
        }
        times.push(count as u128);
        times.extend((0..11).map(|_| batch(count)));
    }
    format!("[{allocated},{times:?}]")
}

/// Same list and one lift per item in the ordinary sweep and in the
/// separate allocation-only request. Neither counts actual walk lifts.
fn list_samples(
    form: &crate::semantic::kernel::state::recording::KeptForm,
    plan: &mut std::collections::VecDeque<usize>,
) -> (usize, String, String) {
    let root = form.function.parameters[0].ty;
    let types = form.types();
    let items = carried(root, types, &form.contracts);
    let subject = Subject {
        root: Root::Parameter(0),
        version: Version::Entry,
        referent: form.function.parameters[0].mode == CheckedMode::Reference,
    };
    let enumerate = sample(plan, || carried(root, types, &form.contracts));
    let lifting = sample(plan, || items.iter().map(|item| lift(item, &subject).unwrap().unwrap()).collect::<Vec<_>>());
    (items.len(), enumerate, lifting)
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
    assert_eq!(reading, if carry_meter::ENABLED { (1, 41) } else { (0, 0) });
    let mut plan = std::env::var("CARRY_BATCH_PLAN").unwrap_or_default()
        .split_whitespace().map(|count| count.parse::<usize>().unwrap()).collect();
    let isolated = std::env::var_os("CARRY_ISOLATED").is_some();
    let target = Path::new(&dump).join(if isolated { "isolated.jsonl" } else { "calibration.jsonl" });
    std::fs::write(&target, "").unwrap();
    // Keep the full input and recording even for the independent
    // entry and allocation requests.
    let functions: &[&str] = if isolated {
        assert!(std::env::var_os("CARRY_ELAPSED").is_none() && std::env::var_os("CARRY_NEED_ONLY").is_none());
        &["pass"]
    } else if std::env::var_os("CARRY_NEED_ONLY").is_some() {
        assert!(std::env::var_os("CARRY_ELAPSED").is_none());
        &["need"]
    } else {
        &["need", "pass"]
    };
    let variants: &[bool] = match std::env::var("CARRY_VARIANT").as_deref() {
        Ok("empty") => &[false],
        Ok("leaf") => &[true],
        Err(_) | Ok("both") => &[false, true],
        other => panic!("unknown variant {other:?}"),
    };
    for &depth in &depths {
        for &declared in variants {
            eprintln!("forming fork depth={depth} declared={declared}");
            let source = fork(depth, declared);
            std::fs::write(Path::new(&dump).join(format!("fork-{depth}-{declared}.wf")), &source).unwrap();
            let relations = Relations::start();
            let recording = Recording::keeping(&["pass", "need"]);
            let refusal = with_semantics(source.as_bytes(), |outcome| match outcome {
                crate::SemanticOutcome::Complete(_) => None,
                other => Some(format!("{other:?}")),
            });
            let (_, forms) = recording.finish();
            drop(relations.finish());
            let mut line = format!("{{\"depth\":{depth},\"declared\":{declared},\"refusal\":{}", refusal.as_deref().map_or_else(|| "null".to_owned(), quoted));
            // Keep completed observations visible if a later replay stops.
            for &name in functions {
                let Some(form) = forms.iter().find(|form| form.function.name == name) else {
                    write!(line, ",\"{name}\":null").unwrap();
                    continue;
                };
                if isolated {
                    assert!(declared);
                    let (count, enumerate, lifting) = list_samples(form, &mut plan);
                    assert_eq!(count, 1 << depth);
                    write!(line, ",\"isolated\":{{\"items\":{count},\"enumerate\":{enumerate},\"lift\":{lifting}}}").unwrap();
                    continue;
                }
                let root = form.function.parameters[0].ty;
                eprintln!("judging fork depth={depth} declared={declared} {name}");
                let types = form.types();
                let mut state = form.state().expect("the state forms");
                probe::start_lifts(std::env::var_os("CARRY_DUPLICATE").is_some());
                let (sources, work) = form.judged(&mut state, Shortcuts::On).expect("the walk forms");
                let lifts = probe::lift_report();
                let calls = probe::finish();
                for call in calls.iter().filter(|call| call.root == root) {
                    assert_eq!(call.items.len(), if declared { 1 << depth } else { 0 });
                    for (i, (path, owner, rank)) in call.items.iter().enumerate() {
                        let expected: Vec<_> = (0..depth).rev().flat_map(|j| [(i >> j) & 1, 0]).collect();
                        assert_eq!(probe::ordinals(root, path, types), Some(expected));
                        assert_eq!(*rank, Some(0));
                        assert_eq!(types.nominals[owner.0 as usize].name, "Leaf");
                    }
                }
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
                let entry = calls.first().and_then(|call| call.point).expect("entry point");
                let entry_point = point_text(Some(entry));
                let launches = call_points.iter().map(|&p| point_text(Some(p))).collect::<Vec<_>>().join(",");
                // The depth-zero parameter is itself Leaf. Its two active
                // obligations occur before the corresponding call points.
                let mut records = Vec::new();
                for (block, ir) in form.form.blocks.iter().enumerate() {
                    for (index, instruction) in ir.instructions.iter().enumerate() {
                        if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation { record })) = instruction {
                            let slot = &sources.answers[*record as usize];
                            assert!(matches!(slot, crate::semantic::kernel::sources::Slot::One(a) if a.outcome == Outcome::Proved));
                            records.push(point_text(Point::at(block, index).ok()));
                        }
                    }
                }
                let records = records.join(",");
                let facts = state.facts(entry).expect("entry facts").len();
                eprintln!("judged {name} depth={depth} facts={facts} goals={goals:?} refuted={refuted} lifts={lifts} work={work:?}");
                let (count, enumerate, lifting) = list_samples(form, &mut plan);
                let walk = sample(&mut plan, || {
                    let mut state = form.state().unwrap();
                    form.judged(&mut state, Shortcuts::On).unwrap()
                });
                write!(
                    line,
                    ",\"{name}\":{{\"lifts\":{lifts},\"entry\":{entry_point},\"launches\":[{launches}],\"records\":[{records}],\"calls\":[{}],\"items\":{},\"goals\":{goals:?},\"answers\":{},\"refuted\":{refuted},\"facts\":{facts},\"unformed\":{},\"work\":{},\"enumerate\":{enumerate},\"lift\":{lifting},\"walk\":{walk}}}",
                    calls_text.join(","),
                    count,
                    answers.len(),
                    quoted(&format!("{:?}", sources.unformed)),
                    quoted(&format!("{work:?}")),
                )
                .unwrap();
                eprintln!("before replay {line}}}");
                compare_arms(&View::kept(form), &calls, &sources, work);
            }
            line.push('}');
            eprintln!("calibration {line}");
            use std::io::Write;
            let mut output = std::fs::OpenOptions::new().append(true).open(&target).unwrap();
            writeln!(output, "{line}").unwrap();
        }
    }
    assert!(plan.is_empty(), "unused control batches");
}
