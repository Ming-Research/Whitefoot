//! An entry's signature is judged apart from its module's own verdict, so
//! a verdict already held for the module is used and its bodies are not
//! checked again. Each test plants a verdict no check of the records would
//! give, which only a reuse can return.

use super::{CacheDirectory, module_inputs};
use crate::driver::entry_signatures::{
    ENTRY_SIGNATURES, require_selected_verdicts, signature_material, signature_requests,
};
use crate::driver::{
    BuildCache, CheckOutcome, CheckVerdict, MODULE_VERDICTS, ModuleCheck, composition_inputs,
    content_digest, encode_outcome, entry_selection, entry_verdict, module_verdict,
    with_library_records,
};
use crate::{CompilerLimits, ModuleEntry, SourceInput};

const INTERFACE: &[u8] =
    b"public fn run() -> status: std::process::ExitStatus pure doc \"Runs.\";\n";
const BODY: &[u8] = b"fn run() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n\nfn other() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 1_u8);\n}\n\nfn plain() -> result: unit pure {\n  return unit;\n}\n";
const ENTRIES: [ModuleEntry<'static>; 2] = [
    ModuleEntry::Named("app"),
    ModuleEntry::Function {
        module: "pkg",
        function: "other",
    },
];

fn graph() -> crate::ModuleGraph {
    crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg: [std::process];\n\nentry app = pkg::run;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms")
}

/// The rejection of the same module with a fault in its body.
fn planted() -> CheckOutcome {
    let body = [
        BODY,
        b"\nfn faulty() -> result: u8 pure {\n  return unit;\n}\n".as_slice(),
    ]
    .concat();
    let graph = graph();
    let records = [("module.wfm", INTERFACE), ("body.wf", body.as_slice())];
    let inputs = module_inputs(&graph, &records);
    let outcome = module_verdict(
        &graph,
        &inputs,
        "pkg",
        false,
        CompilerLimits::default(),
        None,
    )
    .expect("a module verdict")
    .outcome()
    .clone();
    assert!(matches!(outcome, CheckOutcome::Rejected { .. }));
    outcome
}

fn store(cache: &BuildCache, check: &ModuleCheck<'_>, outcome: &CheckOutcome) {
    let reading = content_digest(&check.reading);
    cache
        .store(
            MODULE_VERDICTS,
            &check.material,
            &encode_outcome(outcome, &reading),
        )
        .expect("the cache stores a verdict");
}

#[test]
fn a_composition_uses_the_verdict_held_for_its_entry_module() {
    let limits = CompilerLimits::default();
    let graph = graph();
    let records = [("module.wfm", INTERFACE), ("body.wf", BODY)];
    let inputs = module_inputs(&graph, &records);
    let known = |outcome| {
        [CheckVerdict {
            subject: "pkg".to_owned(),
            outcome,
            reused: false,
        }]
    };
    let directory = CacheDirectory::new("entry-module-verdict");
    let cache = directory.open();
    let complete = with_library_records(&graph, &inputs);
    let target = graph.module_named("pkg").expect("the module is registered");
    store(
        &cache,
        &ModuleCheck::new(&graph, &complete, target, false),
        &planted(),
    );
    let planted = planted();
    for entry in ENTRIES {
        let outcome = |cache, known: &[CheckVerdict]| {
            entry_verdict(&graph, &inputs, entry, limits, cache, known)
                .expect("a composition verdict")
                .outcome()
                .clone()
        };
        assert!(matches!(outcome(None, &[]), CheckOutcome::Accepted { .. }));
        assert_eq!(outcome(None, &known(planted.clone())), planted);
        assert_eq!(outcome(Some(&cache), &[]), planted);
    }
    // An accepted module says nothing of a function selected as its entry.
    let accepted = CheckOutcome::Accepted {
        pending: Vec::new(),
    };
    let plain = ModuleEntry::Function {
        module: "pkg",
        function: "plain",
    };
    let verdict = entry_verdict(&graph, &inputs, plain, limits, None, &known(accepted))
        .expect("a composition verdict");
    assert!(matches!(verdict.outcome(),
        CheckOutcome::Rejected { rule, .. } if rule.as_deref() == Some("PROG-3")));
}

#[test]
fn an_entry_that_does_not_fit_leaves_its_module_accepted() {
    let limits = CompilerLimits::default();
    let graph = graph();
    let records = [("module.wfm", INTERFACE), ("body.wf", BODY)];
    let inputs = module_inputs(&graph, &records);
    let directory = CacheDirectory::new("entry-misfit");
    let cache = directory.open();
    let plain = ModuleEntry::Function {
        module: "pkg",
        function: "plain",
    };
    let composition = entry_verdict(&graph, &inputs, plain, limits, Some(&cache), &[])
        .expect("a composition verdict");
    assert!(matches!(composition.outcome(),
        CheckOutcome::Rejected { rule, .. } if rule.as_deref() == Some("PROG-3")));
    let module = module_verdict(&graph, &inputs, "pkg", false, limits, Some(&cache))
        .expect("a module verdict");
    assert!(matches!(module.outcome(), CheckOutcome::Accepted { .. }));
}

#[test]
fn a_build_uses_the_verdict_held_for_its_entry_module_and_records_the_signatures() {
    let limits = CompilerLimits::default();
    let graph = graph();
    // The body does not fit its result type.
    let body = b"fn run() -> status: std::process::ExitStatus pure {\n  return 0_u8;\n}\n\nfn other() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 1_u8);\n}\n";
    let records: [(&str, &[u8]); 2] = [("module.wfm", INTERFACE), ("body.wf", body)];
    let inputs = module_inputs(&graph, &records);
    let inputs = with_library_records(&graph, &inputs);
    let directory = CacheDirectory::new("entry-module-build");
    let cache = directory.open();
    let target = graph.module_named("pkg").expect("the module is registered");
    let check = ModuleCheck::new(&graph, &inputs, target, false);
    store(
        &cache,
        &check,
        &CheckOutcome::Accepted {
            pending: Vec::new(),
        },
    );
    for entry in ENTRIES {
        let selection = entry_selection(&graph, entry).expect("the entry is selected");
        let (modules, _) = composition_inputs(&graph, &inputs, target);
        let required = |cache| {
            require_selected_verdicts(&graph, &inputs, &modules, limits, cache, Some(&selection))
        };
        assert!(required(None).is_err(), "a fresh check reads the body");
        required(Some(&cache)).expect("the held verdict is used");
        let entries = signature_requests(&graph, target, Some(&selection));
        assert_eq!(
            cache
                .load(
                    ENTRY_SIGNATURES,
                    &signature_material(&check, &entries, limits)
                )
                .as_deref(),
            Some(b"fit".as_slice())
        );
    }
}

/// A function that returns exit code zero.
fn exits(header: &str) -> String {
    format!("fn {header} pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n")
}

fn published(header: &str) -> String {
    format!("public fn {header} pure doc \"Entry.\";\n")
}

/// The rule, file and line of the first rejection of the whole program.
fn rejection(graph: &str, records: &[(&str, &[u8])]) -> Option<(String, String, u64)> {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_graph(SourceInput::new("modules.wfg", graph.as_bytes()), limits)
        .expect("the graph forms");
    let inputs = module_inputs(&graph, records);
    let failure = crate::check_module_program(&graph, &inputs, limits).err()?;
    let place = failure.location().expect("a rejection has a place");
    Some((
        failure.rule_id().unwrap_or("no rule").to_owned(),
        place.path().to_owned(),
        place.line(),
    ))
}

fn at(rule: &str, file: &str, line: u64) -> Option<(String, String, u64)> {
    Some((rule.to_owned(), file.to_owned(), line))
}

/// [DIAG-4] signature closure reports the first rejection in source order,
/// whatever order the graph names the entries in.
#[test]
fn the_first_wrong_entry_in_source_order_is_reported() {
    let interface = [
        published("first() -> status: unit"),
        published("second() -> status: unit"),
    ]
    .join("\n");
    let body = b"fn first() -> status: unit pure {\n  return unit;\n}\n\nfn second() -> status: unit pure {\n  return unit;\n}\n";
    let records: [(&str, &[u8]); 2] = [("module.wfm", interface.as_bytes()), ("body.wf", body)];
    let found = [
        "entry a = pkg::first;\n\nentry b = pkg::second;\n",
        "entry b = pkg::second;\n\nentry a = pkg::first;\n",
    ]
    .map(|entries| rejection(&format!("pkg: [std::process];\n\n{entries}"), &records));
    // Both records write `first` on their first line.
    let found = found.map(|found| found.map(|(rule, _, line)| (rule, line)));
    let first = Some(("PROG-3".to_owned(), 1));
    assert_eq!(found, [first.clone(), first]);
}

/// [PROG-3] is located at the entry's declaration. A public function's is in
/// its interface record, and what the implementation record writes is its
/// definition [MOD-15], which may still be missing [MOD-8].
#[test]
fn a_wrong_public_entry_is_located_at_its_interface_declaration() {
    let interface = published("run() -> status: unit");
    let written = b"fn run() -> status: unit pure {\n  return unit;\n}\n".as_slice();
    let other = b"fn other() -> result: unit pure {\n  return unit;\n}\n".as_slice();
    let found = [written, other].map(|body| {
        rejection(
            "pkg: [std::process];\n\nentry app = pkg::run;\n",
            &[("module.wfm", interface.as_bytes()), ("body.wf", body)],
        )
    });
    let declaration = at("PROG-3", "module.wfm", 1);
    assert_eq!(found, [declaration.clone(), declaration]);
}

/// [DIAG-4] a composition gives the same rejection whether the entry module's
/// own rejection is computed with it or already held: a wrong entry comes
/// before the module's fault of a later stage either way.
#[test]
fn a_held_rejection_of_a_later_stage_does_not_hide_a_wrong_entry() {
    let limits = CompilerLimits::default();
    let graph = graph();
    let interface = published("run() -> status: unit");
    let run = "fn run() -> status: unit pure {\n  return unit;\n}\n";
    let mut wrong = Vec::new();
    for (rule, fault) in [
        (
            "FN-1",
            "fn helper() -> result: u8 pure {\n  return unit;\n}\n",
        ),
        (
            "EFF-1",
            "fn helper(value: u8) -> result: unit reads(value) {\n  return unit;\n}\n",
        ),
    ] {
        let body = format!("{run}\n{fault}");
        let records = [
            ("module.wfm", interface.as_bytes()),
            ("body.wf", body.as_bytes()),
        ];
        let inputs = module_inputs(&graph, &records);
        let held =
            module_verdict(&graph, &inputs, "pkg", false, limits, None).expect("a module verdict");
        assert!(
            matches!(held.outcome(), CheckOutcome::Rejected { rule: found, .. } if found.as_deref() == Some(rule)),
            "{rule}"
        );
        for known in [&[][..], std::slice::from_ref(&held)] {
            let verdict = entry_verdict(
                &graph,
                &inputs,
                ModuleEntry::Named("app"),
                limits,
                None,
                known,
            )
            .expect("a composition verdict");
            let CheckOutcome::Rejected { rule: found, .. } = verdict.outcome() else {
                panic!("a unit entry was accepted");
            };
            if found.as_deref() != Some("PROG-3") {
                wrong.push((rule, known.len(), found.clone()));
            }
        }
    }
    assert!(wrong.is_empty(), "another rule hid PROG-3: {wrong:?}");
}

/// [DIAG-4] signature closure is complete before interface correspondence
/// [MOD-15] begins, so a wrong entry comes before a definition that differs.
#[test]
fn a_wrong_entry_precedes_a_definition_that_differs() {
    for (result, value, expected) in [
        (
            "std::process::ExitStatus",
            "std::process::exit_status(code: 0_u8)",
            "MOD-15",
        ),
        ("unit", "unit", "PROG-3"),
    ] {
        let interface = [
            published(&format!("run() -> status: {result}")),
            published("helper() -> result: u8"),
        ]
        .join("\n");
        let body = format!(
            "fn run() -> status: {result} pure {{\n  return {value};\n}}\n\nfn helper() -> result: u16 pure {{\n  return 0_u16;\n}}\n"
        );
        let (rule, file, line) = rejection(
            "pkg: [std::process];\n\nentry app = pkg::run;\n",
            &[
                ("module.wfm", interface.as_bytes()),
                ("body.wf", body.as_bytes()),
            ],
        )
        .expect("the program has a fault");
        assert_eq!(rule, expected, "{file}:{line}");
    }
}

/// [DIAG-4] MOD-14 and PROG-3 share the signature closure stage, so the one
/// whose site is written first is reported.
#[test]
fn a_wrong_entry_and_a_private_name_are_reported_in_source_order() {
    let entry = published("run() -> status: unit");
    let leaking = published("leak(value: Hidden) -> result: unit");
    let hidden = "struct Hidden {\n  value: u8;\n}\n";
    let body = b"fn run() -> status: unit pure {\n  return unit;\n}\n\nfn leak(value: Hidden) -> result: unit pure {\n  return unit;\n}\n";
    for (interface, expected) in [
        ([leaking.as_str(), entry.as_str(), hidden], "MOD-14"),
        ([entry.as_str(), leaking.as_str(), hidden], "PROG-3"),
    ] {
        let interface = interface.join("\n");
        let found = rejection(
            "pkg: [std::process];\n\nentry app = pkg::run;\n",
            &[("module.wfm", interface.as_bytes()), ("body.wf", body)],
        );
        assert_eq!(found, at(expected, "module.wfm", 1));
    }
}

/// [MOD-4] every use of an alias resolves to its target's own identity, and
/// [PROG-3] compares that identity: another spelling of a process type fits,
/// and the process type's own name given to another type does not.
#[test]
fn an_entry_is_judged_by_the_types_its_names_resolve_to() {
    // The package's own `pkg::process` declares both names.
    let own = b"public struct Inputs {\n  public drivers: u64;\n}\n\npublic struct ExitStatus {\n  public code: u8;\n}\n";
    let verdict = |header: &str, entry: &str, value: &str| {
        let interface = format!("{header}{}", published(entry));
        let body = format!("{header}fn {entry} pure {{\n  return {value};\n}}\n");
        rejection(
            "pkg::process: [];\npkg: [pkg::process, std::process, std::text];\n\nentry app = pkg::run;\n",
            &[
                ("process/module.wfm", own),
                ("module.wfm", interface.as_bytes()),
                ("body.wf", body.as_bytes()),
            ],
        )
        .map(|(rule, _, _)| rule)
    };
    let zero = "std::process::exit_status(code: 0_u8)";
    assert_eq!(
        verdict(
            "alias Done = std::process::ExitStatus;\n\n",
            "run() -> ending: Done",
            zero
        ),
        None
    );
    for (header, entry, value) in [
        (
            "",
            "run() -> status: pkg::process::ExitStatus",
            "pkg::process::ExitStatus(code: 0_u8)",
        ),
        (
            "",
            "run(inputs: pkg::process::Inputs) -> status: std::process::ExitStatus",
            zero,
        ),
        (
            "alias ExitStatus = pkg::process::ExitStatus;\n\n",
            "run() -> status: ExitStatus",
            "ExitStatus(code: 0_u8)",
        ),
        // A process type inside another type is another type.
        (
            "",
            "run() -> status: Option<std::process::ExitStatus>",
            "None<std::process::ExitStatus>()",
        ),
    ] {
        assert_eq!(
            verdict(header, entry, value),
            Some("PROG-3".to_owned()),
            "{entry}"
        );
    }
}

/// [MOD-9, BUILD-1] the unnamed selection is judged on the declaration it
/// names: a private one whose header reads through an alias fits, and a
/// generic one is no entry.
#[test]
fn an_unnamed_selection_is_judged_on_the_declaration_it_names() {
    let graph = graph();
    let body = [
        "alias Done = std::process::ExitStatus;\n".to_owned(),
        exits("run() -> status: std::process::ExitStatus"),
        exits("hidden() -> ending: Done"),
        exits("generic<T: drop>() -> status: std::process::ExitStatus"),
    ]
    .join("\n");
    let records = [("module.wfm", INTERFACE), ("body.wf", body.as_bytes())];
    let inputs = module_inputs(&graph, &records);
    let select = |function| {
        let module = "pkg";
        let entry = ModuleEntry::Function { module, function };
        crate::check_module_entry(&graph, &inputs, entry, CompilerLimits::default())
    };
    select("run").expect("a public function is selected");
    select("hidden").expect("a private function is selected");
    let failure = select("generic").expect_err("an entry is nongeneric");
    assert_eq!(failure.rule_id(), Some("PROG-3"));
    assert_eq!(failure.location().expect("it is written").path(), "body.wf");
}

/// [MOD-9] naming one more function of the same records as an entry makes it
/// answer for its signature, so a module emitted before that edit is not
/// returned for the program after it.
#[test]
fn a_kept_build_is_not_returned_once_a_wrong_entry_is_named() {
    let limits = CompilerLimits::default();
    let directory = CacheDirectory::new("entry-sibling-build");
    let cache = directory.open();
    let interface = [
        published("run() -> status: std::process::ExitStatus"),
        published("plain() -> result: unit"),
    ]
    .join("\n");
    let body = [
        exits("run() -> status: std::process::ExitStatus"),
        "fn plain() -> result: unit pure {\n  return unit;\n}\n".to_owned(),
    ]
    .join("\n");
    let records = [
        ("module.wfm", interface.as_bytes()),
        ("body.wf", body.as_bytes()),
    ];
    let build = |entries: &str| {
        let text = format!("pkg: [std::process];\n\n{entries}");
        let graph =
            crate::form_module_graph(SourceInput::new("modules.wfg", text.as_bytes()), limits)
                .expect("the graph forms");
        crate::driver::build_module_entry(
            &graph,
            &module_inputs(&graph, &records),
            ModuleEntry::Named("app"),
            limits,
            crate::OverlapLowering::Off,
            Some(&cache),
        )
        .map(|(_, reused)| reused)
        .map_err(|failure| failure.rule_id())
    };
    let one = "entry app = pkg::run;\n";
    let two = "entry app = pkg::run;\n\nentry other = pkg::plain;\n";
    assert_eq!(build(one), Ok(false));
    assert_eq!(build(one), Ok(true));
    assert_eq!(build(two), Err(Some("PROG-3")));
    assert_eq!(build(two), Err(Some("PROG-3")));
}

/// [MOD-9] every named entry names one public nongeneric function, whether or
/// not the invocation selects it. Each `spare` also has a wrong signature, and
/// the resolution stage comes before signature closure [DIAG-4]. The module's
/// own verdict, which reads no entry, stays accepted.
#[test]
fn a_named_entry_that_names_no_function_it_may_run_is_rejected_unselected() {
    let limits = CompilerLimits::default();
    let graph_of = |entries: &str| {
        let text = format!("pkg: [std::process];\n\n{entries}");
        crate::form_module_graph(SourceInput::new("modules.wfg", text.as_bytes()), limits)
            .expect("the graph forms")
    };
    let graph = graph_of("entry app = pkg::run;\n\nentry other = pkg::spare;\n");
    let run = "run() -> status: std::process::ExitStatus";
    for (kind, declared, defined) in [
        (
            "EntryFunctionGeneric",
            published("spare<T: drop>() -> result: unit"),
            "fn spare<T: drop>() -> result: unit pure {\n  return unit;\n}\n",
        ),
        (
            "EntryFunctionPrivate",
            String::new(),
            "fn spare() -> result: unit pure {\n  return unit;\n}\n",
        ),
        ("EntryFunctionMissing", String::new(), ""),
    ] {
        let join = |parts: [&str; 2]| {
            let written = parts.into_iter().filter(|part| !part.is_empty());
            written.collect::<Vec<_>>().join("\n")
        };
        let interface = join([&published(run), &declared]);
        let body = join([&exits(run), defined]);
        let records = [
            ("module.wfm", interface.as_bytes()),
            ("body.wf", body.as_bytes()),
        ];
        let inputs = module_inputs(&graph, &records);
        let directory = CacheDirectory::new(kind);
        let cache = directory.open();
        // The program without the entry fits, and its build leaves the
        // module's verdict in the cache.
        let fitting = graph_of("entry app = pkg::run;\n");
        let build = |graph: &crate::ModuleGraph, cache| {
            crate::driver::build_module_entry(
                graph,
                &module_inputs(graph, &records),
                ENTRIES[0],
                limits,
                crate::OverlapLowering::Off,
                cache,
            )
            .map(|_| ())
        };
        build(&fitting, Some(&cache)).expect("the program without the entry builds");
        let held = module_verdict(&graph, &inputs, "pkg", false, limits, Some(&cache))
            .expect("a module verdict");
        assert!(held.reused() && matches!(held.outcome(), CheckOutcome::Accepted { .. }));
        let other = ModuleEntry::Function {
            module: "pkg",
            function: "run",
        };
        for (path, result) in [
            (
                "check",
                crate::check_module_program(&graph, &inputs, limits),
            ),
            (
                "held check",
                crate::check_module_program_with_cache(&graph, &inputs, limits, &cache),
            ),
            (
                "named entry",
                crate::check_module_entry(&graph, &inputs, ENTRIES[0], limits),
            ),
            (
                "unnamed entry",
                crate::check_module_entry(&graph, &inputs, other, limits),
            ),
            ("build", build(&graph, None)),
            ("held build", build(&graph, Some(&cache))),
        ] {
            let failure = result.expect_err(path);
            assert_eq!(failure.rule_id(), Some("MOD-9"), "{path}: {failure}");
            assert_eq!(failure.kind_name(), Some(kind), "{path}");
            let place = failure.location().expect("the entry is written");
            assert_eq!((place.path(), place.line()), ("modules.wfg", 5), "{path}");
        }
        for known in [&[][..], std::slice::from_ref(&held)] {
            let verdict = entry_verdict(&graph, &inputs, ENTRIES[0], limits, None, known)
                .expect("a composition verdict");
            assert!(
                matches!(verdict.outcome(), CheckOutcome::Rejected { rule, .. } if rule.as_deref() == Some("MOD-9")),
                "{kind}"
            );
        }
        let after = module_verdict(&graph, &inputs, "pkg", false, limits, Some(&cache))
            .expect("a module verdict");
        assert!(matches!(after.outcome(), CheckOutcome::Accepted { .. }));
    }
}

/// [DIAG-4] the resolution stage judges what every entry names before
/// signature closure judges any signature, so an entry that names no function
/// comes before another entry's wrong signature, in either graph order. Of two
/// such entries the first written is reported.
#[test]
fn an_entry_that_names_nothing_precedes_another_entrys_wrong_signature() {
    let interface = [
        published("run() -> status: std::process::ExitStatus"),
        published("plain() -> result: unit"),
    ]
    .join("\n");
    let body = [
        exits("run() -> status: std::process::ExitStatus"),
        "fn plain() -> result: unit pure {\n  return unit;\n}\n".to_owned(),
    ]
    .join("\n");
    let records = [
        ("module.wfm", interface.as_bytes()),
        ("body.wf", body.as_bytes()),
    ];
    for (entries, line) in [
        ("entry a = pkg::plain;\n\nentry b = pkg::absent;\n", 5),
        ("entry b = pkg::absent;\n\nentry a = pkg::plain;\n", 3),
        ("entry b = pkg::absent;\n\nentry a = pkg::gone;\n", 3),
    ] {
        assert_eq!(
            rejection(&format!("pkg: [std::process];\n\n{entries}"), &records),
            at("MOD-9", "modules.wfg", line),
            "{entries}"
        );
    }
}

/// [MOD-9, DIAG-1] a rejection of an entry the invocation does not select is
/// located where the graph writes that entry. A recorded rejection is not
/// returned for a graph that gives the entry another name or another line.
#[test]
fn a_recorded_rejection_of_an_unselected_entry_follows_the_graph() {
    let limits = CompilerLimits::default();
    let directory = CacheDirectory::new("entry-sibling-place");
    let cache = directory.open();
    let run = "run() -> status: std::process::ExitStatus";
    let (interface, body) = (published(run), exits(run));
    let records = [
        ("side/module.wfm", interface.as_bytes()),
        ("side/body.wf", body.as_bytes()),
        ("module.wfm", interface.as_bytes()),
        ("body.wf", body.as_bytes()),
    ];
    for (entries, written) in [
        (
            "entry app = pkg::run;\n\nentry other = pkg::absent;\n",
            "modules.wfg:6:1: error[MOD-9]: EntryFunctionMissing\n  source: entry other = pkg::absent;\n",
        ),
        (
            "entry app = pkg::run;\n\nentry renamed = pkg::absent;\n",
            "modules.wfg:6:1: error[MOD-9]: EntryFunctionMissing\n  source: entry renamed = pkg::absent;\n",
        ),
        // `pkg` does not depend on `pkg::side`.
        (
            "entry aside = pkg::side::run;\n\nentry app = pkg::run;\n\nentry renamed = pkg::absent;\n",
            "modules.wfg:8:1: error[MOD-9]: EntryFunctionMissing\n  source: entry renamed = pkg::absent;\n",
        ),
    ] {
        let text = format!("pkg::side: [std::process];\npkg: [std::process];\n\n{entries}");
        let graph =
            crate::form_module_graph(SourceInput::new("modules.wfg", text.as_bytes()), limits)
                .expect("the graph forms");
        let inputs = module_inputs(&graph, &records);
        for round in ["computed", "recorded"] {
            let verdict = entry_verdict(
                &graph,
                &inputs,
                ModuleEntry::Named("app"),
                limits,
                Some(&cache),
                &[],
            )
            .expect("a composition verdict");
            let CheckOutcome::Rejected { failure, .. } = verdict.outcome() else {
                panic!("{entries}: an entry that names nothing was accepted");
            };
            assert!(failure.starts_with(written), "{round}: {failure}");
        }
    }
}

/// [DIAG-3] the request that deletes redundant source writes nothing when
/// judging its input gives a rejection that no deletion repairs. An entry
/// that does not fit is one, in another module than the redundant row entry.
#[test]
fn deleting_redundant_source_stops_at_a_wrong_entry() {
    let limits = CompilerLimits::default();
    let run = "run() -> status: std::process::ExitStatus";
    let interface = [published(run), published("plain() -> result: unit")].join("\n");
    let body = [
        exits(run),
        "fn plain() -> result: unit pure {\n  return unit;\n}\n".to_owned(),
    ]
    .join("\n");
    // `reads(p)` covers `reads(p.first)` [EFF-1].
    let pair = b"public struct Pair {\n  public readonly first: u64;\n  public readonly second: u64;\n}\n\npublic fn total(p: &Pair) -> result: u64 reads(p), reads(p.first) doc \"The sum.\";\n".as_slice();
    let total = b"fn total(p: &Pair) -> result: u64 reads(p), reads(p.first) {\n  let a = p^.first;\n  let b = p^.second;\n  let d = b +wrap a;\n  return d;\n}\n".as_slice();
    let records = [
        ("pairs/module.wfm", pair),
        ("pairs/pairs.wf", total),
        ("module.wfm", interface.as_bytes()),
        ("body.wf", body.as_bytes()),
    ];
    for (sibling, expected) in [
        ("run", None),
        ("plain", Some("PROG-3")),
        ("absent", Some("MOD-9")),
    ] {
        let text = format!(
            "pkg::pairs: [];\npkg: [pkg::pairs, std::process];\n\nentry app = pkg::run;\n\nentry other = pkg::{sibling};\n"
        );
        let graph =
            crate::form_module_graph(SourceInput::new("modules.wfg", text.as_bytes()), limits)
                .expect("the graph forms");
        let inputs = module_inputs(&graph, &records);
        let outcome = crate::driver::delete_redundant_in_program(&graph, &inputs, limits)
            .expect("the request runs");
        let found = outcome
            .rejection
            .as_ref()
            .and_then(|failure| failure.rule_id());
        assert_eq!(found, expected, "{sibling}");
        let kept = outcome
            .sources
            .iter()
            .zip(&inputs)
            .all(|(source, input)| source.as_slice() == input.bytes());
        assert_eq!(kept, expected.is_some(), "{sibling}");
        assert_eq!(outcome.rounds == 0, expected.is_some(), "{sibling}");
    }
}
