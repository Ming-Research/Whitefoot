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
