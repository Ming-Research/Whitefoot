//! Differential tests of the reuse of an emitted module after an edit of `doc`
//! strings: whatever the edits, a build with a cache that holds an earlier
//! module gives what a build with no cache gives, a rebuild after an edit that
//! changes only `doc` strings reuses the module [FORM-1, FORM-2, FORM-4], and a
//! `doc` string that is not well formed is rejected [FORM-5, FORM-7].
//!
//! The reference of every case is the same build with no cache, which reads
//! every record and runs every module verdict, and, for the text of a `doc`
//! string, the text-item rules of [FORM-5] and [FORM-7].

use super::{CacheDirectory, module_inputs, verdicts};
use crate::driver::{self, BuildCache, CheckOutcome, CompilationFailure};
use crate::{CompilerLimits, OverlapLowering, SourceInput};

/// A program of four modules: `pkg::base` halves a value, `pkg::lib` waits on
/// a shared cell and then calls `pkg::base`, the entry's module calls
/// `pkg::lib`, and `pkg::peer` is read by no composition.
const GRAPH: &[u8] =
    b"pkg::base: [];\npkg::lib: [pkg::base];\npkg::peer: [];\npkg: [pkg::lib, std::process];\n\nentry app = pkg::main;\n";

/// The places of a program that hold a `doc` string, in the order of
/// `Program::docs`.
const PLACES: [&str; 7] = [
    "the interface of base",
    "the body of base",
    "the interface of lib",
    "the body of lib",
    "the interface of the entry's module",
    "the body of the entry's function",
    "the interface of peer",
];

/// A `doc` string that uses each kind of text item a string may hold.
const REWORDED: &str =
    "A longer note, with a \\\"quoted\\\" word, a \\\\ backslash and \\u{e9}.\\nSecond line.";

#[derive(Clone)]
struct Program {
    docs: [String; 7],
    /// The divisor `pkg::base` halves by.
    div: u8,
    /// The value `pkg::lib` hands to `pkg::base`.
    arg: u8,
}

impl Program {
    fn plain() -> Self {
        Self {
            docs: [
                "Halves a value above one.",
                "Halves by two.",
                "Waits, then halves.",
                "Waits on the cell.",
                "Runs the program.",
                "Runs the entry.",
                "Returns a spare value.",
            ]
            .map(str::to_owned),
            div: 2,
            arg: 8,
        }
    }

    fn with_doc(&self, place: usize, text: &str) -> Self {
        let mut program = self.clone();
        program.docs[place] = text.to_owned();
        program
    }

    fn records(&self) -> Vec<(&'static str, String)> {
        let d = &self.docs;
        vec![
            (
                "base/module.wfm",
                format!(
                    "public fn half(value: u8) -> result: u8 pure contract {{\n  requires value > 1_u8;\n}} doc \"{}\";\n",
                    d[0]
                ),
            ),
            (
                "base/half.wf",
                format!(
                    "fn half(value: u8) -> result: u8 pure contract {{\n  requires value > 1_u8;\n}} {{\n  doc \"{}\";\n  let result = value / {}_u8;\n  return result;\n}}\n",
                    d[1], self.div
                ),
            ),
            (
                "lib/module.wfm",
                format!(
                    "public fn wait_value(cell: Shared<u64>) -> result: u8 pure waits doc \"{}\";\n",
                    d[2]
                ),
            ),
            (
                "lib/wait.wf",
                format!(
                    "fn wait_value(cell: Shared<u64>) -> result: u8 pure waits {{\n  doc \"{}\";\n  atomic value = &cell when value^ != 0_u64 {{\n    set value^ = 2_u64;\n  }}\n  let result = pkg::base::half(value: {}_u8);\n  return result;\n}}\n",
                    d[3], self.arg
                ),
            ),
            (
                "module.wfm",
                format!(
                    "public fn main() -> status: std::process::ExitStatus pure waits doc \"{}\";\n",
                    d[4]
                ),
            ),
            (
                "main.wf",
                format!(
                    "fn main() -> status: std::process::ExitStatus pure waits {{\n  doc \"{}\";\n  let cell = shared_new::<u64>(value: 0_u64);\n  let code = pkg::lib::wait_value(cell: move cell);\n  return std::process::exit_status(code: code);\n}}\n",
                    d[5]
                ),
            ),
            (
                "peer/module.wfm",
                format!("public fn spare() -> result: u8 pure doc \"{}\";\n", d[6]),
            ),
            (
                "peer/spare.wf",
                "fn spare() -> result: u8 pure {\n  return 0_u8;\n}\n".to_owned(),
            ),
        ]
    }
}

fn graph() -> crate::ModuleGraph {
    crate::form_module_graph(
        SourceInput::new("modules.wfg", GRAPH),
        CompilerLimits::default(),
    )
    .expect("the graph forms")
}

/// The module of `program`, as text, and whether a recorded module stood in.
fn build(
    graph: &crate::ModuleGraph,
    program: &Program,
    cache: Option<&BuildCache>,
) -> Result<(String, bool), CompilationFailure> {
    let records = program.records();
    let slices: Vec<(&str, &[u8])> = records
        .iter()
        .map(|(path, text)| (*path, text.as_bytes()))
        .collect();
    let inputs = module_inputs(graph, &slices);
    driver::build_module_entry(
        graph,
        &inputs,
        driver::ModuleEntry::Named("app"),
        CompilerLimits::default(),
        OverlapLowering::Off,
        cache,
    )
    .map(|(module, reused)| (module.into_string(), reused))
}

fn rule(result: &Result<(String, bool), CompilationFailure>) -> Option<&'static str> {
    result.as_ref().err().and_then(CompilationFailure::rule_id)
}

/// `--check` of the entry.
fn check(graph: &crate::ModuleGraph, program: &Program, cache: &BuildCache) {
    let records = program.records();
    let slices: Vec<(&str, &[u8])> = records
        .iter()
        .map(|(path, text)| (*path, text.as_bytes()))
        .collect();
    let inputs = module_inputs(graph, &slices);
    let verdict = driver::entry_verdict(
        graph,
        &inputs,
        driver::ModuleEntry::Named("app"),
        CompilerLimits::default(),
        Some(cache),
        &[],
    )
    .expect("the entry is checked");
    assert!(
        matches!(verdict.outcome, CheckOutcome::Accepted { .. }),
        "{:?}",
        verdict.outcome
    );
}

/// Every module's verdict and the entry's, as `--check` reports them, with
/// the cache or without it.
fn outcomes(program: &Program, cache: Option<&BuildCache>) -> Vec<(String, CheckOutcome)> {
    reported_verdicts(program, cache)
        .into_iter()
        .map(|(subject, outcome, _)| (subject, outcome))
        .collect()
}

fn reported_verdicts(
    program: &Program,
    cache: Option<&BuildCache>,
) -> Vec<(String, CheckOutcome, bool)> {
    let records = program.records();
    let slices: Vec<(&str, &[u8])> = records
        .iter()
        .map(|(path, text)| (*path, text.as_bytes()))
        .collect();
    verdicts(GRAPH, &slices, cache)
}

#[test]
fn entry_check_reuses_composition_after_admitting_an_implementation_doc_edit() {
    let directory = CacheDirectory::new("entry-composition-doc-edit");
    let cache = directory.open();
    let plain = Program::plain();
    let cold = reported_verdicts(&plain, Some(&cache));
    let entry = |result: &[(String, CheckOutcome, bool)]| {
        let (_, outcome, reused) = &result[result.len() - 1];
        assert!(matches!(outcome, CheckOutcome::Accepted { .. }));
        *reused
    };
    assert!(!entry(&cold));
    assert!(entry(&reported_verdicts(&plain, Some(&cache))));

    for (place, module) in [(3, "pkg::lib"), (0, "pkg::base")] {
        let edited = plain.with_doc(place, REWORDED);
        let before = cache.receipt_counts();
        let checked = reported_verdicts(&edited, Some(&cache));
        let (_, verdict, reused) = checked.iter().find(|(name, _, _)| name == module).unwrap();
        assert!(matches!(verdict, CheckOutcome::Accepted { .. }));
        assert!(!reused, "the edited module still needs its own verdict");
        assert!(entry(&checked), "the doc edit changed no composition claim");
        assert_eq!(
            cache.receipt_counts().1,
            before.1,
            "the edit records no new proof"
        );
        assert_eq!(outcomes(&edited, Some(&cache)), outcomes(&edited, None));
    }

    let mut code = plain.with_doc(3, REWORDED);
    code.arg = 6;
    assert!(!entry(&reported_verdicts(&code, Some(&cache))));
    assert_eq!(outcomes(&code, Some(&cache)), outcomes(&code, None));

    let malformed = plain.with_doc(3, "bad \\q escape");
    let result = reported_verdicts(&malformed, Some(&cache));
    assert!(matches!(
        result.last().unwrap().1,
        CheckOutcome::Rejected { .. }
    ));
    assert_eq!(
        outcomes(&malformed, Some(&cache)),
        outcomes(&malformed, None)
    );
}

/// A `doc` string of each of the places is reworded, one place at a time and
/// then all together, after a build of the program: the recorded module
/// stands in, and it is the module a build with no cache gives.
#[test]
fn a_doc_edit_in_each_record_of_a_multi_module_program_reuses_the_module() {
    let graph = graph();
    let plain = Program::plain();
    let fresh = build(&graph, &plain, None).expect("the program builds").0;
    assert!(
        fresh.contains("wait.wf:"),
        "the module quotes the wait site of the dependency: {fresh}"
    );
    for (place, name) in PLACES.iter().enumerate() {
        let directory = CacheDirectory::new(&format!("doc-differential-place-{place}"));
        let cache = directory.open();
        let (first, reused) = build(&graph, &plain, Some(&cache)).expect("the program builds");
        assert!(!reused && first == fresh);
        let edited = plain.with_doc(place, REWORDED);
        let (text, reused) = build(&graph, &edited, Some(&cache))
            .unwrap_or_else(|failure| panic!("{name}: {failure:?}"));
        assert!(reused, "{name}: a reworded `doc` string reuses the module");
        assert!(text == fresh, "{name}");
        assert!(
            text == build(&graph, &edited, None).expect("the edit builds").0,
            "{name}"
        );
    }
    // Every place reworded at once, and then reworded again, and then back.
    let directory = CacheDirectory::new("doc-differential-all");
    let cache = directory.open();
    assert!(!build(&graph, &plain, Some(&cache)).expect("builds").1);
    let mut all = plain.clone();
    for step in 0..3 {
        for place in 0..PLACES.len() {
            all.docs[place] = match step {
                0 => REWORDED.to_owned(),
                1 => String::new(),
                _ => plain.docs[place].clone(),
            };
        }
        let (text, reused) = build(&graph, &all, Some(&cache)).expect("the edit builds");
        assert!(reused, "step {step}");
        assert!(text == fresh, "step {step}");
    }
}

/// An edit of code is never taken for an edit of `doc` strings, beside one or
/// in the same record, and an edit of `doc` strings that follows it is reused
/// from the module of the edited code.
#[test]
fn an_edit_of_code_is_never_taken_for_a_doc_edit() {
    let graph = graph();
    let plain = Program::plain();
    let fresh = build(&graph, &plain, None).expect("the program builds").0;
    // The label of each edit, and whether the edit changes the module's text.
    let cases = [
        ("code in base, `doc` in the entry's body", true),
        ("code and `doc` in one record", true),
        ("code in lib, `doc` in the interface of base", false),
        ("code in lib only", false),
        ("code in base only", true),
    ];
    let edit = |index: usize, program: &mut Program| match index {
        0 => {
            program.div = 4;
            program.docs[5] = REWORDED.to_owned();
        }
        1 => {
            program.div = 4;
            program.docs[1] = REWORDED.to_owned();
        }
        2 => {
            program.arg = 9;
            program.docs[0] = REWORDED.to_owned();
        }
        3 => program.arg = 9,
        _ => program.div = 4,
    };
    for (index, (label, text_changes)) in cases.into_iter().enumerate() {
        let directory = CacheDirectory::new(&format!("doc-differential-code-{index}"));
        let cache = directory.open();
        assert!(!build(&graph, &plain, Some(&cache)).expect("builds").1);
        let mut edited = plain.clone();
        edit(index, &mut edited);
        let (text, reused) = build(&graph, &edited, Some(&cache))
            .unwrap_or_else(|failure| panic!("{label}: {failure:?}"));
        assert!(!reused, "{label}: an edit of code is not reused");
        assert!(
            text == build(&graph, &edited, None).expect("the edit builds").0,
            "{label}"
        );
        if text_changes {
            assert!(
                text != fresh,
                "{label}: the code changed what the module holds"
            );
        }
        // Only `doc` strings change from here: the module of the edited code
        // stands in.
        let reworded = edited.with_doc(3, "Waits on the cell, once.");
        let (again, reused) = build(&graph, &reworded, Some(&cache)).expect("builds");
        assert!(reused, "{label}: a `doc` edit after an edit of code");
        assert!(again == text, "{label}");
        // And the code goes back to what it was: the module is built again.
        let (back, reused) = build(&graph, &plain, Some(&cache)).expect("builds");
        assert!(
            !reused,
            "{label}: the code is the recorded module's no longer"
        );
        assert!(back == fresh, "{label}");
    }
}

/// Edits of `doc` strings and of code, in any order, with `--check` between
/// some of them: every build gives the module a build with no cache gives, and
/// is reused exactly when its code is that of the recorded module.
#[test]
fn a_walk_of_doc_and_code_edits_agrees_with_fresh_builds_and_reuses_over_docs_alone() {
    let graph = graph();
    let directory = CacheDirectory::new("doc-differential-walk");
    let cache = directory.open();
    let texts = [
        "Halves a value above one.".to_owned(),
        String::new(),
        REWORDED.to_owned(),
        "a".repeat(500),
    ];
    let mut seed = 0x5eed_u64;
    let mut next = move |bound: u64| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % bound
    };
    let mut program = Program::plain();
    let mut recorded: Option<(u8, u8)> = None;
    let (mut composed, mut reused_count) = (0, 0);
    for step in 0..48 {
        for _ in 0..=next(3) {
            match next(9) {
                place @ 0..=6 => {
                    program.docs[place as usize] = texts[next(4) as usize].clone();
                }
                7 => program.div = [2, 4][next(2) as usize],
                _ => program.arg = [8, 9][next(2) as usize],
            }
        }
        if next(3) == 0 {
            check(&graph, &program, &cache);
        }
        let (text, reused) = build(&graph, &program, Some(&cache))
            .unwrap_or_else(|failure| panic!("step {step}: {failure:?}"));
        let fresh = build(&graph, &program, None).expect("the program builds").0;
        assert!(
            text == fresh,
            "step {step}: the cached build differs from a fresh one"
        );
        let code = (program.div, program.arg);
        assert_eq!(
            reused,
            recorded == Some(code),
            "step {step}: code {code:?}, recorded {recorded:?}"
        );
        if reused {
            reused_count += 1;
        } else {
            composed += 1;
            recorded = Some(code);
        }
    }
    assert!(
        composed >= 2 && reused_count >= 5,
        "{composed} composed, {reused_count} reused"
    );
}

/// `doc` texts, each with whether [FORM-5] and [FORM-7] make it a legal text
/// of a string, and whether every place is tried with it.
const TEXTS: &[(&str, bool, bool)] = &[
    ("", true, true),
    ("x", true, false),
    (
        "raw ASCII: it's (a) {b} [c] <d> & e / f ~ ! # $ % ^ * + = | : , . ? @ - _ `",
        true,
        false,
    ),
    ("escapes \\\" \\\\ \\n \\t \\r", true, true),
    ("\\u{e9}", true, false),
    ("\\u{10ffff}", true, false),
    ("\\u{0}", true, false),
    ("\\u{1f}", true, false),
    ("\\u{7f}", true, false),
    (" padded ", true, false),
    ("\\u{41}", false, true),
    ("\\u{0041}", false, false),
    ("\\u{E9}", false, false),
    ("\\u{e9", false, false),
    ("\\q", false, true),
    ("\\'", false, false),
    ("\\u{}", false, false),
    ("\\u{d800}", false, false),
    ("\\u{dfff}", false, false),
    ("\\u{110000}", false, false),
    ("\\u{a}", false, false),
    ("\\u{22}", false, false),
    ("\\u{5c}", false, false),
    ("\\u{9}", false, false),
    ("tab\there", false, true),
    ("caf\u{e9}", false, false),
    ("del\u{7f}", false, false),
    ("bell\u{1}", false, false),
    ("line\nbreak", false, false),
    ("x\\", false, false),
    ("a\"b", false, false),
];

/// Compare a set of documentation edits against a cold build and retain the
/// previous module across every rejected spelling.
fn check_doc_texts(place: usize, variant: &str, texts: &[(&str, bool, bool)]) {
    let name = PLACES[place];
    let graph = graph();
    let plain = Program::plain();
    let fresh = build(&graph, &plain, None).expect("the program builds").0;
    let directory = CacheDirectory::new(&format!("doc-differential-text-{place}-{variant}"));
    let cache = directory.open();
    assert!(!build(&graph, &plain, Some(&cache)).expect("builds").1);
    for &(text, legal, everywhere) in texts {
        if place != 3 && !everywhere {
            continue;
        }
        let label = format!("{name} holds {text:?}");
        let edited = plain.with_doc(place, text);
        let cached = build(&graph, &edited, Some(&cache));
        let uncached = build(&graph, &edited, None);
        assert_eq!(uncached.is_ok(), legal, "{label}: [FORM-5] [FORM-7]");
        assert_eq!(cached.is_ok(), legal, "{label}: the cached build");
        assert_eq!(rule(&cached), rule(&uncached), "{label}");
        if let Ok((module, reused)) = &cached {
            assert!(*reused, "{label}: a legal `doc` text is reused");
            assert!(*module == fresh, "{label}");
        } else {
            assert!(rule(&cached).is_some(), "{label}: a rejection names a rule");
        }
        if place == 3 {
            let cached = outcomes(&edited, Some(&cache));
            assert_eq!(cached, outcomes(&edited, None), "{label}: --check");
            let rejected = cached
                .iter()
                .any(|(_, outcome)| matches!(outcome, CheckOutcome::Rejected { .. }));
            assert_eq!(rejected, !legal, "{label}: the verdicts of --check");
        }
        let (module, reused) = build(&graph, &plain, Some(&cache)).expect("builds");
        assert!(reused && module == fresh, "{label}: the recorded module");
    }
}

#[test]
fn dependency_interface_docs_agree_with_fresh_builds() {
    check_doc_texts(0, "dependency-interface", TEXTS);
}

#[test]
fn dependency_body_docs_agree_with_fresh_builds() {
    check_doc_texts(1, "dependency-body", TEXTS);
}

#[test]
fn waiting_interface_docs_agree_with_fresh_builds() {
    check_doc_texts(2, "waiting-interface", TEXTS);
}

#[test]
fn waiting_body_ascii_docs_agree_with_fresh_builds() {
    check_doc_texts(3, "ascii", &TEXTS[..4]);
}

#[test]
fn waiting_body_unicode_and_spacing_docs_agree_with_fresh_builds() {
    check_doc_texts(3, "unicode-and-spacing", &TEXTS[4..10]);
}

#[test]
fn waiting_body_invalid_unicode_docs_agree_with_fresh_builds() {
    check_doc_texts(3, "invalid-unicode", &TEXTS[10..17]);
}

#[test]
fn waiting_body_invalid_scalar_docs_agree_with_fresh_builds() {
    check_doc_texts(3, "invalid-scalar", &TEXTS[17..24]);
}

#[test]
fn waiting_body_invalid_raw_docs_agree_with_fresh_builds() {
    check_doc_texts(3, "invalid-raw", &TEXTS[24..]);
}

#[test]
fn entry_interface_docs_agree_with_fresh_builds() {
    check_doc_texts(4, "entry-interface", TEXTS);
}

#[test]
fn entry_body_docs_agree_with_fresh_builds() {
    check_doc_texts(5, "entry-body", TEXTS);
}
