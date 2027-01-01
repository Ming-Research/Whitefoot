//! A `doc` string is the one part of a record that no judgment of the
//! compiler reads for what it emits [FORM-1, FORM-4]: lowering and the
//! emitted module ignore its text, and an edit of it moves no line or column
//! that the module quotes [FORM-2]. A rebuild after such an edit reuses the
//! emitted module of the build before it, and a documentation string that is
//! not well formed [FORM-7] is rejected whatever a recorded module says.

use super::{BASE_BODY, BASE_INTERFACE, CacheDirectory, PROGRAM_GRAPH, ROOT_INTERFACE};
use super::{TOOL_BODY, TOOL_INTERFACE, USER_BODY, USER_INTERFACE, module_inputs};
use crate::driver::{self, entry_records};
use crate::{CompilerLimits, OverlapLowering, SourceInput};

/// A program with a wait site that its module quotes by line and column, and
/// a `doc` entry in each place a record may hold one: the interface function,
/// a struct, an enum and the body of the function.
struct Program<'a> {
    interface: &'a str,
    record: &'a str,
    kind: &'a str,
    body: &'a str,
    code: u8,
}

const PLAIN: Program<'static> = Program {
    interface: "Waits on its guard.",
    record: "A pair of counts.",
    kind: "How the pair is read.",
    body: "Runs the waiting program.",
    code: 0,
};

/// The same program with every `doc` string longer, and with each kind of
/// text item a `doc` string may hold: an escaped quote, a line feed, a
/// backslash and a scalar value that has no raw spelling.
const REWORDED: Program<'static> = Program {
    interface: "Waits on the guard of its atomic statement, as the module quotes it: \\\"guard\\\".",
    record: "A pair of counts, low first.\\nThen high \\u{e9} \\\\ done.",
    kind: "How a pair is read, low first, then high, in the order its fields are written.",
    body: "Runs the waiting program and exits with the code the program was given.",
    code: 0,
};

impl Program<'_> {
    fn records(&self) -> (String, String) {
        let interface = format!(
            "public fn main() -> status: std::process::ExitStatus pure waits doc \"{}\";\n",
            self.interface
        );
        let body = format!(
            "struct Pair {{\n  doc \"{}\";\n  low: u64;\n  high: u64;\n}}\n\nenum Mode {{\n  doc \"{}\";\n  Low();\n  High();\n}}\n\nfn main() -> status: std::process::ExitStatus pure waits {{\n  doc \"{}\";\n  let cell = shared_new::<u64>(value: 0_u64);\n  atomic value = &cell when value^ != 0_u64 {{\n    set value^ = 2_u64;\n  }}\n  return std::process::exit_status(code: {}_u8);\n}}\n",
            self.record, self.kind, self.body, self.code
        );
        (interface, body)
    }
}

/// Where the body of [`Program`] writes its wait site.
const WAIT_SITE: &str = "main.wf:16:3";

fn graph() -> crate::ModuleGraph {
    crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg: [std::process];\n\nentry app = pkg::main;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms")
}

/// The module of `program`, as text, and whether a recorded module stood in.
fn build(
    graph: &crate::ModuleGraph,
    program: &Program<'_>,
    cache: Option<&driver::BuildCache>,
) -> (String, bool) {
    let (interface, body) = program.records();
    let records: [(&str, &[u8]); 2] = [
        ("module.wfm", interface.as_bytes()),
        ("main.wf", body.as_bytes()),
    ];
    let inputs = module_inputs(graph, &records);
    let (module, reused) = driver::build_module_entry(
        graph,
        &inputs,
        driver::ModuleEntry::Named("app"),
        CompilerLimits::default(),
        OverlapLowering::Off,
        cache,
    )
    .expect("the program builds");
    (module.into_string(), reused)
}

/// `--check` of the entry, which admits the syntax of every record and
/// checks every module that no recorded verdict covers.
fn check(graph: &crate::ModuleGraph, program: &Program<'_>, cache: &driver::BuildCache) {
    let (interface, body) = program.records();
    let records: [(&str, &[u8]); 2] = [
        ("module.wfm", interface.as_bytes()),
        ("main.wf", body.as_bytes()),
    ];
    let inputs = module_inputs(graph, &records);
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
        matches!(verdict.outcome, driver::CheckOutcome::Accepted { .. }),
        "{:?}",
        verdict.outcome
    );
}

/// How the records of `program` stand to the table of the module the cache
/// holds for its entry.
fn comparison(
    graph: &crate::ModuleGraph,
    program: &Program<'_>,
    cache: &driver::BuildCache,
) -> entry_records::Comparison {
    let (interface, body) = program.records();
    let records: [(&str, &[u8]); 2] = [
        ("module.wfm", interface.as_bytes()),
        ("main.wf", body.as_bytes()),
    ];
    let inputs = module_inputs(graph, &records);
    let all = driver::with_library_records(graph, &inputs);
    let selection = driver::entry_selection(graph, driver::ModuleEntry::Named("app"))
        .expect("the entry is selected");
    let (modules, selected) = driver::composition_inputs(graph, &all, selection.module);
    let facts = crate::toolchain::facts();
    let material =
        driver::entry_module_material(graph, &selection, &modules, OverlapLowering::Off, facts);
    let slot = driver::entry_module_slot(graph, &selection, OverlapLowering::Off, facts);
    cache
        .load_slot(driver::ENTRY_MODULES, &slot, &material)
        .and_then(entry_records::Recorded::decode)
        .expect("the slot holds a module record")
        .table()
        .compare(&entry_records::read(graph, &selected))
}

/// The `file:line:column` places a module's text quotes.
fn places(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    for file in ["main.wf:", "module.wfm:"] {
        for (at, _) in text.match_indices(file) {
            let rest = &text[at + file.len()..];
            let line = rest.chars().take_while(char::is_ascii_digit).count();
            let after = &rest[line..];
            if line > 0 && after.starts_with(':') {
                let column = after[1..].chars().take_while(char::is_ascii_digit).count();
                if column > 0 {
                    found.push(format!("{file}{}", &rest[..line + 1 + column]));
                }
            }
        }
    }
    found.sort();
    found
}

/// Lowering and the emitted module read no `doc` text: two programs that
/// differ only in their `doc` strings, whatever the strings hold, emit the
/// same module byte for byte.
#[test]
fn lowering_and_output_do_not_read_doc_text() {
    let graph = graph();
    let emit = |program: &Program<'_>| build(&graph, program, None).0;
    let plain = emit(&PLAIN);
    let reworded = emit(&REWORDED);
    assert!(
        plain == reworded,
        "a reworded `doc` string changed the module"
    );
    let other = emit(&Program {
        interface: "",
        record: "",
        kind: "",
        body: "",
        code: 0,
    });
    assert!(plain == other, "an emptied `doc` string changed the module");
}

/// A `doc` entry ends its line, so a longer or shorter string moves no
/// position the module quotes: every `file:line:column` it holds is the same.
#[test]
fn a_doc_edit_moves_no_line_or_column_in_the_output() {
    let graph = graph();
    let plain = build(&graph, &PLAIN, None).0;
    let reworded = build(&graph, &REWORDED, None).0;
    assert!(
        plain.contains(WAIT_SITE),
        "the fixture quotes its wait site: {plain}"
    );
    let before = places(&plain);
    assert!(!before.is_empty());
    assert_eq!(before, places(&reworded));
    assert!(reworded.contains(WAIT_SITE));
}

/// A rebuild after a reworded `doc` string reuses the emitted module and gives
/// the text a build without a cache gives, whether the edit is built at once,
/// checked first, or checked before the program was ever built; an edit of
/// code is not reused.
#[test]
fn a_reworded_doc_reuses_the_emitted_module() {
    let graph = graph();
    // Built, reworded, built.
    let directory = CacheDirectory::new("doc-edit-build");
    let cache = directory.open();
    let (plain, reused) = build(&graph, &PLAIN, Some(&cache));
    assert!(!reused, "the first build is cold");
    assert_eq!(
        comparison(&graph, &PLAIN, &cache),
        entry_records::Comparison::Same
    );
    let (reworded, reused) = build(&graph, &REWORDED, Some(&cache));
    assert!(reused, "a reworded `doc` string reuses the module");
    assert!(reworded == build(&graph, &REWORDED, None).0);
    assert!(reworded == plain);
    // The reused module's table holds the new bytes, so the next build of
    // them needs no module verdict.
    assert_eq!(
        comparison(&graph, &REWORDED, &cache),
        entry_records::Comparison::Same
    );
    assert!(build(&graph, &REWORDED, Some(&cache)).1);
    assert!(build(&graph, &PLAIN, Some(&cache)).1, "and back again");
    // An edit of code is a different program.
    let edited = Program { code: 3, ..PLAIN };
    let (rebuilt, reused) = build(&graph, &edited, Some(&cache));
    assert!(!reused, "a changed exit code rebuilds");
    assert!(rebuilt != plain);
    assert!(rebuilt == build(&graph, &edited, None).0);

    // Built, reworded, checked, built; twice.
    let directory = CacheDirectory::new("doc-edit-check");
    let cache = directory.open();
    assert!(!build(&graph, &PLAIN, Some(&cache)).1);
    for program in [&REWORDED, &PLAIN, &REWORDED] {
        check(&graph, program, &cache);
        let (module, reused) = build(&graph, program, Some(&cache));
        assert!(
            reused,
            "a check between the edit and the build keeps the reuse"
        );
        assert!(module == plain);
    }

    // Checked, built, reworded, built.
    let directory = CacheDirectory::new("doc-edit-check-first");
    let cache = directory.open();
    check(&graph, &PLAIN, &cache);
    assert!(!build(&graph, &PLAIN, Some(&cache)).1);
    let (module, reused) = build(&graph, &REWORDED, Some(&cache));
    assert!(
        reused,
        "a program checked before its first build is reused too"
    );
    assert!(module == plain);
}

/// A rebuild after a reworded `doc` string records no function analysis
/// anew, where an edit of code records the analysis of the function it
/// changes [MOD-8].
#[test]
fn a_reworded_doc_records_no_function_analysis() {
    let graph = graph();
    let directory = CacheDirectory::new("doc-edit-analyses");
    let cache = directory.open();
    let recorded = || cache.receipt_counts().1;
    build(&graph, &PLAIN, Some(&cache));
    let cold = recorded();
    assert!(
        cold > 0,
        "a cold build records the analyses of its functions"
    );
    let (_, reused) = build(&graph, &REWORDED, Some(&cache));
    assert!(reused);
    assert_eq!(
        recorded(),
        cold,
        "a reworded `doc` string records no analysis"
    );
    let edited = Program { code: 3, ..PLAIN };
    let (_, reused) = build(&graph, &edited, Some(&cache));
    assert!(!reused);
    assert!(
        recorded() > cold,
        "an edit of code records the analysis it changes"
    );
}

/// What a build of the records rejects, with the cache holding the module the
/// good records were built to.
fn rejection(
    graph: &crate::ModuleGraph,
    records: &[(&str, &[u8])],
    cache: &driver::BuildCache,
) -> Option<&'static str> {
    let inputs = module_inputs(graph, records);
    driver::build_module_entry(
        graph,
        &inputs,
        driver::ModuleEntry::Named("app"),
        CompilerLimits::default(),
        OverlapLowering::Off,
        Some(cache),
    )
    .err()
    .and_then(|failure| failure.rule_id())
}

/// A `doc` string whose text is not in its one spelling [FORM-7] is rejected
/// by a build whose records otherwise mean what a recorded module's did, in
/// the interface or the body of the entry's module and in the interface of a
/// module it uses, and nothing is recorded for it.
#[test]
fn a_broken_doc_is_rejected_even_when_a_record_exists() {
    let graph = crate::form_module_graph(
        SourceInput::new("modules.wfg", PROGRAM_GRAPH),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let broken_root_interface: &[u8] =
        b"public fn main() -> status: std::process::ExitStatus pure doc \"Runs the program, \\u{41}.\";\n";
    let broken_base_interface: &[u8] = b"public fn half(value: u8) -> result: u8 pure contract {\n  requires value > 1_u8;\n} doc \"Halves a value above one, \\u{41}.\";\n";
    let documented_root_body: &[u8] = b"fn main() -> status: std::process::ExitStatus pure {\n  doc \"Runs the program.\";\n  let code = pkg::user::use_half();\n  return std::process::exit_status(code: code);\n}\n";
    let broken_root_body: &[u8] = b"fn main() -> status: std::process::ExitStatus pure {\n  doc \"Runs the program, \\u{41}.\";\n  let code = pkg::user::use_half();\n  return std::process::exit_status(code: code);\n}\n";
    let records = |base_interface: &'static [u8],
                   root_interface: &'static [u8],
                   root_body: &'static [u8]|
     -> Vec<(&'static str, &'static [u8])> {
        vec![
            ("base/module.wfm", base_interface),
            ("base/half.wf", BASE_BODY),
            ("user/module.wfm", USER_INTERFACE),
            ("user/use.wf", USER_BODY),
            ("tool/module.wfm", TOOL_INTERFACE),
            ("tool/spare.wf", TOOL_BODY),
            ("module.wfm", root_interface),
            ("main.wf", root_body),
        ]
    };
    let directory = CacheDirectory::new("broken-doc");
    let cache = directory.open();
    let good = records(BASE_INTERFACE, ROOT_INTERFACE, documented_root_body);
    assert_eq!(rejection(&graph, &good, &cache), None);
    for (place, broken) in [
        (
            "the interface of the entry's module",
            records(BASE_INTERFACE, broken_root_interface, documented_root_body),
        ),
        (
            "the body of the entry's function",
            records(BASE_INTERFACE, ROOT_INTERFACE, broken_root_body),
        ),
        (
            "the interface of a module it uses",
            records(broken_base_interface, ROOT_INTERFACE, documented_root_body),
        ),
    ] {
        assert_eq!(
            rejection(&graph, &broken, &cache),
            Some("FORM-7"),
            "{place}"
        );
        assert_eq!(
            rejection(&graph, &broken, &cache),
            Some("FORM-7"),
            "{place}: nothing was recorded for the rejected build"
        );
    }
    // The module the good records were built to is still recorded.
    let inputs = module_inputs(&graph, &good);
    let (_, reused) = driver::build_module_entry(
        &graph,
        &inputs,
        driver::ModuleEntry::Named("app"),
        CompilerLimits::default(),
        OverlapLowering::Off,
        Some(&cache),
    )
    .expect("the good records build");
    assert!(reused);
}

/// An entry whose requirement no caller proves keeps a comment quoting the
/// rejection of the generated caller, with byte offsets and source lines, so
/// the module stands for the bytes it was built from and no others.
#[test]
fn a_doc_edit_does_not_reuse_an_output_with_the_unadmitted_caller_comment() {
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg: [std::process];\n\nentry app = pkg::main;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let build = |doc: &str, cache: Option<&driver::BuildCache>| {
        let interface = format!(
            "public fn main() -> status: std::process::ExitStatus pure contract {{\n  requires 1_u64 <= 0_u64;\n}} doc \"{doc}\";\n"
        );
        let body = "fn main() -> status: std::process::ExitStatus pure contract {\n  requires 1_u64 <= 0_u64;\n} {\n  return std::process::exit_status(code: 0_u8);\n}\n";
        let records: [(&str, &[u8]); 2] = [
            ("module.wfm", interface.as_bytes()),
            ("main.wf", body.as_bytes()),
        ];
        let inputs = module_inputs(&graph, &records);
        let (module, reused) = driver::build_module_entry(
            &graph,
            &inputs,
            driver::ModuleEntry::Named("app"),
            CompilerLimits::default(),
            OverlapLowering::Off,
            cache,
        )
        .expect("an uninhabited entry builds as a library");
        (module.into_string(), reused)
    };
    let directory = CacheDirectory::new("doc-edit-comment");
    let cache = directory.open();
    let (first, reused) = build("Never callable.", Some(&cache));
    assert!(!reused);
    assert!(
        first.contains("Executable caller was not admitted"),
        "{first}"
    );
    let (second, reused) = build("Never callable, as its requirement says.", Some(&cache));
    assert!(!reused, "the comment quotes bytes the edit moved");
    assert!(second == build("Never callable, as its requirement says.", None).0);
    let (_, reused) = build("Never callable, as its requirement says.", Some(&cache));
    assert!(reused, "the same bytes again are the recorded ones");
}

/// The digest a derivation gives for a record of its module is the digest of
/// the record's text with every `doc` string emptied that a derivation of the
/// record alone gives, whatever other records share the derivation; it holds
/// for programs that differ in `doc` strings alone and not for others.
#[test]
fn a_records_text_without_doc_strings_does_not_depend_on_its_derivation() {
    let graph = graph();
    let directory = CacheDirectory::new("record-meanings");
    let cache = directory.open();
    let edited = Program { code: 3, ..PLAIN };
    for program in [&REWORDED, &PLAIN, &edited] {
        build(&graph, program, Some(&cache));
    }
    let digest = |program: &Program<'_>, body: bool| {
        let (interface, text) = program.records();
        let bytes = if body { text } else { interface };
        entry_records::recorded_meaning(&cache, bytes.as_bytes())
    };
    for body in [false, true] {
        assert!(digest(&PLAIN, body).is_some());
        assert_eq!(digest(&PLAIN, body), digest(&REWORDED, body));
    }
    assert_ne!(digest(&PLAIN, true), digest(&edited, true));
    assert_eq!(digest(&PLAIN, false), digest(&edited, false));
    for program in [&REWORDED, &PLAIN] {
        let (interface, body) = program.records();
        for bytes in [interface.as_bytes(), body.as_bytes()] {
            let alone = driver::reads::record_meaning(bytes, CompilerLimits::default())
                .expect("the record derives alone");
            assert_eq!(
                entry_records::recorded_meaning(&cache, bytes),
                Some(driver::content_digest(&alone))
            );
        }
    }
}
