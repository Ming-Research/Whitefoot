//! [MOD-8] what the draft's checks keep for a later check: each function's
//! proof, the accumulation answers about its body and its permissions. Every
//! test compares a check that reads records with one that has none.

use super::super::super::tests::{CacheDirectory, module_inputs};
use super::super::{
    FrontEnd, composition_inputs, entry_selection, require_module_verdicts, with_checked_program_using,
    with_library_records_under,
};
use super::nested_subscripts::Kept;
use super::{MAIN, judge};
use crate::driver::{BuildCache, Selection, compile_selected, with_program_receipts};
use crate::semantic::overlap::ProgramOverlap;
use crate::{CompilationFailure, CompilerLimits, ModuleEntry, OverlapLowering, RuleSet, SourceInput, VerdictScope};

/// What lowering and the report read of an accepted program.
type Permitted = (ProgramOverlap, Vec<String>);

fn permitted(checked: &crate::CheckedProgram) -> Permitted {
    let ledger = checked.data.permission_ledger.iter().map(|line| line.text.clone()).collect();
    (checked.data.overlap.clone(), ledger)
}

impl Kept {
    /// What the draft permits in `source`, with these records; the records
    /// say how often something was worked out instead of read.
    fn permits(&self, source: &str) -> (Permitted, usize) {
        self.missed.lock().expect("misses").clear();
        let permitted = with_program_receipts(
            &[SourceInput::new("draft.wf", source.as_bytes())],
            None,
            CompilerLimits::default(),
            (RuleSet::Draft, VerdictScope::Bundle),
            Some(self),
            |checked, _| Ok(permitted(&checked)),
        )
        .unwrap_or_else(|failure| panic!("{source}\n{failure}"));
        let missed = self.missed.lock().expect("misses");
        assert!(missed.iter().all(|keyed| *keyed), "each function has a key: {source}");
        (permitted, missed.len())
    }
}

/// `count` updates a cell of `hist` in each iteration through `step`, which
/// passes it on to `bump`, whose body is `update`.
fn chain(update: &str) -> String {
    format!(
        "fn bump(cell: &u64, by: u64) -> result: unit writes(cell) {{
  {update}
  return unit;
}}

fn step(cell: &u64, by: u64) -> result: unit writes(cell) {{
  bump(cell: cell, by: by);
  return unit;
}}

fn count(a: &Array<u64, 8>) -> result: u64 reads(a) {{
  let hist = array_filled::<u64, 8>(value: 0_u64);
  for (k in 0_u64..8_u64) {{
    let x = a^[k];
    if x < 8_u64 {{
      step(cell: &hist[x], by: k);
    }}
  }}
  return hist[0_u64];
}}
{MAIN}"
    )
}

const ADDED: &str = "set cell^ = cell^ +wrap by;";

/// A later check of the same program works nothing out, wherever its items
/// stand and whatever ids its functions and types have, and permits what a
/// check with no record does.
#[test]
fn a_check_of_an_unchanged_program_works_nothing_out() {
    let source = chain(ADDED);
    let records = Kept::default();
    let (cold, worked_out) = records.permits(&source);
    assert!(worked_out > 0, "nothing was recorded yet");
    assert_eq!(cold, Kept::default().permits(&source).0);
    assert_eq!(records.permits(&source), (cold, 0));
    let moved = format!("struct Unrelated {{\n  value: u64;\n}}\n\nfn unrelated(it: Unrelated) -> result: u64 pure {{\n  return it.value;\n}}\n\n{source}");
    // The proof and the permissions of the function added.
    assert_eq!(records.permits(&moved), (Kept::default().permits(&moved).0, 2));
}

/// [PAR-4] The permissions of a loop rest on how the callees of its callee
/// accumulate, though their bodies are in no key of it: an edit that leaves
/// each answer as it was judges the edited function alone again, and one that
/// changes an answer judges the loop again.
#[test]
fn an_edit_of_a_body_judges_again_what_its_answers_change() {
    let records = Kept::default();
    let (added, _) = records.permits(&chain(ADDED));
    // `bump`'s proof, its permissions and the answer about its body.
    let (added_more, worked_out) = records.permits(&chain("set cell^ = cell^ +wrap by;\n  let unused = by;"));
    assert_eq!(worked_out, 3);
    assert_eq!(added_more.0.functions.last(), added.0.functions.last());
    let plain = chain("set cell^ = by;");
    let (written, worked_out) = records.permits(&plain);
    assert_eq!(written, Kept::default().permits(&plain).0);
    assert_ne!(written.1, added.1, "two iterations may write one cell");
    // Besides those three, the answer about `step` and the loop's permissions.
    assert!(worked_out >= 5, "{worked_out}");
    for again in [chain(ADDED), plain, chain("set cell^ = cell^ *wrap by;")] {
        assert_eq!(records.permits(&again).0, Kept::default().permits(&again).0, "{again}");
    }
}

/// [PAR-4] An answer reached through a cycle of calls is kept by no function
/// on the cycle: whichever is asked first, an edit within the cycle reaches
/// the loop.
#[test]
fn an_edit_within_a_cycle_of_calls_reaches_the_loop() {
    let source = |last: &str| {
        chain("if 1_u64 < by {\n    let less = by / 2_u64;\n    step(cell: cell, by: less);\n  } else {\n    LAST\n  }").replace("LAST", last)
    };
    let records = Kept::default();
    for last in [ADDED, "set cell^ = by;", ADDED] {
        let source = source(last);
        assert_eq!(records.permits(&source).0, Kept::default().permits(&source).0, "{source}");
    }
}

/// [PAR-4, EXEC-1] Marks are compared by value: a record holds the constant a
/// callee's body writes, by names the next check knows its types by.
#[test]
fn a_constant_a_callee_marks_a_cell_with_is_read_back() {
    let source = |second: u64| {
        let mark = |name: &str, constant: &str| {
            format!("fn {name}(cell: &Shade) -> result: unit writes(cell) {{\n  set cell^ = {constant};\n  return unit;\n}}\n\n")
        };
        format!(
            "struct Shade {{
  red: u64;
  blue: u64;
}}

const one: Shade = Shade(red: 1_u64, blue: 2_u64);

const other: Shade = Shade(red: 1_u64, blue: {second}_u64);

{}{}fn paint(a: &Array<u64, 8>) -> result: u64 reads(a) {{
  let none = Shade(red: 0_u64, blue: 0_u64);
  let cells = array_filled::<Shade, 8>(value: none);
  for (k in 0_u64..8_u64) {{
    let x = a^[k];
    if x < 8_u64 {{
      mark_one(cell: &cells[x]);
      mark_other(cell: &cells[x]);
    }}
  }}
  return cells[0_u64].red;
}}
{MAIN}",
            mark("mark_one", "one"),
            mark("mark_other", "other"),
        )
    };
    let records = Kept::default();
    let (same, _) = records.permits(&source(2));
    assert_eq!(records.permits(&source(2)), (same.clone(), 0));
    let moved = format!("struct Unrelated {{\n  value: Bool;\n}}\n\n{}", source(2));
    assert_eq!(records.permits(&moved), (Kept::default().permits(&moved).0, 0));
    let (differing, _) = records.permits(&source(3));
    assert_eq!(differing, Kept::default().permits(&source(3)).0);
    assert_ne!(differing.1, same.1, "the marks differ");
}

/// [MOD-8, FN-4] a call through a function parameter reads the contract the
/// formal has at its actual, which no function's id names: its caller has a
/// key all the same, and the key holds that contract.
#[test]
fn a_call_through_a_formal_with_a_contract_is_taken_from_its_record() {
    for source in [
        include_str!("../../../../../tests/conformance/cases/fn4-pos-pure-frame-binding.wf"),
        include_str!("../../../../../tests/conformance/cases/msr3-pos-entry-written-reference-ensures.wf"),
    ] {
        let records = Kept::default();
        let (cold, worked_out) = records.permits(source);
        assert!(worked_out > 0, "nothing was recorded yet");
        assert_eq!(records.permits(source), (cold, 0));
    }
    let source = include_str!("../../../../../tests/conformance/cases/fn4-pos-pure-frame-binding.wf");
    let promised = "    ensures stack^.inner.len == entry(stack)^.inner.len;\n";
    assert_eq!(source.matches(promised).count(), 1);
    let weaker = source.replace(promised, "    ensures stack^.inner.len <= entry(stack)^.inner.len;\n");
    let records = Kept::default();
    assert!(records.check(source).0.is_ok());
    let alone = judge(&weaker, RuleSet::Draft).expect_err("the length is not promised");
    assert_eq!(alone.rule_id(), Some("REL-6"), "{alone}");
    let again = records.check(&weaker).0.expect_err("the length is not promised");
    assert_eq!(again.to_string(), alone.to_string());
}

/// A proof stands only for what it was judged from: with the records of the
/// accepted program kept, an edit of one thing a function reads outside its
/// own body has the verdict it has with none.
#[test]
fn an_edit_of_anything_a_proof_reads_judges_it_again() {
    let read = |items: &str, parameters: &str, bound: &str, cells: &str| {
        format!("{items}\nfn probe({parameters}) -> result: u64 pure {{\n  let cells = array_filled::<u64, {cells}>(value: 0_u64);\n  {bound}\n}}\n{MAIN}")
    };
    let constant = |value: &str| {
        read(&format!("const most: u64 = {value};\n"), "i: u64", "if i < most {\n    return cells[i];\n  }\n  return 0_u64;", "8")
    };
    let promise = |bound: &str| {
        let callee = format!("fn small() -> r: u64 pure contract {{\n  ensures r < {bound};\n}} {{\n  return 0_u64;\n}}\n");
        read(&callee, "i: u64", "let at = small();\n  return cells[at];", "8")
    };
    let requirement = |bound: &str| {
        let callee = format!("fn small(n: u64) -> r: u64 pure contract {{\n  requires n < {bound};\n}} {{\n  return n;\n}}\n");
        read(&callee, "i: u64", "let got = small(n: 7_u64);\n  return got;", "8")
    };
    let invariant = |bound: &str| {
        let declared = format!("struct Small {{\n  at: u64;\n  invariant within(small): small.at < {bound};\n}}\n");
        read(&declared, "it: &Small", "let at = it^.at;\n  return cells[at];", "8").replace("u64 pure {\n  let cells", "u64 reads(it) {\n  let cells")
    };
    let field = |length: &str| {
        format!("struct Row {{\n  cells: Array<u64, {length}>;\n}}\n\nfn probe(it: &Row) -> result: u64 reads(it) {{\n  return it^.cells[7_u64];\n}}\n{MAIN}")
    };
    // A range clause of a domain query or of a row over an element [REL-1].
    let ranged = |known: &str, owed: &str| {
        let clause = |conclusion: &str| format!("  requires forall all(k in 0_u64..2_u64): {conclusion};\n");
        let taking = |name: &str, conclusion: &str, body: &str| {
            format!("fn {name}(a: &Array<u64, 2>) -> result: unit pure contract {{\n{}}} {{\n{body}  return unit;\n}}\n", clause(conclusion))
        };
        format!("{}\n{}\n{MAIN}", taking("need", owed, ""), taking("probe", known, "  need(a: a);\n"))
    };
    for (name, accepted, rejected) in [
        ("a constant", constant("8_u64"), constant("9_u64")),
        ("a callee's promise", promise("8_u64"), promise("9_u64")),
        ("a callee's requirement", requirement("8_u64"), requirement("7_u64")),
        ("a type's invariant", invariant("8_u64"), invariant("9_u64")),
        ("a field's type", field("8"), field("7")),
        (
            "a callee's range query",
            ranged("a^[k] <= 9_u64", "a^[k] +defined 1_u64"),
            ranged("a^[k] <= 9_u64", "a^[k] -defined 1_u64"),
        ),
        (
            "a callee's range row",
            ranged("imin(a^[k], 4_u64) <= 3_u64", "imin(a^[k], 4_u64) <= 4_u64"),
            ranged("imin(a^[k], 4_u64) <= 3_u64", "imin(a^[k], 4_u64) <= 2_u64"),
        ),
    ] {
        let records = Kept::default();
        let (first, _) = records.check(&accepted);
        assert!(first.is_ok(), "{name}: {first:?}\n{accepted}");
        records.missed.lock().expect("misses").clear();
        let (warm, reused) = records.check(&accepted);
        assert!(warm.is_ok() && reused > 0, "{name}: {warm:?}, {reused} reused");
        // A function with no key would be judged again whatever the edit.
        assert!(records.missed.lock().expect("misses").is_empty(), "{name}: a function of it was judged again");
        let alone = judge(&rejected, RuleSet::Draft).expect_err(name).to_string();
        let (again, _) = records.check(&rejected);
        assert_eq!(again.expect_err(name).to_string(), alone, "{name}");
    }
}

/// No record of one rule set stands under the other.
#[test]
fn a_record_stands_under_its_own_rules_alone() {
    let source = chain(ADDED);
    let records = Kept::default();
    let check = |rule_set: RuleSet| {
        *records.reused.lock().expect("count") = 0;
        with_program_receipts(
            &[SourceInput::new("draft.wf", source.as_bytes())],
            None,
            CompilerLimits::default(),
            (rule_set, VerdictScope::Bundle),
            Some(&records),
            |_, _| Ok(()),
        )
        .unwrap_or_else(|failure| panic!("{failure}"));
        *records.reused.lock().expect("count")
    };
    for (first, second) in [(RuleSet::Active, RuleSet::Draft), (RuleSet::Draft, RuleSet::Active)] {
        records.receipts.lock().expect("receipts").clear();
        assert_eq!(check(first), 0);
        assert_eq!(check(second), 0, "{second:?} after {first:?}");
        assert!(check(first) > 0 && check(second) > 0);
    }
}

const GRAPH: &[u8] = b"pkg::hist: [];\npkg: [pkg::hist, std::process];\n\nentry app = pkg::main;\n";
const INTERFACE: &[u8] = b"public fn bump(cell: &u64, by: u64) -> result: unit writes(cell) doc \"Adds to a cell.\";\n";
const COUNT: &[u8] = b"fn count(a: &Array<u64, 8>) -> result: u64 reads(a) {
  let hist = array_filled::<u64, 8>(value: 0_u64);
  for (k in 0_u64..8_u64) {
    let x = a^[k];
    if x < 8_u64 {
      pkg::hist::bump(cell: &hist[x], by: k);
    }
  }
  return hist[0_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// What `read` gives of the entry's composition of the program whose `bump`
/// has the body `update`, whose modules are checked under the draft's rules
/// first, with the records in `cache`.
fn composed<T>(
    update: &str,
    cache: Option<&BuildCache>,
    read: impl FnOnce(&[SourceInput<'_>], &[crate::ModuleRecord], &Selection<'_>, FrontEnd<'_>) -> Result<T, CompilationFailure>,
) -> Result<T, CompilationFailure> {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_graph(SourceInput::new("modules.wfg", GRAPH), limits)?;
    let body = format!("fn bump(cell: &u64, by: u64) -> result: unit writes(cell) {{\n  {update}\n  return unit;\n}}\n");
    let records: [(&str, &[u8]); 4] = [
        ("hist/module.wfm", INTERFACE),
        ("hist/bump.wf", body.as_bytes()),
        ("module.wfm", b"public fn main() -> status: std::process::ExitStatus pure doc \"Counts.\";\n"),
        ("main.wf", COUNT),
    ];
    let inputs = module_inputs(&graph, &records);
    let inputs = &with_library_records_under(&graph, &inputs, RuleSet::Draft);
    let front = FrontEnd::Draft(cache);
    let selection = entry_selection(&graph, ModuleEntry::Named("app"))?;
    let (modules, selected) = composition_inputs(&graph, inputs, selection.module);
    require_module_verdicts(&graph, inputs, &modules, limits, front)?;
    read(&selected, graph.modules(), &selection, front)
}

/// What the composition's check permits.
fn entry(update: &str, cache: Option<&BuildCache>) -> Result<Permitted, CompilationFailure> {
    composed(update, cache, |inputs, modules, _, front| {
        let limits = CompilerLimits::default();
        with_checked_program_using(inputs, Some(modules), limits, front, VerdictScope::Composition, |checked, _| {
            Ok(permitted(&checked))
        })
    })
}

/// The module the entry of [`entry`] lowers to with every permitted overlap
/// handed out, with the records in `cache`.
fn lowered(update: &str, cache: Option<&BuildCache>) -> String {
    composed(update, cache, |inputs, modules, selection, front| {
        let limits = CompilerLimits::default();
        let reported = compile_selected(inputs, Some(modules), limits, OverlapLowering::On, selection, front)?;
        Ok(reported.module.into_string())
    })
    .unwrap_or_else(|failure| panic!("{failure}"))
}

/// The checks of the modules keep the proofs an entry's composition reads,
/// and no permission, which the composition works out and keeps: a module's
/// check sees no other module's body.
#[test]
fn an_entry_reads_the_proofs_its_modules_kept() {
    let directory = CacheDirectory::new("draft-entry-receipts");
    let cache = directory.open();
    let checked = |update: &str| {
        let (before, keyless) = cache.receipt_misses();
        let permitted = entry(update, Some(&cache)).unwrap_or_else(|failure| panic!("{failure}"));
        let (after, now_keyless) = cache.receipt_misses();
        assert_eq!(keyless, now_keyless, "each function has a key");
        assert_eq!(permitted, entry(update, None).unwrap_or_else(|failure| panic!("{failure}")), "{update}");
        // Lowering reads the restored functions as it reads checked ones.
        assert_eq!(lowered(update, Some(&cache)), lowered(update, None), "{update}");
        (permitted, after - before)
    };
    let (added, _) = checked(ADDED);
    assert_eq!(checked(ADDED), (added.clone(), 0));
    // The proof of `bump`, its permissions, the answer about its body, and
    // the permissions of the loop in the other module that asks for it.
    let (written, worked_out) = checked("set cell^ = by;");
    assert_ne!(written.1, added.1);
    assert_eq!(worked_out, 4);
}
