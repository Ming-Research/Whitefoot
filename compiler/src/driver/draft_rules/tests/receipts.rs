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
use crate::semantic::overlap::{FunctionOverlap, ProgramOverlap};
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

/// Two programs that differ in one thing `probe`, or what it calls, reads
/// outside its own body: the first is accepted, the second is not.
fn proof_edits() -> Vec<(&'static str, String, String)> {
    let read = |items: &str, parameters: &str, row: &str, bound: &str| {
        format!("{items}\nfn probe({parameters}) -> result: u64 {row} {{\n  let cells = array_filled::<u64, 8>(value: 0_u64);\n  {bound}\n}}\n{MAIN}")
    };
    let most = |value: &str| format!("const most: u64 = {value};\n");
    let constant = |value: &str| read(&most(value), "i: u64", "pure", "if i < most {\n    return cells[i];\n  }\n  return 0_u64;");
    let required = |value: &str| read(&most(value), "i: u64", "pure contract {\n  requires i < most;\n}", "return cells[i];");
    // No element of the table is written where the body reads it [CONST-2].
    let element = |last: &str| {
        let table = format!("const table: Array<u64, 2> =[7_u64, {last}];\n");
        read(&table, "i: u64", "pure", "if i < 2_u64 {\n    let at = table[i];\n    return cells[at];\n  }\n  return 0_u64;")
    };
    let callee = |clause: &str, bound: &str, parameters: &str, value: &str| {
        format!("fn small({parameters}) -> r: u64 pure contract {{\n  {clause} < {bound};\n}} {{\n  return {value};\n}}\n")
    };
    let promise = |items: &str, bound: &str| {
        read(&format!("{items}{}", callee("ensures r", bound, "", "0_u64")), "i: u64", "pure", "let at = small();\n  return cells[at];")
    };
    let requirement = |bound: &str| {
        read(&callee("requires n", bound, "n: u64", "n"), "i: u64", "pure", "let got = small(n: 7_u64);\n  return got;")
    };
    let small = |bound: &str| format!("struct Small {{\n  at: u64;\n  invariant within(small): small.at < {bound};\n}}\n");
    let invariant = |bound: &str| read(&small(bound), "it: &Small", "reads(it)", "let at = it^.at;\n  return cells[at];");
    let returned = |bound: &str| {
        let items = format!("{}\nfn make() -> made: Small pure {{\n  return Small(at: 0_u64);\n}}\n", small(bound));
        read(&items, "i: u64", "pure", "let made = make();\n  let at = made.at;\n  return cells[at];")
    };
    let nested = |bound: &str| read(&small(bound), "rows: &Array<Small, 2>", "reads(rows)", "let at = rows^[0_u64].at;\n  return cells[at];");
    let bounded = |value: &str| {
        let items = format!("{}\n{}", most(value), small("most"));
        read(&items, "rows: &Array<Small, 2>", "reads(rows)", "let at = rows^[0_u64].at;\n  return cells[at];")
    };
    // The certificate's pairs are the entries of the row [PAR-3].
    let certified = |row: &str| {
        format!("fn put(v: &Array<u64, 8>, j: u64) -> r: unit writes({row}) contract {{\n  requires j < 8_u64;\n}} {{\n  set v^[j] = j;\n  return unit;\n}}\n\nfn probe(v: &Array<u64, 8>) -> r: unit writes(v) {{\n  for (\n    i in 0_u64..8_u64,\n    apart(a, b) {{\n    }}\n  ) {{\n    put(v: v, j: i);\n  }}\n  return unit;\n}}\n{MAIN}")
    };
    let owed = |bound: &str| read(&small(bound), "i: u64", "pure", "let made = Small(at: 5_u64);\n  return cells[made.at];");
    let field = |length: &str| {
        format!("struct Row {{\n  cells: Array<u64, {length}>;\n}}\n\nfn probe(it: &Row) -> result: u64 reads(it) {{\n  return it^.cells[7_u64];\n}}\n{MAIN}")
    };
    // What the call writes is known after it no longer [EFF-5].
    let touching = |row: &str, statement: &str| {
        let items = format!("fn touch(cell: &u64) -> result: unit {row} {{\n  {statement}\n  return unit;\n}}\n");
        read(&items, "i: u64", "pure", "let at = 3_u64;\n  touch(cell: &at);\n  return cells[at];")
    };
    // A range clause of a domain query or of a row over an element [REL-1].
    let ranged = |known: &str, owed: &str| {
        let clause = |conclusion: &str| format!("  requires forall all(k in 0_u64..2_u64): {conclusion};\n");
        let taking = |name: &str, conclusion: &str, body: &str| {
            format!("fn {name}(a: &Array<u64, 2>) -> result: unit pure contract {{\n{}}} {{\n{body}  return unit;\n}}\n", clause(conclusion))
        };
        format!("{}\n{}{MAIN}", taking("need", owed, ""), taking("probe", known, "  need(a: a);\n"))
    };
    vec![
        ("a constant", constant("8_u64"), constant("9_u64")),
        ("an element of a constant", element("7_u64"), element("9_u64")),
        ("a constant of a requirement", required("8_u64"), required("9_u64")),
        ("a constant of a callee's promise", promise(&(most("8_u64") + "\n"), "most"), promise(&(most("9_u64") + "\n"), "most")),
        ("a callee's promise", promise("", "8_u64"), promise("", "9_u64")),
        ("a callee's requirement", requirement("8_u64"), requirement("7_u64")),
        ("a callee's writes", touching("reads(cell)", "let seen = cell^;"), touching("writes(cell)", "set cell^ = 9_u64;")),
        ("a type's invariant", invariant("8_u64"), invariant("9_u64")),
        ("the invariant of a callee's result", returned("8_u64"), returned("9_u64")),
        ("the invariant of an element", nested("8_u64"), nested("9_u64")),
        ("the invariant a construction owes", owed("8_u64"), owed("5_u64")),
        ("a constant of the invariant of an element", bounded("8_u64"), bounded("9_u64")),
        ("a callee's row a separation certificate reads", certified("v[j]"), certified("v")),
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
    ]
}

/// A proof stands only for what it was judged from: with the records of the
/// accepted program kept, an edit of one thing a function reads outside its
/// own body has the verdict it has with none.
#[test]
fn an_edit_of_anything_a_proof_reads_judges_it_again() {
    for (name, accepted, rejected) in proof_edits() {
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

/// Two programs that differ in one thing the permissions of `run` read
/// outside its own body: its two calls may overlap in the first.
fn permission_edits() -> Vec<(&'static str, String, String)> {
    let program = |at: &str, beside: [&str; 2], renew: [&str; 2]| {
        let taking = |name: &str, [row, statement]: [&str; 2]| {
            format!("fn {name}(slot: &Slot) -> result: unit {row} {{\n  {statement}\n  return unit;\n}}\n\n")
        };
        format!(
            "struct Slot {{\n  at: {at};\n  other: u64;\n}}\n\n{}{}fn run(slot: &Slot) -> result: unit writes(slot) {{\n  beside(slot: slot);\n  renew(slot: slot);\n  return unit;\n}}\n{MAIN}",
            taking("beside", beside),
            taking("renew", renew),
        )
    };
    let nothing = ["pure", "let seen = 0_u64;"];
    let reads = ["reads(slot.other)", "let seen = slot^.other;"];
    let writes = ["writes(slot.other)", "set slot^.other = 3_u64;"];
    let holding = |at: &str, value: &str| program(at, nothing, ["writes(slot.at)", &format!("set slot^.at = {value};")]);
    let boxed = holding("Box<u64>", "box_new::<u64>(value: 1_u64)");
    vec![
        ("a callee's reads", program("u64", nothing, writes), program("u64", reads, writes)),
        ("a callee's writes", program("u64", reads, ["writes(slot.at)", "set slot^.at = 3_u64;"]), program("u64", reads, writes)),
        // Its boundary reaches a one-word cell [PAR-1].
        ("a callee's boundary", program("u64", nothing, writes), program("DecisionCell", nothing, writes)),
        ("a type that holds a handle", boxed.clone(), holding("Shared<u64>", "shared_new::<u64>(value: 1_u64)")),
        // The second call releases what the first borrows [OWN-7].
        ("what a callee releases", holding("u64", "3_u64"), boxed),
    ]
}

/// What the call of `beside` may overlap with; `None` where nothing.
fn beside_overlaps(permitted: &Permitted) -> Option<FunctionOverlap> {
    let of_run = |overlap: &&FunctionOverlap| overlap.pairs.iter().any(|[first, _]| first.callee_name == "beside");
    permitted.0.functions.iter().find(of_run).cloned()
}

/// [PAR-1] Permissions stand only for what they were judged from: with the
/// records of the first program kept, the second is permitted what it is with
/// none.
#[test]
fn an_edit_of_anything_a_permission_reads_judges_it_again() {
    for (name, first, second) in permission_edits() {
        let records = Kept::default();
        let (before, _) = records.permits(&first);
        assert_eq!(records.permits(&first), (before.clone(), 0), "{name}");
        assert!(beside_overlaps(&before).is_some(), "{name}: {before:?}");
        let alone = Kept::default().permits(&second).0;
        assert_ne!(beside_overlaps(&alone), beside_overlaps(&before), "{name}");
        assert_eq!(records.permits(&second).0, alone, "{name}");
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

/// [PAR-4, MOD-8] what a check with records permits is what one without
/// permits, where the callees of two loops call each other: the records are
/// asked in another order than the loops are.
#[test]
fn loops_through_callees_that_call_each_other_are_permitted_alike_from_records() {
    let mut wrong = Vec::new();
    for (both_loop_first, both_first) in [(true, true), (true, false), (false, true), (false, false)] {
        let source = format!("{}{MAIN}", super::permissions::mutual_callees(both_loop_first, both_first));
        let records = Kept::default();
        let (cold, _) = records.permits(&source);
        let (warm, _) = records.permits(&source);
        if warm != cold {
            let named = format!("the loop of `both` first: {both_loop_first}, `both` declared first: {both_first}");
            wrong.push(format!("== {named}\nwithout records:\n{}\nwith them:\n{}", cold.1.join("\n"), warm.1.join("\n")));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [STATE-1, MOD-8] a function read from its record has the disposition its
/// judgment gave: no caller can meet the first one's requirements.
#[test]
fn a_record_gives_back_whether_the_entry_is_reachable() {
    for (second, uninhabited) in [("value < 0_i32", true), ("value <= 9_i32", false)] {
        let source = format!(
            "fn probe(value: i32) -> result: unit pure contract {{\n  requires value >= 0_i32;\n  requires {second};\n}} {{\n  return unit;\n}}\n{MAIN}"
        );
        let records = Kept::default();
        let disposition = || {
            records.missed.lock().expect("misses").clear();
            let found = with_program_receipts(
                &[SourceInput::new("draft.wf", source.as_bytes())],
                None,
                CompilerLimits::default(),
                (RuleSet::Draft, VerdictScope::Bundle),
                Some(&records),
                |checked, _| {
                    let probe = checked.data.functions.iter().find(|function| function.name == "probe");
                    Ok(probe.map(|probe| format!("{:?}", probe.body_disposition)))
                },
            )
            .unwrap_or_else(|failure| panic!("{failure}"));
            (found.expect("the function is checked"), records.missed.lock().expect("misses").len())
        };
        let (judged, worked_out) = disposition();
        assert!(worked_out > 0 && judged.starts_with("Uninhabited") == uninhabited, "{second}: {judged}, {worked_out}");
        assert_eq!(disposition(), (judged, 0), "{second}");
    }
}

/// [MOD-8] a module's verdict stands under the rules it was judged by alone:
/// the draft forms a clause that reads through another read, and the active
/// rules do not.
#[test]
fn a_module_s_verdict_stands_under_its_own_rules_alone() {
    let head = "fn run(a: &Array<u64, 10>, b: &Array<u64, 4>, i: u64) -> r: unit pure contract {\n  requires i < 4_u64;\n  requires b^[i] < 10_u64;\n  requires a^[b^[i]] <= 3_u64;\n}";
    let (interface, body) = (format!("public {head} doc \"Runs.\";\n"), format!("{head} {{\n  return unit;\n}}\n"));
    let modules = super::expansion::Modules::new(
        "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n",
        &[("data/module.wfm", &interface), ("data/run.wf", &body), ("main.wf", MAIN.trim_start())],
    );
    let accepts = |front: FrontEnd<'_>| {
        modules.with(|graph, inputs| {
            let check = ("pkg::data", false);
            super::super::module_verdict_under(graph, inputs, check, CompilerLimits::default(), front)
                .is_ok_and(|verdict| matches!(verdict.outcome, crate::driver::CheckOutcome::Accepted { .. }))
        })
    };
    assert!(accepts(FrontEnd::Draft(None)) && !accepts(FrontEnd::Active(None)));
    for draft_first in [true, false] {
        let directory = CacheDirectory::new(&format!("module-rules-{draft_first}"));
        let cache = directory.open();
        for draft in [draft_first, !draft_first, draft_first] {
            let front = if draft { FrontEnd::Draft(Some(&cache)) } else { FrontEnd::Active(Some(&cache)) };
            assert_eq!(accepts(front), draft, "the draft first: {draft_first}, now the draft: {draft}");
        }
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
