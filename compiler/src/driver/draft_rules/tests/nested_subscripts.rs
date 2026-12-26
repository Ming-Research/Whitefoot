//! [REL-3, REL-4, REL-6, EFF-5] contract clauses with a subscript inside a
//! subscript, which the active formation stops at as unimplemented and the
//! draft's formation forms. The new checker is their only judge: where it
//! decides the function, both subscripts are owed defined, each below its own
//! base's length, and where anything else would have to speak for the clause
//! the program stops as an unsupported capability and is never accepted.

use std::cell::RefCell;
use std::collections::HashMap;

use super::requirement_subscripts::{decided, decided_of, field};
use super::{KEPT, LOOSE, MAIN, judge, span};
use crate::semantic::ProofReceipts;
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::semantic::kernel::permission::recording::Recording;
use crate::semantic::kernel::permission::report::lines;
use crate::semantic::kernel::permission::{Resting, Verdict};
use crate::{CompilationFailure, CompilationFailureKind, CompilationStage, CompilerLimits, RuleSet, SourceInput};

macro_rules! case {
    ($name:literal) => {
        include_str!(concat!("../../../../../tests/conformance/next/cases/", $name, ".wf"))
    };
}

const PLACES: &str = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64";
const BOUNDS: &str = "  requires i < b^.len;\n  requires b^[i].len < a^.len;\n";
const AT_MOST: &str = "  requires a^[b^[i].len].len <= 3_u64;\n";
const RESULT: &str = "  ensures r <= a^[b^[i].len].len;\n";

/// `name` over [`PLACES`] with `contract`, returning 0.
fn declared(name: &str, contract: &str) -> String {
    format!("fn {name}({PLACES}) -> r: u64 pure contract {{\n{BOUNDS}{contract}}} {{\n  return 0_u64;\n}}\n")
}

/// The program of `items` and an empty `main`.
fn program(items: &[&str]) -> String {
    items.join("\n") + MAIN
}

/// A function that tests what `callee` requires, `width` bounding the element
/// in the place of 3, and calls it.
fn caller(callee: &str, width: &str) -> String {
    format!(
        "fn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>]) -> r: u64 reads(a), reads(b) {{\n  if 0_u64 < b^.len {{\n    let at = b^[0_u64].len;\n    if at < a^.len {{\n      if a^[at].len <= {width} {{\n        return {callee}(a: a, b: b, i: 0_u64);\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n"
    )
}

/// `probe`, whose last statement returns 0, with a parameter that leaves it to
/// the active verdict.
pub(super) fn undecided(probe: &str) -> String {
    let probe = probe
        .replacen("probe(", "probe(loose: Loose, out: &[u64], ", 1)
        .replacen(" pure ", " writes(out) ", 1)
        .replacen("reads(b) ", "reads(b), writes(out) ", 1)
        .replacen("\n  return 0_u64;\n}\n", &format!("\n{KEPT}  return 0_u64;\n}}\n"), 1);
    format!("{LOOSE}{probe}")
}

/// Checks that `source` stops as an unsupported capability, and gives what
/// the draft's acceptance did with each function before it.
fn unsupported(source: &str) -> Vec<(String, Decision)> {
    let (verdict, made) = decisions(|| judge(source, RuleSet::Draft));
    let failure = verdict.expect_err(source);
    assert_eq!(failure.kind(), CompilationFailureKind::Unsupported, "{source}{failure}");
    assert_eq!(failure.stage(), CompilationStage::Semantics, "{source}{failure}");
    made
}

/// [REL-3, REL-4] each of the two subscripts is owed where the clause is,
/// after the one inside it, and the requirement and the postcondition hold
/// for the body and the caller.
#[test]
fn a_nested_subscript_is_bounded_where_its_clause_is_owed() {
    for (source, name) in [
        (case!("rel4-pos-a-nested-subscript-in-a-requires"), "narrow"),
        (case!("rel4-pos-a-nested-subscript-in-an-ensures"), "width"),
    ] {
        for function in [name, "probe"] {
            let verdict = decided_of(source, function);
            assert!(verdict.is_ok(), "{function}: {verdict:?}");
        }
    }
    let outer = "b^[i].len < a^.len";
    let unbounded = |place, bounds: &str, contract: &str, at: &str| {
        (place, program(&[&declared("probe", contract).replace(BOUNDS, bounds)]), at.to_owned())
    };
    for (place, source, cited) in [
        ("Requirement", case!("rel4-neg-a-nested-subscript-in-a-requires-unbounded").to_owned(), "[b^[i].len]".to_owned()),
        ("Postcondition", case!("rel4-neg-a-nested-subscript-in-an-ensures-unbounded").to_owned(), "[b^[i].len]".to_owned()),
        unbounded("Requirement", "", AT_MOST, "[i]"),
        unbounded("Postcondition", "", RESULT, "[i]"),
    ] {
        let name = ["narrow", "width", "probe"].into_iter().find(|name| source.contains(&format!("fn {name}("))).expect("a name");
        let failure = decided_of(&source, name).expect_err(&source);
        let text = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
        assert_eq!(&source[span(&failure)], cited, "{text}");
        assert_eq!(field(&text, "place"), place, "{text}");
        if cited != "[i]" {
            assert_eq!(field(&text, "instance"), outer, "{text}");
        }
    }
}

/// [REL-3] A requirement holds for the ones written after it and not for
/// those before, whichever of them the active formation forms.
#[test]
fn a_nested_requirement_holds_after_it_and_no_earlier() {
    let bounded = "  requires a^[b^[i].len].len < b^.len;\n";
    let reads = "  requires b^[a^[b^[i].len].len].len <= 2_u64;\n";
    let source = program(&[&declared("probe", &format!("{bounded}{reads}"))]);
    assert!(decided(&source).is_ok(), "{source}");
    let source = program(&[&declared("probe", &format!("{reads}{bounded}"))]);
    let failure = decided(&source).expect_err("the bound is written later");
    assert_eq!(&source[span(&failure)], "[a^[b^[i].len].len]", "{failure}");
    // A requirement the active formation forms, whose read the nested one
    // before it bounds.
    let formed = "  requires b^[k].len <= 2_u64;\n";
    let with_k = |contract: &str| program(&[&declared("probe", contract)]).replace("i: u64)", "i: u64, k: u64)");
    let below = "  requires a^[b^[i].len].len < b^.len;\n  requires k <= a^[b^[i].len].len;\n";
    let source = with_k(&format!("{below}{formed}"));
    assert!(decided(&source).is_ok(), "{source}");
    let source = with_k(&format!("{formed}{below}"));
    let failure = decided(&source).expect_err("the bound is written later");
    assert_eq!(&source[span(&failure)], "[k]", "{failure}");
}

/// [REL-6] a caller that proves less than the nested requirement is rejected
/// at its call, and a body that returns more than the nested postcondition
/// allows at the clause.
#[test]
fn a_nested_clause_s_instance_is_owed() {
    let source = program(&[&declared("narrow", AT_MOST), &caller("narrow", "4_u64")]);
    let failure = decided_of(&source, "probe").expect_err("4 is more than 3");
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
    assert_eq!(field(&text, "place"), "Requirement", "{text}");
    let source = program(&[&declared("probe", RESULT).replace("return 0_u64", "return 1_u64")]);
    let failure = decided(&source).expect_err("the length may be 0");
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
    assert_eq!(field(&text, "place"), "Postcondition", "{text}");
}

/// [REL-5] a routed nested postcondition no exit selects rejects its
/// function, as every other one does.
#[test]
fn a_nested_postcondition_no_exit_selects_is_rejected() {
    let source = format!(
        "fn probe({PLACES}) -> r: Option<u64> pure contract {{\n{BOUNDS}  ensures when Some(value: v): v <= a^[b^[i].len].len;\n}} {{\n  return None<u64>();\n}}\n{MAIN}"
    );
    let failure = judge(&source, RuleSet::Draft).expect_err("no exit returns Some");
    assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
}

/// The active checker judged neither the clause nor the call it binds, so its
/// verdict does not stand for a function that has the clause or calls one
/// with it.
#[test]
fn a_function_kept_on_the_active_verdict_stops_at_a_nested_clause() {
    let kept = |made: &[(String, Decision)]| {
        made.iter().any(|(name, decision)| name.starts_with("probe") && matches!(decision, Decision::Kept { .. }))
    };
    for contract in [AT_MOST, RESULT] {
        let own = undecided(&declared("probe", contract));
        assert!(kept(&unsupported(&program(&[&own]))), "{contract}");
        let source = program(&[&declared("narrow", contract), &undecided(&caller("narrow", "3_u64"))]);
        assert!(kept(&unsupported(&source)), "{contract}");
    }
    // Neither stops where the contract has no such clause.
    let plain = program(&[&declared("narrow", ""), &undecided(&caller("narrow", "3_u64"))]);
    assert!(judge(&plain, RuleSet::Draft).is_ok(), "{plain}");
}

/// [FN-4, REL-6] a binding whose formal or actual reads a nested place is
/// judged as one call of the actual: a requirement of the actual's follows
/// from the formal's, and a promise of the formal's from the actual's. A
/// nested place the formal does not name is refused before that.
#[test]
fn a_binding_of_a_nested_clause_is_judged_as_a_call() {
    let bound = |formal: &str, actual: &str| {
        format!(
            "interface Narrow {{\n  fn apply({PLACES}) -> r: u64 pure contract {{\n{}{}  }};\n}}\n\n{}\nbinding First : Narrow {{\n  apply = narrow;\n}}\n{MAIN}",
            BOUNDS.replace("  requires", "    requires"),
            if formal.is_empty() { String::new() } else { format!("  {formal}") },
            declared("narrow", actual)
        )
    };
    for (formal, actual, refused) in [
        ("", "", None),
        ("", AT_MOST, Some("FN-4")),
        (AT_MOST, AT_MOST, None),
        ("  requires a^[b^[i].len].len <= 4_u64;\n", AT_MOST, Some("REL-6")),
        ("  requires b^[0_u64].len < a^.len;\n    requires a^[b^[0_u64].len].len <= 3_u64;\n", AT_MOST, Some("FN-4")),
        (RESULT, "", Some("REL-6")),
        (RESULT, "  ensures r == 0_u64;\n", None),
    ] {
        let source = bound(formal, actual);
        match judge(&source, RuleSet::Draft) {
            Ok(()) => assert_eq!(refused, None, "{source}"),
            Err(failure) => {
                assert_eq!(failure.rule_id(), refused, "{source}{failure}");
                assert_eq!(&source[span(&failure)], "apply = narrow;", "{failure}");
                if refused == Some("FN-4") {
                    assert_eq!(field(&failure.to_string(), "place"), "a^[b^[i].len].len", "{failure}");
                }
            }
        }
    }
}

/// [EFF-5] a nested read is compared with what the call writes by its whole
/// path: beside a write of the same run the caller tests that the two elements
/// differ, and beside a write of another run it is separated.
#[test]
fn a_nested_read_beside_a_written_argument_is_separated_by_its_element() {
    let source = |run: &str, effects: &str| {
        format!(
            "fn mark({PLACES}, row: &Slots<u8, 8>) -> r: u64 writes(row.len), writes(row.next) contract {{\n{BOUNDS}{AT_MOST}  requires row^.len < row^.cap;\n}} {{\n  place_back(window: row, value: 0_u8);\n  return 0_u64;\n}}\n\nfn probe(rows: &[Slots<u8, 8>], spare: &[Slots<u8, 8>], b: &[Slots<u8, 8>]) -> r: u64 {effects} contract {{\n  requires 5_u64 < rows^.len;\n  requires 5_u64 < spare^.len;\n  requires 0_u64 < b^.len;\n}} {{\n  let at = b^[0_u64].len;\n  if at < rows^.len {{\n    if at != 5_u64 {{\n      if rows^[at].len <= 3_u64 {{\n        if {run}^[5_u64].len < 8_u64 {{\n          return mark(a: rows, b: b, i: 0_u64, row: &{run}^[5_u64]);\n        }}\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n{MAIN}"
        )
    };
    let tested = source("rows", "reads(b), writes(rows)");
    for apart in [&tested, &source("spare", "reads(rows), reads(b), writes(spare)")] {
        let verdict = decided(apart);
        assert!(verdict.is_ok(), "{apart}{verdict:?}");
    }
    let untested = tested.replace("at != 5_u64", "at != 4_u64");
    let failure = judge(&untested, RuleSet::Draft).expect_err("the two elements may be one");
    assert_eq!(failure.rule_id(), Some("EFF-5"), "{untested}{failure}");
}

/// [INV-1, PRF-1, ENT-2, MSR-1] a measure below a computed subscript in a
/// local invariant's target, in a relation a step writes, and in the loop
/// invariant a step names, under the active rules, which admit an offset that
/// is a measure without a subscript, for which the flow has no value, so it
/// stops, and reject one read below a subscript. Alone, a loop invariant of
/// either form is the new checker's to prove under the draft's [REL-2].
#[test]
fn an_invariant_s_computed_offset_is_judged_by_each_rule_set() {
    let source = |bound: &str, statements: &str| {
        format!(
            "fn probe({PLACES}) -> r: u64 pure contract {{\n{BOUNDS}{bound}}} {{\n{statements}  return 0_u64;\n}}\n{MAIN}"
        )
    };
    let looped = |read: &str, last: &str| {
        format!(
            "  let n = 0_u64;\n  loop @l (\n    invariant low: {read}\n  ) {{\n    set n = n +wrap 1_u64;\n    if n > 4_u64 {{\n      break @l;\n    }}\n{last}  }}\n"
        )
    };
    for (offset, bound, admitted) in [("b^[i].len", "", false), ("b^.len", "  requires b^.len < a^.len;\n", true)] {
        let read = format!("0_u64 <= a^[{offset}].len");
        let named = looped(&read, "    invariant again: 0_u64 <= n {\n      use low;\n    }\n");
        for (statements, rule) in [
            (format!("  invariant low: {read};\n"), "INV-1"),
            (format!("  invariant low: 0_u64 <= i {{\n    use ({read});\n  }}\n"), "PRF-1"),
            (named, "INV-1"),
        ] {
            let source = source(bound, &statements);
            let failure = judge(&source, RuleSet::Active).expect_err(&source);
            if admitted {
                assert_eq!(failure.kind(), CompilationFailureKind::Unsupported, "{source}{failure}");
            } else {
                assert_eq!(failure.rule_id(), Some(rule), "{source}{failure}");
                let reason = "measures a place whose subscript is itself read below a subscript";
                assert!(failure.to_string().contains(reason), "{source}{failure}");
            }
        }
        let alone = source(bound, &looped(&read, ""));
        let verdict = decided(&alone);
        assert!(verdict.is_ok(), "{alone}{verdict:?}");
        let failure = judge(&alone, RuleSet::Active).expect_err(&alone);
        let stops = failure.kind() == CompilationFailureKind::Unsupported;
        assert_eq!(stops, admitted, "{alone}{failure}");
    }
}

/// [PAR-1] a call's nested requirement is an obligation of the iteration that
/// makes the call. Where only the loop's `low`, which the iterations before
/// established, gives it, the loop has no permission, and the report names
/// the call; tested in the iteration, it leaves the loop its permission.
#[test]
fn a_nested_requirement_resting_on_the_iterations_before_denies_the_loop_its_permission() {
    let source = |body: &str| {
        let narrow = declared("narrow", "  requires a^[b^[i].len].len <= most;\n").replace("i: u64)", "i: u64, most: u64)");
        let probe = format!(
            "fn probe(count: u64, a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], seen: &[u64], out: &[u64]) -> r: u64 reads(a), reads(b), reads(seen), writes(out) contract {{\n  requires count <= seen^.len;\n  requires count <= out^.len;\n}} {{\n  if 0_u64 < b^.len {{\n    let at = b^[0_u64].len;\n    if at < a^.len {{\n      let size = a^[at].len;\n      for (\n        k in 0_u64..count,\n        invariant forall low(x in 0_u64..k): size <= seen^[x]\n      ) {{\n        if 0_u64 < k {{\n          let before = k - 1_u64;\n          let most = seen^[before];\n{body}        }}\n        let here = seen^[k];\n        if size > here {{\n          loop @spin {{\n            let idle = 0_u64;\n          }}\n        }}\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n"
        );
        program(&[&narrow, &probe])
    };
    let called = "          let v = narrow(a: a, b: b, i: 0_u64, most: most);\n          set out^[k] = v;\n";
    let tested = "          if size <= most {\n            let v = narrow(a: a, b: b, i: 0_u64, most: most);\n            set out^[k] = v;\n          }\n";
    for (body, granted) in [(called, false), (tested, true)] {
        let source = source(body);
        let recording = Recording::start();
        let verdict = decided(&source);
        assert!(verdict.is_ok(), "{source}{verdict:?}");
        let mut functions = recording.finish().into_iter().filter(|group| group.old.is_some()).flat_map(|group| group.functions);
        let record = functions.find(|record| record.function == "probe").expect("the new checker judges the loop");
        let permissions = record.permissions.as_ref().unwrap_or_else(|failure| panic!("{}", failure.0));
        let [counted] = permissions.loops.as_slice() else { panic!("{source}{permissions:?}") };
        let as_expected = match &counted.verdict {
            Verdict::Granted => granted,
            Verdict::Rests(Resting::Obligation { at, what }) => {
                let named = record.spell(at);
                !granted && *what == "a requirement of a call" && named.contains("narrow(a: a") && !named.contains("for (")
            }
            _ => false,
        };
        assert!(as_expected, "{source}{}", lines(permissions, |node| record.spell(node)).join("\n"));
    }
}

/// Proof receipts kept in memory.
#[derive(Default)]
pub(super) struct Kept {
    receipts: RefCell<HashMap<Vec<u8>, Vec<u8>>>,
    reused: RefCell<usize>,
}

impl ProofReceipts for Kept {
    fn load(&self, key: &[u8]) -> Option<Vec<u8>> {
        let receipt = self.receipts.borrow().get(key).cloned();
        *self.reused.borrow_mut() += usize::from(receipt.is_some());
        receipt
    }
    fn store(&self, key: &[u8], receipt: &[u8]) {
        self.receipts.borrow_mut().insert(key.to_vec(), receipt.to_vec());
    }
    fn missed(&self, _: bool) {}
}

impl Kept {
    /// The draft's verdict on `source` with these receipts, and how many of
    /// them it reused. No entry of the driver takes receipts under the
    /// draft's rules, so a test gives the check a store of its own.
    pub(super) fn check(&self, source: &str) -> (Result<(), CompilationFailure>, usize) {
        *self.reused.borrow_mut() = 0;
        let verdict = crate::driver::with_program_receipts(
            &[SourceInput::new("draft.wf", source.as_bytes())],
            None,
            CompilerLimits::default(),
            (RuleSet::Draft, crate::VerdictScope::BUNDLE),
            Some(self),
            |_, _| Ok(()),
        );
        (verdict, *self.reused.borrow())
    }
}

/// [MOD-8] a caller's receipt stands only for the callee's nested clause it
/// was proved with.
#[test]
fn an_edit_of_a_callee_s_nested_clause_judges_its_caller_again() {
    let receipts = Kept::default();
    let check = |bound: &str| receipts.check(&program(&[&declared("narrow", &AT_MOST.replace("3_u64", bound)), &caller("narrow", "3_u64")]));
    let (first, _) = check("3_u64");
    assert!(first.is_ok(), "{first:?}");
    let (again, reused) = check("3_u64");
    assert!(again.is_ok() && reused > 0, "{again:?}, {reused} reused");
    let (edited, _) = check("2_u64");
    let failure = edited.expect_err("3 is more than 2");
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
}
