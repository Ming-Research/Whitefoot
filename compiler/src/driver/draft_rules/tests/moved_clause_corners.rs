//! Where a clause only the draft's formation forms meets what surrounds it:
//! a write, a loop's edges, a route, an instance, a formal's caller, a
//! function the new checker does not decide, an entry former, and the values
//! and types of constants. Each verdict is read off the draft: [REL-3] says
//! where a clause is owed, [REL-4] which reads owe their definedness, [MSR-3]
//! where an entry former stands, [CONST-2] what defines a constant.

use super::expansion::Modules;
use super::{KEPT, LOOSE, MAIN, judge};
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::{CompilationFailure, CompilerLimits, RuleSet};

const TABLE: &str = "const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];\n\n";

/// The parameters that, with [`KEPT`], leave a function to the active verdict.
const HELD: &str = "loose: Loose, out: &[u64]";

#[derive(Debug)]
enum Expect {
    Accept,
    /// Rejected by one of these rules, the draft's and the active id of one.
    Reject(&'static [&'static str]),
    /// Rejected, or stopped as unsupported: the program is wrong.
    NotAccepted,
}
use Expect::{Accept, NotAccepted, Reject};

const REL6: Expect = Reject(&["REL-6"]);

fn right(verdict: &Result<(), CompilationFailure>, expected: &Expect) -> bool {
    match (verdict, expected) {
        (Ok(()), Accept) => true,
        (Err(failure), Reject(rules)) => {
            failure.rule_id().is_some_and(|rule| rules.contains(&rule))
        }
        (Err(_), NotAccepted) => true,
        _ => false,
    }
}

/// Judges each `(name, items, expected)` after `TABLE`.
#[track_caller]
fn hold(cases: Vec<(&str, String, Expect)>) {
    let mut wrong = Vec::new();
    for (name, items, expected) in cases {
        let verdict = judge(
            &format!("{TABLE}{}\n{MAIN}", items.trim_end()),
            RuleSet::Draft,
        );
        if !right(&verdict, &expected) {
            wrong.push(format!(
                "== {name}: expected {expected:?}, got {:?}",
                verdict.map_err(|failure| failure.to_string())
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Judges `items` in `pkg::main` beside `pkg::data`, whose interface is
/// `interface`.
fn beside(interface: &str, items: &str) -> Result<(), CompilationFailure> {
    let main = format!("{}\n{MAIN}", items.trim_end());
    Modules::new(
        "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n",
        &[("data/module.wfm", interface), ("main.wf", &main)],
    )
    .with(|graph, inputs| {
        crate::check_module_program_under(graph, inputs, CompilerLimits::default(), RuleSet::Draft)
    })
}

/// `probe`, which returns `unit`.
fn probe(parameters: &str, row: &str, clauses: &str, body: &str) -> String {
    unit("probe", parameters, row, clauses, body)
}

fn unit(name: &str, parameters: &str, row: &str, clauses: &str, body: &str) -> String {
    let contract = if clauses.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n{clauses}}}")
    };
    format!("fn {name}({parameters}) -> r: unit {row}{contract} {{\n{body}  return unit;\n}}\n\n")
}

/// [REL-3, STATE-3] a moved requirement is a fact at the entry, which a write
/// that may reach what it reads ends.
#[test]
fn a_moved_requirement_s_fact_ends_at_a_write_that_may_reach_it() {
    let element = |body: &str| {
        probe(
            "rows: &Array<u64, 4>, i: u64",
            "writes(rows)",
            "  requires i < 4_u64;\n  requires 1_u64 <= i;\n  requires rows^[i] == 1_u64;\n",
            &format!("{body}  invariant still: rows^[i] == 1_u64;\n"),
        )
    };
    let need = unit(
        "need",
        "rows: &Array<u64, 4>",
        "pure",
        "  requires forall low(j in 0_u64..4_u64): rows^[j] <= table[j];\n",
        "",
    );
    let range = |body: &str| {
        format!(
            "{need}{}",
            probe(
                "rows: &Array<u64, 4>",
                "writes(rows)",
                "  requires forall under(j in 0_u64..4_u64): rows^[j] <= table[j];\n",
                &format!("{body}  need(rows: rows);\n")
            )
        )
    };
    hold(vec![
        (
            "another element",
            element("  set rows^[0_u64] = 2_u64;\n"),
            Accept,
        ),
        (
            "the same element",
            element("  set rows^[i] = 2_u64;\n"),
            REL6,
        ),
        (
            "an element that may be it",
            element("  set rows^[3_u64] = 2_u64;\n"),
            REL6,
        ),
        (
            "range, a value within",
            range("  set rows^[2_u64] = 2_u64;\n"),
            Accept,
        ),
        (
            "range, a value past the constant's",
            range("  set rows^[2_u64] = 3_u64;\n"),
            REL6,
        ),
    ]);
}

/// [REL-3, STATE-5] a moved header invariant is owed at the entry and on each
/// edge back to the header, a `continue`'s included, in both loop forms.
#[test]
fn a_moved_header_invariant_is_owed_on_every_edge_to_the_header() {
    let counted = |first: u8, body: &str| {
        probe(
            "stop: Bool",
            "pure",
            "",
            &format!(
                "  let x = {first}_u64;\n  for (\n    i in 0_u64..3_u64,\n    invariant low: x <= table[1_u64]\n  ) {{\n{body}  }}\n  invariant after: x <= 5_u64;\n"
            ),
        )
    };
    let looped = |body: &str| {
        probe(
            "stop: Bool",
            "pure",
            "",
            &format!(
                "  let x = 1_u64;\n  loop (\n    invariant low: x <= table[1_u64]\n  ) {{\n    if stop {{\n      break;\n    }}\n{body}  }}\n  invariant after: x <= 5_u64;\n"
            ),
        )
    };
    let ranged = |value: u8| {
        probe(
            "rows: &Array<u64, 4>",
            "writes(rows)",
            "  requires forall start(j in 0_u64..4_u64): rows^[j] <= table[j];\n",
            &format!(
                "  for (\n    i in 0_u64..4_u64,\n    invariant forall low(j in 0_u64..4_u64): rows^[j] <= table[j]\n  ) {{\n    set rows^[i] = {value}_u64;\n  }}\n  invariant after: rows^[2_u64] <= 2_u64;\n"
            ),
        )
    };
    hold(vec![
        ("counted", counted(1, "    set x = 5_u64;\n"), Accept),
        (
            "counted, at entry",
            counted(6, "    set x = 5_u64;\n"),
            REL6,
        ),
        (
            "counted, on a continue",
            counted(
                1,
                "    if stop {\n      set x = 6_u64;\n      continue;\n    }\n    set x = 2_u64;\n",
            ),
            REL6,
        ),
        (
            "counted, before a restoring write",
            counted(1, "    set x = 6_u64;\n    set x = 2_u64;\n"),
            Accept,
        ),
        ("loop", looped("    set x = 5_u64;\n"), Accept),
        ("loop, back edge", looped("    set x = 6_u64;\n"), REL6),
        ("range", ranged(2), Accept),
        ("range, back edge", ranged(3), REL6),
    ]);
}

/// [REF-2] a reference a header's clause reads is valid at each arrival at the
/// header, so an ending in the body refuses it.
#[test]
fn a_header_clause_s_reference_is_valid_on_the_edge_back() {
    let looped = |read: &str, body: &str| {
        probe(
            "n: u64",
            "pure",
            "",
            &format!(
                "  let rows = slots_new::<u64, 4>();\n  place_back(window: &rows, value: 1_u64);\n  let at = &rows[0_u64];\n  for (\n    i in 0_u64..3_u64,\n    invariant low: {read}\n  ) {{\n{body}  }}\n"
            ),
        )
    };
    hold(vec![
        ("kept", looped("at^ <= table[1_u64]", ""), Accept),
        (
            "ended in the body",
            looped("at^ <= table[1_u64]", "    clear(window: &rows);\n"),
            NotAccepted,
        ),
        (
            "ended in the body, on the right",
            looped(
                "table[2_u64] <= table[1_u64] + at^",
                "    clear(window: &rows);\n",
            ),
            NotAccepted,
        ),
    ]);
}

/// [REL-3, REL-6] a moved postcondition is owed at each exit its route
/// selects, and its caller has it where the route's arm holds.
#[test]
fn a_moved_postcondition_is_owed_at_each_exit_its_route_selects() {
    let routed = |value: &str, bound: u8| {
        format!(
            "fn pick(given: Bool) -> r: Option<u64> pure contract {{\n  ensures when Some(value: v): v <= table[1_u64];\n}} {{\n  if given {{\n    return Some<u64>(value: {value});\n  }}\n  return None<u64>();\n}}\n\n{}",
            probe(
                "given: Bool",
                "pure",
                "",
                &format!(
                    "  match pick(given: given) {{\n    Some(value: v) => {{\n      invariant got: v <= {bound}_u64;\n    }}\n    None() => {{\n    }}\n  }}\n"
                )
            )
        )
    };
    let two = |second: u8| {
        format!(
            "fn pick(given: Bool) -> r: u64 pure contract {{\n  ensures r <= table[1_u64];\n}} {{\n  if given {{\n    return 5_u64;\n  }}\n  return {second}_u64;\n}}\n"
        )
    };
    let moved_index = |clause: &str| {
        format!(
            "fn pick(i: u64) -> r: u64 pure contract {{\n  requires i < 2_u64;\n  ensures {clause};\n}} {{\n  let was = table[i];\n  set i = 3_u64;\n  return was;\n}}\n"
        )
    };
    hold(vec![
        ("routed", routed("5_u64", 5), Accept),
        ("routed, past the bound", routed("6_u64", 5), REL6),
        ("routed, the caller asks more", routed("5_u64", 4), REL6),
        ("two exits", two(4), Accept),
        ("two exits, the second", two(6), REL6),
        ("a parameter at its value on entry", moved_index("r == table[i]"), Accept),
        ("not its changed value", moved_index("r == table[3_u64]"), REL6),
        ("a result as an unbounded subscript", "fn pick() -> r: u64 pure contract {\n  ensures table[r] <= 9_u64;\n} {\n  return 4_u64;\n}\n".to_owned(), REL6),
        ("a result as a bounded subscript", "fn pick() -> r: u64 pure contract {\n  ensures table[r] <= 9_u64;\n} {\n  return 3_u64;\n}\n".to_owned(), Accept),
    ]);
}

/// [REL-3, FN-2] a template's clause is judged with its const generic open,
/// and each instance's at its value; `==` and the orderings state nothing at a
/// float [OP-16].
#[test]
fn a_moved_clause_of_a_template_is_judged_there_and_at_each_instance() {
    let indexed = |before: &str, n: u8, i: u8| {
        format!(
            "fn need<const n: u64>(i: u64) -> r: unit pure contract {{\n{before}  requires i <= table[n];\n}} {{\n  return unit;\n}}\n\n{}",
            probe("", "pure", "", &format!("  need::<{n}>(i: {i}_u64);\n"))
        )
    };
    let bounded = "  requires n < 4_u64;\n";
    let related = |clause: &str, argument: &str| {
        format!(
            "fn need<T: copy>(a: T, b: T) -> r: unit pure contract {{\n  requires {clause};\n}} {{\n  return unit;\n}}\n\n{}",
            probe(
                "x: f64, y: f64, p: Bool, q: Bool, m: u64, n: u64",
                "pure",
                "",
                &format!("  need::<{argument});\n")
            )
        )
    };
    hold(vec![
        ("open subscript", indexed("", 1, 1), REL6),
        ("bounded subscript", indexed(bounded, 1, 5), Accept),
        ("one instance's value", indexed(bounded, 1, 6), REL6),
        ("another instance's value", indexed(bounded, 0, 6), Accept),
        ("an instance past the bound", indexed(bounded, 4, 0), REL6),
        (
            "equality at a float",
            related("a == b", "f64>(a: x, b: y"),
            Accept,
        ),
        (
            "ordering at a float",
            related("a <= b", "f64>(a: x, b: y"),
            Accept,
        ),
        (
            "equality at Bool",
            related("a == b", "Bool>(a: p, b: q"),
            REL6,
        ),
        (
            "equality at Bool of one value",
            related("a == b", "Bool>(a: p, b: p"),
            Accept,
        ),
        (
            "equality at an integer",
            related("a == b", "u64>(a: m, b: n"),
            REL6,
        ),
    ]);
}

/// [REL-3, FN-4] a call through a function formal or a member owes the
/// formal's requirements, a new form or a range clause among them, whether or
/// not anything is bound to it: a body that breaks one is never accepted.
#[test]
fn a_call_through_a_formal_owes_its_moved_requirements() {
    let formal = |clause: &str, argument: &str| {
        format!(
            "fn drive<fn build(rows: &Array<u64, 4>, n: u64) -> r: u64 pure contract {{\n  requires {clause};\n}}>(rows: &Array<u64, 4>) -> r: u64 pure {{\n  return build(rows: rows, n: {argument}_u64);\n}}\n"
        )
    };
    let member = |clause: &str, argument: &str| {
        format!(
            "interface Scan {{\n  fn run(rows: &Array<u64, 4>, n: u64) -> r: u64 pure contract {{\n    requires {clause};\n  }};\n}}\n\nfn drive<interface Scan>(rows: &Array<u64, 4>) -> r: u64 pure {{\n  return Scan::run(rows: rows, n: {argument}_u64);\n}}\n"
        )
    };
    let range = "forall low(j in 0_u64..4_u64): rows^[j] <= 9_u64";
    let mut cases = Vec::new();
    for (name, clause, argument) in [
        ("plain", "n <= 5_u64", "6"),
        ("constant's element", "n <= table[1_u64]", "6"),
        ("element of a reference", "rows^[0_u64] == 1_u64", "6"),
        ("range clause", range, "6"),
        (
            "range clause over a constant",
            "forall low(j in 0_u64..4_u64): rows^[j] <= table[j]",
            "6",
        ),
    ] {
        cases.push((name, formal(clause, argument), NotAccepted));
        cases.push((name, member(clause, argument), NotAccepted));
    }
    hold(cases);
}

/// [REL-3, FN-4] a formal's caller has no more of a postcondition than it
/// states.
#[test]
fn a_call_through_a_formal_gains_only_what_its_postcondition_states() {
    let formal = |clause: &str, asked: &str| {
        format!(
            "fn drive<fn build(n: u64) -> r: u64 pure contract {{\n  ensures {clause};\n}}>(n: u64) -> r: u64 pure {{\n  let got = build(n: n);\n  invariant low: {asked};\n  return got;\n}}\n"
        )
    };
    hold(vec![
        ("plain", formal("r <= 5_u64", "got <= 5_u64"), Accept),
        (
            "plain, more",
            formal("r <= 5_u64", "got <= 4_u64"),
            NotAccepted,
        ),
        (
            "constant, more",
            formal("r <= table[1_u64]", "got <= 4_u64"),
            NotAccepted,
        ),
    ]);
}

/// Decision `unimplemented-source-stops-as-unsupported` and [REL-3]: a false
/// clause of a new form in a function the new checker does not decide is
/// judged by nobody, so its program is never accepted.
#[test]
fn a_false_moved_clause_beside_a_limit_is_never_accepted() {
    let kept = |parameters: &str, row: &str, clauses: &str, body: &str| {
        let parameters = if parameters.is_empty() { HELD.to_owned() } else { format!("{parameters}, {HELD}") };
        let row = if row == "pure" { "writes(out)".to_owned() } else { format!("{row}, writes(out)") };
        format!("{LOOSE}{}", probe(&parameters, &row, clauses, &format!("{KEPT}{body}")))
    };
    // Without a false clause the active verdict stands, and accepts.
    let plain = kept("n: u64", "pure", "", "");
    let (verdict, made) = decisions(|| judge(&format!("{}\n{MAIN}", plain.trim_end()), RuleSet::Draft));
    assert!(verdict.is_ok(), "{plain}{verdict:?}");
    assert!(made.iter().any(|(name, decision)| name == "probe" && matches!(decision, Decision::Kept { .. })), "{made:?}");
    let low = "struct Low {\n  value: u64;\n  invariant low(v): v.value <= table[1_u64];\n}\n\n";
    let rows = "rows: &Array<u64, 4>";
    let range = "forall low(j in 0_u64..4_u64): rows^[j] <= table[j]";
    let need = unit("need", rows, "pure", &format!("  requires {range};\n"), "");
    let gives = "fn gives() -> r: u64 pure contract {\n  ensures r <= table[1_u64];\n} {\n  return 5_u64;\n}\n\n";
    hold(vec![
        (
            "local invariant",
            kept("", "pure", "", "  invariant low: 6_u64 <= table[1_u64];\n"),
            NotAccepted,
        ),
        (
            "header invariant",
            kept(
                "",
                "pure",
                "",
                "  for (\n    i in 0_u64..3_u64,\n    invariant low: 6_u64 <= table[1_u64]\n  ) {\n  }\n",
            ),
            NotAccepted,
        ),
        (
            "header range invariant",
            kept(
                rows,
                "pure",
                "",
                &format!("  for (\n    i in 0_u64..3_u64,\n    invariant {range}\n  ) {{\n  }}\n"),
            ),
            NotAccepted,
        ),
        (
            "a step",
            kept(
                "n: u64",
                "pure",
                "",
                "  invariant low: n <= 5_u64 {\n    use (n <= table[1_u64]);\n  }\n",
            ),
            NotAccepted,
        ),
        (
            "a step alone",
            kept(
                "n: u64",
                "pure",
                "",
                "  invariant low: n <= n + 1_u64 {\n    use (n <= table[1_u64]);\n  }\n",
            ),
            NotAccepted,
        ),
        (
            "postcondition",
            format!(
                "{LOOSE}fn probe({HELD}) -> r: u64 writes(out) contract {{\n  ensures r <= table[1_u64];\n}} {{\n{KEPT}  return 6_u64;\n}}\n"
            ),
            NotAccepted,
        ),
        (
            "range postcondition",
            format!(
                "{LOOSE}fn probe({HELD}) -> r: Array<u64, 4> writes(out) contract {{\n  ensures forall low(j in 0_u64..4_u64): r[j] <= table[j];\n}} {{\n{KEPT}  return array_filled::<u64, 4>(value: 3_u64);\n}}\n"
            ),
            NotAccepted,
        ),
        (
            "a callee's range requirement",
            format!("{need}{}", kept(rows, "pure", "", "  need(rows: rows);\n")),
            NotAccepted,
        ),
        (
            "a callee's postcondition",
            format!(
                "{gives}{}",
                kept(
                    "",
                    "pure",
                    "",
                    "  let got = gives();\n  invariant low: got <= 4_u64;\n"
                )
            ),
            NotAccepted,
        ),
        (
            "a construction",
            format!(
                "{LOOSE}{low}fn probe({HELD}) -> r: Low writes(out) {{\n{KEPT}  return Low(value: 6_u64);\n}}\n"
            ),
            NotAccepted,
        ),
        (
            "a field's write",
            format!(
                "{low}{}",
                kept(
                    "low: &Low",
                    "writes(low)",
                    "",
                    "  set low^.value = 6_u64;\n"
                )
            ),
            NotAccepted,
        ),
        (
            "inside a loop's body",
            kept(
                "",
                "pure",
                "",
                "  for (i in 0_u64..3_u64) {\n    if i == 1_u64 {\n      invariant low: 6_u64 <= table[1_u64];\n    }\n  }\n",
            ),
            NotAccepted,
        ),
    ]);
}

/// [MSR-3] an entry former stands only in a postcondition, on a reference
/// parameter the row writes, through a definition too.
#[test]
fn an_entry_former_stands_only_where_a_postcondition_reads_it() {
    const ENTRY: Expect = Reject(&["MSR-3", "REL-5"]);
    let written = |clauses: &str, body: &str| {
        probe(
            "n: &u64, m: &u64",
            "writes(n)",
            clauses,
            &format!("{body}  set n^ = 1_u64;\n"),
        )
    };
    let defined = "  define was = entry(n)^;\n";
    let generic = |clauses: &str| {
        format!(
            "fn idle<T: copy>(n: &u64, m: &u64, t: T) -> r: unit writes(n) contract {{\n{clauses}}} {{\n  set n^ = 1_u64;\n  return unit;\n}}\n"
        )
    };
    let member = |clauses: &str| {
        format!(
            "interface Scan {{\n  fn run(n: &u64, m: &u64) -> r: unit writes(n) contract {{\n{clauses}  }};\n}}\n"
        )
    };
    let rows = |clause: &str| {
        probe(
            "rows: &Array<u64, 4>",
            "writes(rows)",
            &format!("  {clause};\n"),
            "  set rows^[0_u64] = 0_u64;\n",
        )
    };
    hold(vec![
        (
            "postcondition's definition",
            written(
                &format!("{defined}  requires n^ <= 3_u64;\n  ensures was <= 3_u64;\n"),
                "",
            ),
            Accept,
        ),
        (
            "requirement's definition",
            written(&format!("{defined}  requires was <= 3_u64;\n"), ""),
            ENTRY,
        ),
        (
            "requirement's definition beside a postcondition",
            written(
                &format!("{defined}  requires was <= 3_u64;\n  ensures was <= 3_u64;\n"),
                "",
            ),
            ENTRY,
        ),
        (
            "requirement",
            written("  requires entry(n)^ <= 3_u64;\n", ""),
            ENTRY,
        ),
        (
            "requirement beside a constant",
            written("  requires entry(n)^ <= table[1_u64];\n", ""),
            ENTRY,
        ),
        (
            "range requirement",
            rows("requires forall low(j in 0_u64..4_u64): entry(rows)^[j] <= table[j]"),
            ENTRY,
        ),
        (
            "range postcondition",
            rows("ensures forall low(j in 1_u64..4_u64): rows^[j] == entry(rows)^[j]"),
            Accept,
        ),
        (
            "local invariant",
            written(
                "",
                "  invariant low: entry(n)^ <= table[1_u64] + entry(n)^;\n",
            ),
            ENTRY,
        ),
        (
            "header invariant",
            written(
                "",
                "  for (\n    i in 0_u64..3_u64,\n    invariant low: entry(n)^ <= table[1_u64] + entry(n)^\n  ) {\n  }\n",
            ),
            ENTRY,
        ),
        (
            "step",
            written(
                "",
                "  invariant low: n^ <= n^ + 1_u64 {\n    use (entry(n)^ <= table[1_u64]);\n  }\n",
            ),
            ENTRY,
        ),
        (
            "an unwritten parameter",
            written("  ensures entry(m)^ <= table[1_u64] + m^;\n", ""),
            ENTRY,
        ),
        (
            "an unwritten parameter's definition",
            written(
                "  define was = entry(m)^;\n  ensures was <= table[1_u64] + m^;\n",
                "",
            ),
            ENTRY,
        ),
        ("a body", written("", "  let was = entry(n)^;\n"), ENTRY),
        (
            "an unused template's requirement",
            generic("  requires entry(n)^ <= 3_u64;\n"),
            ENTRY,
        ),
        (
            "an unused template's postcondition",
            generic("  ensures entry(m)^ <= 3_u64;\n"),
            ENTRY,
        ),
        (
            "a member's requirement",
            member("    requires entry(n)^ <= 3_u64;\n"),
            ENTRY,
        ),
        (
            "a member's postcondition of an unwritten one",
            member("    ensures entry(m)^ <= table[1_u64] + m^;\n"),
            ENTRY,
        ),
        (
            "a member's postcondition",
            member("    ensures n^ <= table[1_u64] + entry(n)^;\n"),
            Accept,
        ),
    ]);
}

/// [MOD-5] the places beside the engineer's: a postcondition, header clauses,
/// a step, a range's end and guard, an operation's operand, a field below a
/// definition's name, a member's postcondition and a type invariant.
#[test]
fn a_moved_clause_reads_no_private_field_in_the_other_places() {
    let interface = "public struct Pair {\n  public left: u64;\n  right: u64;\n}\n\npublic enum Slot {\n  Full(value: Pair);\n  Empty();\n}\n";
    let head = "alias Pair = pkg::data::Pair;\n\n";
    let clause = |clauses: String| probe("p: Pair, rows: &Array<u64, 4>", "pure", &clauses, "");
    let body = |body: String| probe("p: Pair, rows: &Array<u64, 4>", "pure", "", &body);
    let mut wrong = Vec::new();
    for (field, expected) in [("right", Reject(&["MOD-5"])), ("left", Accept)] {
        for (name, items) in [
            ("postcondition", clause(format!("  ensures p.{field} <= table[1_u64] + p.{field};\n"))),
            ("header invariant", body(format!("  for (\n    i in 0_u64..3_u64,\n    invariant low: p.{field} <= table[1_u64] + p.{field}\n  ) {{\n  }}\n"))),
            ("header range invariant", body(format!("  for (\n    i in 0_u64..3_u64,\n    invariant forall low(j in 0_u64..4_u64): p.{field} <= table[j] + p.{field}\n  ) {{\n  }}\n"))),
            ("range end", clause(format!("  requires p.{field} <= 4_u64;\n  requires forall low(j in 0_u64..p.{field}): rows^[j] <= table[j];\n").replace("  requires p.right <= 4_u64;\n", ""))),
            ("range guard", clause(format!("  requires forall low(j in 0_u64..4_u64) when p.{field} <= table[j]: rows^[j] <= 1_u64;\n"))),
            ("operand", clause(format!("  requires iand(p.{field}, 1_u64) <= table[1_u64];\n"))),
            ("subscript", clause(format!("  requires p.{field} <= 3_u64;\n  requires table[p.{field}] <= 9_u64;\n").replace("  requires p.right <= 3_u64;\n", ""))),
            ("below a definition", clause(format!("  define q = p;\n  requires q.{field} <= table[1_u64];\n"))),
            ("member's postcondition", format!("interface Scan {{\n  fn run(p: Pair) -> r: u64 pure contract {{\n    ensures p.{field} <= table[1_u64] + r + p.{field};\n  }};\n}}\n")),
            ("type invariant", format!("struct Own {{\n  p: Pair;\n  invariant low(v): v.p.{field} <= table[1_u64];\n}}\n")),
            ("range type invariant", format!("struct Own {{\n  p: Pair;\n  invariant(v): forall low(j in 0_u64..4_u64): v^.p.{field} <= table[j];\n}}\n")),
        ] {
            let verdict = beside(interface, &format!("{head}{TABLE}{items}"));
            if !right(&verdict, &expected) {
                wrong.push(format!("== {name}: {field}: {:?}", verdict.map_err(|failure| failure.to_string())));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [OWN-17, REF-2] a moved binding and an ended reference below a subscript,
/// in an operation's operand, in a range clause and in a header.
#[test]
fn a_moved_clause_reads_no_dead_value_below_a_subscript_or_an_operation() {
    const DEAD: Expect = Reject(&["OWN-1", "OWN-17"]);
    const ENDED: Expect = Reject(&["REF-2"]);
    let moved = |statement: &str| {
        probe(
            "b: Box<u64>",
            "pure",
            "  requires b.inner <= 3_u64;\n",
            &format!("  let c = move b;\n{statement}"),
        )
    };
    let ended = |statement: &str| {
        probe(
            "n: u64",
            "pure",
            "",
            &format!(
                "  let rows = slots_new::<u64, 4>();\n  place_back(window: &rows, value: 1_u64);\n  let at = &rows[0_u64];\n  clear(window: &rows);\n{statement}"
            ),
        )
    };
    let header = |clause: &str| {
        format!("  for (\n    i in 0_u64..3_u64,\n    invariant {clause}\n  ) {{\n  }}\n")
    };
    hold(vec![
        (
            "dead subscript",
            moved("  invariant low: table[b.inner] <= 9_u64;\n"),
            DEAD,
        ),
        (
            "dead operand",
            moved("  invariant low: iand(b.inner, 1_u64) <= table[1_u64];\n"),
            DEAD,
        ),
        (
            "dead in a header",
            moved(&header("low: b.inner <= table[1_u64]")),
            DEAD,
        ),
        (
            "dead in a header's conclusion",
            moved(&header(
                "forall low(j in 0_u64..4_u64): b.inner <= table[j] + 9_u64",
            )),
            DEAD,
        ),
        (
            "dead in a header's end",
            moved(&header(
                "forall low(j in 0_u64..b.inner): 0_u64 <= table[j]",
            )),
            DEAD,
        ),
        (
            "ended subscript",
            ended("  invariant low: table[at^] <= 9_u64;\n"),
            ENDED,
        ),
        (
            "ended operand",
            ended("  invariant low: iand(at^, 1_u64) <= table[1_u64];\n"),
            ENDED,
        ),
        (
            "ended in a header",
            ended(&header("low: at^ <= table[1_u64]")),
            ENDED,
        ),
        (
            "ended in a header's end",
            ended(&header("forall low(j in 0_u64..at^): 0_u64 <= table[j]")),
            ENDED,
        ),
        (
            "ended in a header's conclusion",
            ended(&header("forall low(j in 0_u64..4_u64): at^ <= table[j] + 9_u64")),
            ENDED,
        ),
        (
            "ended in a header's guard",
            ended(&header(
                "forall low(j in 0_u64..4_u64) when at^ == table[j]: 0_u64 <= table[j]",
            )),
            ENDED,
        ),
    ]);
}

/// [REL-2, REL-4, STATE-2] a constant's payload, a constant's element as the
/// subscript of another, rows of rows, and constants of other types.
#[test]
fn a_relation_reads_each_part_of_a_constant() {
    let calls = |constants: &str, clause: &str, n: &str| {
        format!(
            "{constants}\n{}{}",
            unit(
                "need",
                "n: u64",
                "pure",
                &format!("  requires {clause};\n"),
                ""
            ),
            probe("", "pure", "", &format!("  need(n: {n}_u64);\n"))
        )
    };
    let some = "const most: Option<u64> = Some<u64>(value: 4_u64);\n";
    let none = "const most: Option<u64> = None<u64>();\n";
    let mixed = "const slots: Array<Option<u64>, 2> =[Some<u64>(value: 4_u64), None<u64>()];\n";
    let order = |last: u8| format!("const order: Array<u64, 3> =[2_u64, 1_u64, {last}_u64];\n");
    let grid = "const grid: Array<Array<u64, 2>, 2> =[[1_u64, 2_u64],[3_u64, 4_u64]];\n";
    let signed = "const least: Array<i32, 2> =[-3_i32, 4_i32];\n";
    let chosen = |last: u8| {
        format!(
            "{}\n{}",
            order(last),
            probe(
                "i: u64",
                "pure",
                "  requires i < 3_u64;\n  requires table[order[i]] <= 9_u64;\n",
                ""
            )
        )
    };
    hold(vec![
        (
            "a payload",
            calls(some, "n <= most.Some.value", "4"),
            Accept,
        ),
        (
            "past a payload",
            calls(some, "n <= most.Some.value", "5"),
            REL6,
        ),
        (
            "a payload the constant has not",
            calls(none, "n <= most.Some.value", "0"),
            REL6,
        ),
        (
            "an element's payload",
            calls(mixed, "n <= slots[0_u64].Some.value", "4"),
            Accept,
        ),
        (
            "an element without the payload",
            calls(mixed, "n <= slots[1_u64].Some.value", "0"),
            REL6,
        ),
        ("a constant's element as a subscript", chosen(3), Accept),
        ("a constant's element past the end", chosen(4), REL6),
        (
            "a row's element",
            calls(grid, "n <= grid[1_u64][0_u64]", "3"),
            Accept,
        ),
        (
            "past a row's element",
            calls(grid, "n <= grid[1_u64][0_u64]", "4"),
            REL6,
        ),
        (
            "past a row's end",
            calls(grid, "n <= grid[1_u64][2_u64]", "0"),
            REL6,
        ),
        (
            "a negative element",
            format!(
                "{signed}\n{}",
                probe(
                    "x: i32",
                    "pure",
                    "  requires x <= least[0_u64];\n",
                    "  invariant low: x <= -3_i32;\n"
                )
            ),
            Accept,
        ),
        (
            "a negative element, less",
            format!(
                "{signed}\n{}",
                probe(
                    "x: i32",
                    "pure",
                    "  requires x <= least[0_u64];\n",
                    "  invariant low: x <= -4_i32;\n"
                )
            ),
            REL6,
        ),
    ]);
}

/// [MOD-3, MOD-4, REL-2] another module's constant is read through an alias.
#[test]
fn a_relation_reads_another_module_s_constant() {
    let interface = "public const limits: Array<u64, 2> =[3_u64, 8_u64];\n";
    for (n, accepted) in [(8, true), (9, false)] {
        let items = format!(
            "alias limits = pkg::data::limits;\n\n{}{}",
            unit(
                "need",
                "n: u64",
                "pure",
                "  requires n <= limits[1_u64];\n",
                ""
            ),
            probe("", "pure", "", &format!("  need(n: {n}_u64);\n"))
        );
        let verdict = beside(interface, &items);
        let expected = if accepted { Accept } else { REL6 };
        assert!(
            right(&verdict, &expected),
            "{n}: {:?}",
            verdict.map_err(|failure| failure.to_string())
        );
    }
}

/// [INV-2, REL-3] each construction a constant's value writes owes its
/// struct's invariants, below a payload, an element and a field too, and over
/// signed values, enum parts and a const generic. An operation a relation
/// applies is no step and publishes no result fact [STATE-2], so its value is
/// known only as the one value of equal operands [OP-17].
#[test]
fn a_constant_owes_invariants_wherever_its_value_constructs() {
    let low = "struct Low {\n  value: u64;\n  invariant low(v): v.value <= table[1_u64];\n}\n\n";
    let signed = "struct Span {\n  from: i32;\n  to: i32;\n  invariant ordered(s): s.from + 2_i32 <= s.to;\n}\n\n";
    let sized =
        "struct Upto<const n: u64> {\n  value: u64;\n  invariant low(v): v.value < n;\n}\n\n";
    let same = "enum Level {\n  Low();\n  High(by: u8);\n}\n\nstruct Twice {\n  one: Level;\n  two: Level;\n  invariant same(v): v.one == v.two;\n}\n\n";
    let capped = "struct Capped {\n  cells: Array<i32, 3>;\n  invariant(s): forall cap(a in 0_u64..3_u64): s^.cells[a] <= 4_i32;\n}\n\n";
    let masked = "struct Masked {\n  one: u64;\n  two: u64;\n  invariant same(v): iand(v.one, 12_u64) == iand(v.two, 12_u64);\n}\n\n";
    let named = "const six: u64 = 6_u64;\n\n";
    let of = |items: &str, ty: &str, value: &str| {
        let gap = if value.starts_with('[') { "" } else { " " };
        format!("{items}const it: {ty} ={gap}{value};\n")
    };
    hold(vec![
        (
            "payload",
            of(low, "Option<Low>", "Some<Low>(value: Low(value: 5_u64))"),
            Accept,
        ),
        (
            "payload fails",
            of(low, "Option<Low>", "Some<Low>(value: Low(value: 6_u64))"),
            REL6,
        ),
        (
            "payload of an element fails",
            of(
                low,
                "Array<Option<Low>, 2>",
                "[None<Low>(), Some<Low>(value: Low(value: 6_u64))]",
            ),
            REL6,
        ),
        (
            "no construction",
            of(low, "Array<Option<Low>, 2>", "[None<Low>(), None<Low>()]"),
            Accept,
        ),
        (
            "a named constant's value",
            of(&format!("{low}{named}"), "Low", "Low(value: six)"),
            REL6,
        ),
        (
            "signed",
            of(signed, "Span", "Span(from: -3_i32, to: -1_i32)"),
            Accept,
        ),
        (
            "signed fails",
            of(signed, "Span", "Span(from: -3_i32, to: -2_i32)"),
            REL6,
        ),
        (
            "const generic",
            of(sized, "Upto<4>", "Upto<4>(value: 3_u64)"),
            Accept,
        ),
        (
            "const generic fails",
            of(sized, "Upto<4>", "Upto<4>(value: 4_u64)"),
            REL6,
        ),
        (
            "enum parts",
            of(
                same,
                "Twice",
                "Twice(one: Level::High(by: 3_u8), two: Level::High(by: 3_u8))",
            ),
            Accept,
        ),
        (
            "enum parts, another payload",
            of(
                same,
                "Twice",
                "Twice(one: Level::High(by: 3_u8), two: Level::High(by: 4_u8))",
            ),
            REL6,
        ),
        (
            "enum parts, another variant",
            of(
                same,
                "Twice",
                "Twice(one: Level::Low(), two: Level::High(by: 4_u8))",
            ),
            REL6,
        ),
        (
            "every element",
            of(capped, "Capped", "Capped(cells:[-5_i32, 4_i32, 0_i32])"),
            Accept,
        ),
        (
            "one element fails",
            of(capped, "Capped", "Capped(cells:[-5_i32, 5_i32, 0_i32])"),
            REL6,
        ),
        (
            "an operation at equal operands",
            of(masked, "Masked", "Masked(one: 8_u64, two: 8_u64)"),
            Accept,
        ),
        (
            "an operation at other operands",
            of(masked, "Masked", "Masked(one: 8_u64, two: 4_u64)"),
            REL6,
        ),
    ]);
}

/// [INV-2, MOD-6] a constant an interface declares owes its struct's
/// invariant, though no module reads it.
#[test]
fn an_interface_s_constant_owes_its_invariant() {
    for (value, expected) in [(5, Accept), (6, REL6)] {
        let interface = format!(
            "{}public struct Low {{\n  public readonly value: u64;\n  invariant low(v): v.value <= table[1_u64];\n}}\n\npublic const it: Low = Low(value: {value}_u64);\n",
            TABLE.replace("const table", "public const table")
        );
        let verdict = beside(&interface, "const spare: u64 = 1_u64;\n");
        assert!(
            right(&verdict, &expected),
            "{value}: {:?}",
            verdict.map_err(|failure| failure.to_string())
        );
    }
}

/// [CONST-2, TYPE-12, GRAM-8] what defines a constant of an enum.
#[test]
fn an_enum_constant_is_the_construction_of_its_own_instance() {
    const VALUE: Expect = Reject(&["CONST-2"]);
    const FIELDS: Expect = Reject(&["GRAM-8"]);
    let of = |ty: &str, value: &str| {
        let gap = if value.starts_with('[') { "" } else { " " };
        format!(
            "enum Level {{\n  Low();\n  High(by: u8, to: u16);\n}}\n\nenum Other {{\n  Bare();\n}}\n\nconst eight: u8 = 8_u8;\n\nconst flag: Bool = True();\n\nstruct Holds {{\n  on: Bool;\n}}\n\nconst it: {ty} ={gap}{value};\n"
        )
    };
    hold(vec![
        (
            "a variant",
            of("Level", "Level::High(by: 1_u8, to: 2_u16)"),
            Accept,
        ),
        (
            "a named payload",
            of("Level", "Level::High(by: eight, to: 2_u16)"),
            Accept,
        ),
        (
            "nested",
            of(
                "Option<Option<Level>>",
                "Some<Option<Level>>(value: Some<Level>(value: Level::Low()))",
            ),
            Accept,
        ),
        (
            "a result",
            of("Result<u8, Overflow>", "Ok<u8, Overflow>(value: 1_u8)"),
            Accept,
        ),
        (
            "another enum's variant",
            of("Level", "Other::Bare()"),
            VALUE,
        ),
        ("another instance", of("Option<u8>", "None<u16>()"), VALUE),
        (
            "a truth value of another enum",
            of("Level", "True()"),
            VALUE,
        ),
        (
            "a variant for a truth value",
            of("Bool", "Other::Bare()"),
            VALUE,
        ),
        ("a literal", of("Bool", "1_u8"), VALUE),
        ("a literal for an enum", of("Level", "1_u8"), VALUE),
        (
            "a struct for an enum",
            of("Level", "Holds(on: True())"),
            VALUE,
        ),
        ("an enum for a struct", of("Holds", "Level::Low()"), VALUE),
        (
            "a payload of another type",
            of("Level", "Level::High(by: 1_u16, to: 2_u16)"),
            VALUE,
        ),
        ("a list", of("Bool", "[True()]"), VALUE),
        (
            "a field left out",
            of("Level", "Level::High(by: 1_u8)"),
            FIELDS,
        ),
        (
            "fields out of order",
            of("Level", "Level::High(to: 2_u16, by: 1_u8)"),
            FIELDS,
        ),
        (
            "an enum constant's name",
            of("Holds", "Holds(on: flag)"),
            VALUE,
        ),
        (
            "a cell in the other variant",
            of("Option<Box<u8>>", "None<Box<u8>>()"),
            VALUE,
        ),
        (
            "a window below",
            of(
                "Option<Option<Slots<u8, 2>>>",
                "None<Option<Slots<u8, 2>>>()",
            ),
            VALUE,
        ),
    ]);
}

/// [REF-4, TYPE-12] the reference origins that give no range kind and those
/// that do.
#[test]
fn a_range_step_s_rule_follows_its_base_s_reference_origin() {
    let of = |parameter: &str, read: &str| {
        probe(
            parameter,
            "pure",
            &format!("  requires {read}.len == 1_u64;\n"),
            "",
        )
    };
    const NONE: Expect = Reject(&["REF-4"]);
    const RUN: Expect = Reject(&["REL-5"]);
    hold(vec![
        (
            "an integer's reference",
            of("a: &u64", "a^[0_u64..1_u64]"),
            NONE,
        ),
        ("an enum", of("a: Option<u8>", "a[0_u64..1_u64]"), NONE),
        ("a truth value", of("a: Bool", "a[0_u64..1_u64]"), NONE),
        ("a cell", of("a: Box<u64>", "a[0_u64..1_u64]"), NONE),
        (
            "a cell's content",
            of("a: Box<u64>", "a.inner[0_u64..1_u64]"),
            NONE,
        ),
        (
            "a constant",
            of("a: u64", "table[1_u64][0_u64..1_u64]"),
            NONE,
        ),
        ("a constant's run", of("a: u64", "table[0_u64..1_u64]"), RUN),
        ("a window", of("a: Slots<u8, 4>", "a[0_u64..1_u64]"), RUN),
        ("a run reference", of("a: &[u8]", "a^[0_u64..1_u64]"), RUN),
    ]);
}
