//! [OP-10, REF-2, WIN-2] what the call of a user function, or a call through a function parameter,
//! leaves of the references into a window whose last or filled part its row writes: a reference
//! stays valid exactly where the state the call leaves proves the bound it was formed under and no
//! other invalidation ends it. The conformance cases call such a function by name and read a
//! reference to an element or a range of the window itself. These programs reach the call through a
//! function parameter, read below an element the call may have replaced, and move the proof of the
//! bound to a later point.

use crate::{CompilerLimits, SourceInput};

const DECLARATIONS: &str = "struct Cell {
  value: u64;
}

fn replace_last(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len), writes(window.next) contract {
  requires window^.len > 0_u64;
  ensures window^.len == entry(window)^.len;
  ensures window^.cap == entry(window)^.cap;
} {
  let old = take_back(window: window);
  place_back(window: window, value: 7_u64);
  return unit;
}

fn replace_untold(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len), writes(window.next) contract {
  requires window^.len > 0_u64;
  ensures window^.cap == entry(window)^.cap;
} {
  let old = take_back(window: window);
  place_back(window: window, value: 7_u64);
  return unit;
}

fn remove_first(window: &Slots<u64, 8>) -> result: unit writes(window.filled), writes(window.len) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
} {
  let old = remove_at(window: window, index: 0_u64);
  return unit;
}

fn replace_row(window: &Slots<Slots<u64, 4>, 8>) -> result: unit writes(window.last), writes(window.len), writes(window.next) contract {
  requires window^.len > 0_u64;
  ensures window^.len == entry(window)^.len;
  ensures window^.cap == entry(window)^.cap;
} {
  let old = take_back(window: window);
  let fresh = slots_new::<u64, 4>();
  place_back(window: window, value: move fresh);
  return unit;
}

fn replace_cell(window: &Slots<Cell, 8>) -> result: unit writes(window.last), writes(window.len), writes(window.next) contract {
  requires window^.len > 0_u64;
  ensures window^.len == entry(window)^.len;
  ensures window^.cap == entry(window)^.cap;
} {
  let old = take_back(window: window);
  let fresh = Cell(value: 7_u64);
  place_back(window: window, value: fresh);
  return unit;
}
";

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Judges every program and reports all wrong verdicts at once. `keeps` is whether the reference is still valid where it is read.
fn judge(cases: &[(&str, bool, String)]) {
    let mut wrong = Vec::new();
    for (name, keeps, program) in cases {
        let source = format!("{DECLARATIONS}\n{program}{MAIN}");
        let outcome = crate::check(
            &[SourceInput::new("window_rows.wf", source.as_bytes())],
            CompilerLimits::default(),
        );
        let right = match &outcome {
            Ok(()) => *keeps,
            Err(failure) => !keeps && failure.rule_id() == Some("REF-2"),
        };
        if !right {
            let got =
                outcome.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned());
            let want = if *keeps { "accepted" } else { "REF-2" };
            wrong.push(format!("{name}: want {want}, got {got}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [OP-10, FN-4] a call through a function parameter is judged by the
/// parameter's own row and postconditions, whatever its actual promises.
#[test]
fn a_call_through_a_function_parameter_keeps_only_proved_window_references() {
    let source = |row: &str, ensures: &str, least: u64, actual: &str| {
        format!(
            "fn apply<fn act(items: &Slots<u64, 8>) -> result: unit {row} contract {{
  requires items^.len > 0_u64;
{ensures}}}>(window: &Slots<u64, 8>) -> result: u64 writes(window) contract {{
  requires window^.len >= {least}_u64;
}} {{
  let first = &window^[0_u64];
  act(items: window);
  return first^;
}}

fn probe(window: &Slots<u64, 8>) -> result: u64 writes(window) contract {{
  requires window^.len >= {least}_u64;
}} {{
  let seen = apply::<fn {actual}>(window: window);
  return seen;
}}
"
        )
    };
    let last = "writes(items.last), writes(items.len), writes(items.next)";
    let same =
        "  ensures items^.len == entry(items)^.len;\n  ensures items^.cap == entry(items)^.cap;\n";
    let capacity = "  ensures items^.cap == entry(items)^.cap;\n";
    let shorter = "  ensures items^.len + 1_u64 == entry(items)^.len;\n";
    judge(&[
        (
            "last, length kept",
            true,
            source(last, same, 1, "replace_last"),
        ),
        (
            "last, length untold",
            false,
            source(last, capacity, 1, "replace_last"),
        ),
        (
            "filled, one left",
            true,
            source(
                "writes(items.filled), writes(items.len)",
                shorter,
                2,
                "remove_first",
            ),
        ),
        (
            "filled, maybe none left",
            false,
            source(
                "writes(items.filled), writes(items.len)",
                shorter,
                1,
                "remove_first",
            ),
        ),
        (
            "filled, length untold",
            false,
            source(
                "writes(items.filled), writes(items.len)",
                "",
                2,
                "remove_first",
            ),
        ),
    ]);
}

/// [OP-10, WIN-2] a removal inside a function keeps the references whose bound
/// the shorter length still proves, and ends the one at the length it leaves.
#[test]
fn a_functions_removal_keeps_the_references_below_the_length_it_leaves() {
    let source = |least: u64, formed: &str, read: &str| {
        format!(
            "fn probe(window: &Slots<u64, 8>) -> result: u64 writes(window) contract {{
  requires window^.len >= {least}_u64;
}} {{
  let chosen = {formed};
  remove_first(window: window);
  return {read};
}}
"
        )
    };
    judge(&[
        (
            "element below",
            true,
            source(3, "&window^[1_u64]", "chosen^"),
        ),
        (
            "element at the new length",
            false,
            source(2, "&window^[1_u64]", "chosen^"),
        ),
        (
            "range below",
            true,
            source(3, "&window^[0_u64..2_u64]", "chosen^[1_u64]"),
        ),
        (
            "range past the new length",
            false,
            source(2, "&window^[0_u64..2_u64]", "chosen^[1_u64]"),
        ),
    ]);
}

/// [OP-10, REF-2] a proved bound does not save a reference below an element
/// the call may have replaced: the row's write of the last part is a write of a
/// proper prefix of its path. The element's own reference stays, and so does a
/// reference below another window.
#[test]
fn a_proved_bound_saves_no_reference_below_a_replaced_element() {
    let rows = |formed: &str, call: &str, read: &str| {
        format!(
            "fn probe(rows: &Slots<Slots<u64, 4>, 8>) -> result: u64 writes(rows) contract {{
  requires rows^.len >= 2_u64;
  requires rows^[0_u64].len >= 1_u64;
}} {{
  let chosen = {formed};
  {call};
  return {read};
}}
"
        )
    };
    let cells = |formed: &str, read: &str| {
        format!(
            "fn probe(cells: &Slots<Cell, 8>) -> result: u64 writes(cells) contract {{
  requires cells^.len >= 2_u64;
}} {{
  let chosen = {formed};
  replace_cell(window: cells);
  return {read};
}}
"
        )
    };
    let replaced = "replace_row(window: rows)";
    judge(&[
        (
            "an element's element",
            false,
            rows("&rows^[0_u64][0_u64]", replaced, "chosen^"),
        ),
        (
            "a range of an element",
            false,
            rows("&rows^[0_u64][0_u64..1_u64]", replaced, "chosen^.len"),
        ),
        (
            "the element",
            true,
            rows("&rows^[0_u64]", replaced, "chosen^.len"),
        ),
        (
            "an element's field",
            false,
            cells("&cells^[0_u64].value", "chosen^"),
        ),
        (
            "the struct element",
            true,
            cells("&cells^[0_u64]", "chosen^.value"),
        ),
    ]);
}

/// [OP-10, DER-1] the bound is asked for in the state each call leaves. A
/// guard after it, a later call that states the length, or a branch that made
/// no call restores nothing.
#[test]
fn a_window_bound_proved_later_restores_no_reference() {
    let source = |body: &str| {
        format!(
            "fn probe(window: &Slots<u64, 8>, go: Bool) -> result: u64 writes(window) contract {{
  requires window^.len >= 1_u64;
}} {{
  let first = &window^[0_u64];
{body}}}
"
        )
    };
    judge(&[
        (
            "a guard after the call",
            false,
            source(
                "  replace_untold(window: window);\n  if 0_u64 < window^.len {\n    return first^;\n  }\n  return 0_u64;\n",
            ),
        ),
        (
            "the control: formed again under the guard",
            true,
            source(
                "  replace_untold(window: window);\n  if 0_u64 < window^.len {\n    set first = &window^[0_u64];\n    return first^;\n  }\n  return 0_u64;\n",
            ),
        ),
        (
            "a second call that states the length",
            false,
            source(
                "  replace_untold(window: window);\n  if 0_u64 < window^.len {\n    replace_last(window: window);\n    return first^;\n  }\n  return 0_u64;\n",
            ),
        ),
        (
            "the control: two calls that state the length",
            true,
            source(
                "  replace_last(window: window);\n  replace_last(window: window);\n  return first^;\n",
            ),
        ),
        (
            "one branch",
            false,
            source(
                "  if go {\n    replace_untold(window: window);\n  }\n  if 0_u64 < window^.len {\n    return first^;\n  }\n  return 0_u64;\n",
            ),
        ),
        (
            "the control: a branch that states the length",
            true,
            source("  if go {\n    replace_last(window: window);\n  }\n  return first^;\n"),
        ),
    ]);
}
