//! [EFF-1] a row that names a part or a page of a window also names
//! the window's length, and a write entry names no other measure. No
//! operation reaches a part or a page, or writes another measure by name,
//! without what such a row leaves out, so a row without it declares an effect
//! that no function can have.

use super::{judge, rejected};

const TYPES: &str = "struct Held {\n  items: Slots<u64, 4>;\n  other: u64;\n}\n\nstruct Outer {\n  kept: Slots<Held, 2>;\n}\n\nstruct Named {\n  next: u64;\n  cap: u64;\n}\n\n";
const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// A function parameter `f` over `w` of the type `ty` whose row is `row`.
fn formal(ty: &str, row: &str) -> String {
    format!(
        "{TYPES}fn run<fn f(w: {ty}, k: u64) -> result: unit {row}>(x: u64) -> result: u64 pure {{\n  return x;\n}}\n{MAIN}"
    )
}

/// The rows the specification refuses, each with the entry it cites.
const REFUSED: [(&str, &str, &str); 23] = [
    ("&Slots<u64, 4>", "writes(w.filled)", "writes(w.filled)"),
    ("&Slots<u64, 4>", "writes(w.last)", "writes(w.last)"),
    ("&Slots<u64, 4>", "writes(w.next)", "writes(w.next)"),
    ("&Slots<u64, 4>", "writes(w.free)", "writes(w.free)"),
    ("&Slots<u64, 4>", "reads(w.last)", "reads(w.last)"),
    (
        "&Ring<u64, 4>",
        "reads(w.cap), writes(w.next)",
        "writes(w.next)",
    ),
    (
        "&Slots<Held, 4>",
        "reads(w.last.other)",
        "reads(w.last.other)",
    ),
    ("&Paged<u64>", "writes(w.pages[k])", "writes(w.pages[k])"),
    (
        "&Paged<u64>",
        "reads(w.pages[k].len)",
        "reads(w.pages[k].len)",
    ),
    (
        "&Outer",
        "writes(w.kept.last.items.last), writes(w.kept.len)",
        "writes(w.kept.last.items.last)",
    ),
    (
        "&Outer",
        "writes(w.kept.last.items.last), writes(w.kept.last.items.len)",
        "writes(w.kept.last.items.last)",
    ),
    ("&Slots<u64, 4>", "writes(w.cap)", "writes(w.cap)"),
    ("&Ring<u64, 4>", "writes(w.head)", "writes(w.head)"),
    (
        "&Ring<u64, 4>",
        "writes(w.head), writes(w.len)",
        "writes(w.head)",
    ),
    ("&Array<u64, 4>", "writes(w.len)", "writes(w.len)"),
    (
        "&Box<Segments<u64>>",
        "writes(w.inner.len)",
        "writes(w.inner.len)",
    ),
    ("&[u64]", "writes(w.len)", "writes(w.len)"),
    ("&KeySet", "writes(w.len)", "writes(w.len)"),
    ("&KeySet", "writes(w.bytes)", "writes(w.bytes)"),
    ("&Paged<u64>", "writes(w.pages.len)", "writes(w.pages.len)"),
    (
        "&Paged<u64>",
        "writes(w.len), writes(w.pages[k].len)",
        "writes(w.pages[k].len)",
    ),
    (
        "&Box<Segments<u64>>",
        "writes(w.inner[k].len)",
        "writes(w.inner[k].len)",
    ),
    (
        "&Paged<u64>",
        "writes(w.next), writes(w.pages.len)",
        "writes(w.pages.len)",
    ),
];

/// Rows that name the length, or a place above the part, and rows whose
/// fields only share a part's or a measure's spelling.
const ADMITTED: [(&str, &str); 13] = [
    ("&Slots<u64, 4>", "writes(w.filled), writes(w.len)"),
    ("&Slots<u64, 4>", "reads(w.len), writes(w.filled)"),
    ("&Slots<u64, 4>", "reads(w), writes(w.last)"),
    ("&Slots<u64, 4>", "writes(w)"),
    ("&Slots<u64, 4>", "writes(w.len)"),
    ("&Slots<u64, 4>", "reads(w.cap)"),
    ("&Ring<u64, 4>", "reads(w.head)"),
    ("&Paged<u64>", "reads(w.len), writes(w.pages[k])"),
    ("&Paged<u64>", "reads(w.pages.len), writes(w.pages[k])"),
    (
        "&Outer",
        "writes(w.kept.last.items.last), writes(w.kept.last.items.len), writes(w.kept.len)",
    ),
    ("&Outer", "reads(w.kept), writes(w.kept.last.items.last)"),
    ("&Named", "writes(w.cap), writes(w.next)"),
    ("&Array<u64, 4>", "reads(w.len)"),
];

#[test]
fn a_row_with_an_effect_no_function_has_is_refused() {
    let mut wrong = Vec::new();
    for (ty, row, entry) in REFUSED {
        let source = formal(ty, row);
        if judge(&source).is_ok() {
            wrong.push(format!("{row} over {ty} is accepted"));
            continue;
        }
        let (failure, cited) = rejected(&source);
        if (failure.rule_id(), cited) != (Some("EFF-1"), entry) {
            wrong.push(format!("{row} over {ty} cites {cited}: {failure}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

#[test]
fn a_row_that_names_the_length_is_admitted() {
    let mut wrong = Vec::new();
    for (ty, row) in ADMITTED {
        if let Err(failure) = judge(&formal(ty, row)) {
            wrong.push(format!("{row} over {ty} under {failure}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// One window passed as both arguments of `both`, whose function parameter's
/// row is `row` and whose own row is `own`.
fn one_window_twice(row: &str, own: &str) -> String {
    format!(
        "fn idle(w: &Slots<u64, 4>) -> result: unit pure {{\n  return unit;\n}}\n\nfn both<fn visit(w: &Slots<u64, 4>) -> result: unit {row}>(a: &Slots<u64, 4>, b: &Slots<u64, 4>) -> result: unit {own} contract {{\n  requires b^.len < b^.cap;\n}} {{\n  place_back(window: b, value: 7_u64);\n  visit(w: a);\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  let s = slots_new::<u64, 4>();\n  place_back(window: &s, value: 2_u64);\n  both::<fn idle>(a: &s, b: &s);\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
}

/// With the length named, the call that passes one window twice is refused,
/// for the two arguments' rows overlap [EFF-5].
#[test]
fn a_window_passed_twice_is_refused_where_the_row_names_the_length() {
    let source = one_window_twice(
        "writes(w.filled), writes(w.len)",
        "writes(a.filled), writes(a.len), writes(b.len), writes(b.next)",
    );
    let (failure, cited) = rejected(&source);
    assert_eq!(
        (failure.rule_id(), cited),
        (Some("EFF-5"), "both::<fn idle>(a: &s, b: &s)"),
        "{failure}"
    );
}

/// Without it, the function parameter's own row is refused.
#[test]
fn a_window_passed_twice_is_refused_at_the_row_without_the_length() {
    let source = one_window_twice(
        "writes(w.filled)",
        "writes(a.filled), writes(b.len), writes(b.next)",
    );
    let (failure, cited) = rejected(&source);
    assert_eq!(
        (failure.rule_id(), cited),
        (Some("EFF-1"), "writes(w.filled)"),
        "{failure}"
    );
}

/// An interface member, a function that calls it and one that calls itself
/// are judged as a function parameter is.
#[test]
fn every_kind_of_declaration_is_judged() {
    let member = format!(
        "interface Stage {{\n  fn f(w: &Slots<u64, 4>) -> result: unit writes(w.filled);\n}}\n{MAIN}"
    );
    let caller = format!(
        "interface Stage {{\n  fn f(w: &Slots<u64, 4>) -> result: unit writes(w.filled), writes(w.len);\n}}\n\nfn call<interface Stage>(s: &Slots<u64, 4>) -> result: unit writes(s.filled) {{\n  Stage::f(w: s);\n  return unit;\n}}\n{MAIN}"
    );
    let itself = format!(
        "fn again(s: &Slots<u64, 4>, n: u64) -> result: unit writes(s.last) {{\n  if n > 0_u64 {{\n    let less = n - 1_u64;\n    again(s: s, n: less);\n  }}\n  return unit;\n}}\n{MAIN}"
    );
    let mut wrong = Vec::new();
    for (name, source, entry) in [
        ("a member", member, "writes(w.filled)"),
        ("a caller", caller, "writes(s.filled)"),
        ("a recursive function", itself, "writes(s.last)"),
    ] {
        match judge(&source) {
            Ok(()) => wrong.push(format!("{name} is accepted")),
            Err(_) => {
                let (failure, cited) = rejected(&source);
                if (failure.rule_id(), cited) != (Some("EFF-1"), entry) {
                    wrong.push(format!("{name} cites {cited}: {failure}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// Where one row fails several conditions, the first of EFF-1's order is the
/// answer, at the first entry that fails it.
#[test]
fn a_row_that_fails_several_conditions_has_one_answer() {
    let mut wrong = Vec::new();
    for (ty, row, entry, words) in [
        // The page count and the length are one word: a write entry may name
        // only the length, and a read entry beside one for the other repeats
        // its path or is covered by it.
        (
            "&Paged<u64>",
            "writes(w.len), writes(w.pages.len)",
            "writes(w.pages.len)",
            "names no measure but",
        ),
        (
            "&Paged<u64>",
            "reads(w.len), reads(w.pages.len)",
            "reads(w.pages.len)",
            "repeats one",
        ),
        (
            "&Paged<u64>",
            "reads(w.pages.len), writes(w.len)",
            "reads(w.pages.len)",
            "covering",
        ),
        (
            "&Slots<u64, 4>",
            "reads(w.last), writes(w.last)",
            "reads(w.last)",
            "covering",
        ),
        (
            "&Slots<u64, 4>",
            "writes(w.filled), writes(w.last)",
            "writes(w.filled)",
            "also names that window's length",
        ),
        (
            "&Slots<u64, 4>",
            "writes(w.cap), writes(w.filled)",
            "writes(w.cap)",
            "names no measure but",
        ),
        (
            "&Slots<u64, 4>",
            "writes(w.filled), writes(w.cap)",
            "row",
            "byte order",
        ),
    ] {
        let source = formal(ty, row);
        let expected = if entry == "row" { row } else { entry };
        if judge(&source).is_ok() {
            wrong.push(format!("{row} over {ty} is accepted"));
            continue;
        }
        let (failure, cited) = rejected(&source);
        if (failure.rule_id(), cited) != (Some("EFF-1"), expected)
            || !failure.to_string().contains(words)
        {
            wrong.push(format!("{row} over {ty} cites {cited}: {failure}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The page count is the length's word [OP-15], so a call that reads it
/// through one argument and appends through the other is refused [EFF-5], with
/// a page written beside it and without.
#[test]
fn a_page_count_read_overlaps_the_length_an_append_writes() {
    for (row, own) in [
        (
            "reads(w.pages.len), writes(w.pages[k])",
            "reads(a.pages.len), writes(a.pages[k])",
        ),
        ("reads(w.pages.len)", "reads(a.pages.len)"),
    ] {
        let source = format!(
            "fn idle(w: &Paged<u64>, k: u64) -> result: unit pure {{\n  return unit;\n}}\n\nfn both<fn visit(w: &Paged<u64>, k: u64) -> result: unit {row}>(a: &Paged<u64>, b: &Paged<u64>, k: u64) -> result: unit {own}, writes(b.len), writes(b.next) contract {{\n  requires b^.len < b^.cap;\n}} {{\n  place_back(window: b, value: 7_u64);\n  visit(w: a, k: k);\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  let p = box_paged_new::<u64>(capacity: 2_u64);\n  place_back(window: &p.inner, value: 3_u64);\n  both::<fn idle>(a: &p.inner, b: &p.inner, k: 0_u64);\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        let (failure, cited) = rejected(&source);
        assert_eq!(
            (failure.rule_id(), cited),
            (
                Some("EFF-5"),
                "both::<fn idle>(a: &p.inner, b: &p.inner, k: 0_u64)"
            ),
            "{failure}"
        );
    }
}
