//! [PAR-1, PAR-2, REF-4, MSR-1] the `len` of a slice or of a formed page is a
//! value of the reference, fixed where it was formed, so reading it reads no
//! storage a write of the elements reaches. The length of a window, and of a
//! page named through the window, is storage that a call may shorten.

use super::{concrete, grants, kind, only_loop, report};

const HELPERS: &str = "fn wipe(cells: &[u64], at: u64) -> result: unit writes(cells) contract {\n  requires at < cells^.len;\n} {\n  set cells^[at] = 0_u64;\n  return unit;\n}\n\nfn shrink(cells: &Slots<u64, 8>) -> result: unit writes(cells) contract {\n  requires 0_u64 < cells^.len;\n} {\n  let gone = take_back(window: cells);\n  return unit;\n}\n\nfn shorten(window: &Paged<u64>) -> result: unit writes(window) {\n  if 0_u64 < window^.len {\n    let gone = take_back(window: window);\n  }\n  return unit;\n}\n\n";

#[test]
fn a_slices_length_is_apart_from_a_write_of_its_elements() {
    let functions = concrete(&format!(
        "{HELPERS}fn passed(cells: &[u64]) -> result: u64 writes(cells) contract {{\n  requires 0_u64 < cells^.len;\n}} {{\n  wipe(cells: cells, at: 0_u64);\n  let seen = cells^.len;\n  return seen;\n}}\n\nfn formed(cells: &[u64]) -> result: u64 writes(cells) contract {{\n  requires 4_u64 <= cells^.len;\n}} {{\n  let part = &cells^[0_u64..4_u64];\n  wipe(cells: part, at: 0_u64);\n  let seen = part^.len;\n  return seen;\n}}\n\nfn window(cells: &Slots<u64, 8>) -> result: u64 writes(cells) contract {{\n  requires 0_u64 < cells^.len;\n}} {{\n  shrink(cells: cells);\n  let seen = cells^.len;\n  return seen;\n}}\n"
    ));
    for (name, first, granted) in [
        ("passed", "wipe(", true),
        ("formed", "wipe(", true),
        ("window", "shrink(", false),
    ] {
        assert_eq!(
            grants(&functions, name, first, "let seen"),
            granted,
            "{name}: {}",
            report(&functions, name)
        );
    }
}

#[test]
fn a_loop_that_tests_a_length_overlaps_its_iterations_only_where_the_length_is_the_references() {
    let looped = |ty: &str, write: &str| {
        let functions = concrete(&format!(
            "{HELPERS}fn loops(cells: &{ty}, n: u64) -> result: unit writes(cells) {{\n  for (i in 0_u64..n) {{\n    if 0_u64 < cells^.len {{\n      {write};\n    }}\n  }}\n  return unit;\n}}\n"
        ));
        (
            kind(&only_loop(&functions, "loops").verdict) == "granted",
            report(&functions, "loops"),
        )
    };
    let (slice, shown) = looped("[u64]", "wipe(cells: cells, at: 0_u64)");
    assert!(slice, "{shown}");
    let (window, shown) = looped("Slots<u64, 8>", "shrink(cells: cells)");
    assert!(!window, "{shown}");
}

#[test]
fn a_formed_pages_length_is_apart_from_a_call_that_shortens_the_window() {
    for (read, element, call) in [
        ("page^.len", true, true),
        ("store^.pages[0_u64].len", false, false),
        ("store^.len", true, false),
    ] {
        let functions = concrete(&format!(
            "{HELPERS}fn paged(store: &Paged<u64>) -> result: u64 writes(store) contract {{\n  requires 0_u64 < store^.pages.len;\n  requires 0_u64 < store^.len;\n}} {{\n  let page = &store^.pages[0_u64];\n  let first = &store^[0_u64];\n  set first^ = 0_u64;\n  let seen = {read};\n  shorten(window: store);\n  return seen;\n}}\n"
        ));
        let shown = report(&functions, "paged");
        assert_eq!(
            grants(&functions, "paged", "set first^", "let seen"),
            element,
            "{read}: {shown}"
        );
        assert_eq!(
            grants(&functions, "paged", "let seen", "shorten("),
            call,
            "{read}: {shown}"
        );
    }
}

/// [STATE-5] what a loop writes is found without the length of a slice the
/// loop passes, which may itself be a value the loop's header gives.
#[test]
fn a_loop_is_judged_where_a_passed_slices_length_comes_from_its_header() {
    let functions = concrete(
        "struct Tally {\n  count: u64;\n  total: u64;\n}\n\nfn add(part: &[u64], total: &u64) -> result: unit reads(part), writes(total) {\n  for (k in 0_u64..part^.len) {\n    set total^ = total^ +wrap part^[k];\n  }\n  return unit;\n}\n\nfn run(v: &[u64], tally: &Tally, rounds: u64) -> result: unit reads(v), reads(tally.count), writes(tally.total) {\n  for (i in 0_u64..rounds) {\n    let n = tally^.count;\n    if n <= v^.len {\n      add(part: &v^[0_u64..n], total: &tally^.total);\n    }\n  }\n  return unit;\n}\n",
    );
    only_loop(&functions, "run");
}

/// [EFF-1, EFF-5, REF-4] a row that reads only the `len` of a slice reads a
/// value its argument holds, so the call is apart from a write of the
/// elements; the same row over a window reads storage a call may shorten. A
/// rebinding of the argument's variable stays in order with the call [REF-1].
#[test]
fn a_call_that_reads_a_length_is_apart_from_a_write_only_where_the_length_is_the_references() {
    let functions = concrete(&format!(
        "{HELPERS}fn size(part: &[u64]) -> result: u64 reads(part.len) {{\n  return part^.len;\n}}\n\nfn count(cells: &Slots<u64, 8>) -> result: u64 reads(cells.len) {{\n  return cells^.len;\n}}\n\nfn slice(cells: &[u64]) -> result: u64 writes(cells) contract {{\n  requires 4_u64 <= cells^.len;\n}} {{\n  let part = &cells^[0_u64..4_u64];\n  wipe(cells: part, at: 0_u64);\n  let seen = size(part: part);\n  return seen;\n}}\n\nfn window(cells: &Slots<u64, 8>) -> result: u64 writes(cells) contract {{\n  requires 0_u64 < cells^.len;\n}} {{\n  shrink(cells: cells);\n  let seen = count(cells: cells);\n  return seen;\n}}\n\nfn moved(cells: &[u64]) -> result: u64 reads(cells) contract {{\n  requires 4_u64 <= cells^.len;\n}} {{\n  let part = &cells^[0_u64..4_u64];\n  set part = &cells^[0_u64..2_u64];\n  let seen = size(part: part);\n  return seen;\n}}\n"
    ));
    for (name, first, granted) in [
        ("slice", "wipe(", true),
        ("window", "shrink(", false),
        ("moved", "set part", false),
    ] {
        assert_eq!(
            grants(&functions, name, first, "let seen"),
            granted,
            "{name}: {}",
            report(&functions, name)
        );
    }
}

/// [PAR-2, REF-1] an iteration that reads the length of a slice the iteration
/// before it chose reads the variable that one wrote.
#[test]
fn iterations_that_choose_the_slice_whose_length_the_next_reads_are_not_apart() {
    let functions = concrete(
        "fn lengths(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {\n  requires v^.len == out^.len;\n} {\n  let n = v^.len;\n  let part = &v^[0_u64..n];\n  for (i in 0_u64..n) {\n    let seen = part^.len;\n    set out^[i] = seen;\n    set part = &v^[0_u64..i];\n  }\n  return unit;\n}\n",
    );
    assert_ne!(
        kind(&only_loop(&functions, "lengths").verdict),
        "granted",
        "{}",
        report(&functions, "lengths")
    );
}
