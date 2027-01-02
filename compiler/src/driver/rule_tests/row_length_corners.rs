//! [EFF-1, DIAG-5] rows of one and two entries over paths that go through a window's part, a page
//! and a window inside a part, judged against the conditions as the specification states them, and
//! the repairs of the two new conditions carried out as they are written.

use super::{assert_accepted, judge, rejected};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The paths of a parameter `w` of the type `&Paged<Held>`, in the canonical
/// order.
const PATHS: [&str; 10] = [
    "w",
    "w.cap",
    "w.last",
    "w.last.items.head",
    "w.last.items.len",
    "w.last.items.next",
    "w.len",
    "w.pages.len",
    "w.pages[k]",
    "w.pages[k].len",
];

type Entry<'path> = (bool, &'path str);

fn spelled((write, path): Entry<'_>) -> String {
    format!("{}({path})", if write { "writes" } else { "reads" })
}

fn row_of(entries: &[Entry<'_>]) -> String {
    entries
        .iter()
        .map(|entry| spelled(*entry))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A page count and its window's `len` are one path [EFF-1, OP-15].
fn word(path: &str) -> String {
    path.replace(".pages.len", ".len")
}

fn at_or_below(path: &str, above: &str) -> bool {
    path.strip_prefix(above)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '[']))
}

/// The windows of which `path` names a part or a page.
fn windows(path: &str) -> Vec<&str> {
    [".last", ".next", ".pages["]
        .iter()
        .filter_map(|step| path.find(step).map(|at| &path[..at]))
        .collect()
}

/// EFF-1's conditions 5 to 8 read from the specification's text: the entry the first failed one is
/// cited at, and words of that condition's sentence.
fn answer<'path>(entries: &[Entry<'path>]) -> Option<(Entry<'path>, &'static str)> {
    for (at, &(write, path)) in entries.iter().enumerate() {
        if write
            && [".cap", ".head", ".pages.len", ".pages[k].len"]
                .iter()
                .any(|end| path.ends_with(end))
        {
            return Some(((write, path), "names no measure but"));
        }
        if entries[..at]
            .iter()
            .any(|other| other.0 == write && word(other.1) == word(path))
        {
            return Some(((write, path), "repeats one"));
        }
    }
    for (at, &(write, path)) in entries.iter().enumerate() {
        let covered = entries.iter().enumerate().any(|(other, &(cover, above))| {
            other != at && (cover || !write) && at_or_below(&word(path), &word(above))
        });
        if covered {
            return Some(((write, path), "covering"));
        }
    }
    entries
        .iter()
        .find(|(_, path)| {
            windows(path).iter().any(|window| {
                !entries.iter().any(|(_, other)| {
                    word(other) == format!("{window}.len") || at_or_below(window, other)
                })
            })
        })
        .map(|entry| (*entry, "also names that window's length"))
}

fn formals(ty: &str, rows: &[String]) -> String {
    let functions = rows
        .iter()
        .enumerate()
        .map(|(at, row)| {
            format!("fn run{at}<fn f(w: {ty}, k: u64) -> result: unit {row}>(x: u64) -> result: u64 pure {{\n  return x;\n}}\n")
        })
        .collect::<Vec<_>>()
        .join("\n");
    format!("struct Held {{\n  items: Ring<u64, 4>;\n}}\n\n{functions}{MAIN}")
}

/// What stands between `before` and the next backquote of `text`.
fn quoted<'text>(text: &'text str, before: &str) -> &'text str {
    text.split_once(before)
        .and_then(|(_, rest)| rest.split_once('`'))
        .unwrap_or_else(|| panic!("no `{before}` in {text}"))
        .0
}

/// Every row of one or two entries over `PATHS`, in the canonical order.
fn small_rows() -> Vec<Vec<Entry<'static>>> {
    let entries = [false, true]
        .into_iter()
        .flat_map(|write| PATHS.map(|path| (write, path)))
        .collect::<Vec<Entry<'static>>>();
    let mut rows = entries.iter().map(|entry| vec![*entry]).collect::<Vec<_>>();
    for (at, first) in entries.iter().enumerate() {
        rows.extend(entries[at + 1..].iter().map(|second| vec![*first, *second]));
    }
    rows
}

/// Every row of one or two entries over `PATHS` has the verdict, the entry and the condition the
/// specification's text gives, and each row that the repair of a missing length prints is a row
/// that text and the checker accept.
#[test]
fn each_small_row_has_the_answer_of_the_specifications_conditions() {
    let rows = small_rows();
    let (refused, admitted): (Vec<_>, Vec<_>) =
        rows.into_iter().partition(|row| answer(row).is_some());
    assert!(
        refused.len() > 80 && admitted.len() > 20,
        "{} and {}",
        refused.len(),
        admitted.len()
    );
    let mut valid = admitted.iter().map(|row| row_of(row)).collect::<Vec<_>>();
    let judged = std::thread::scope(|scope| {
        refused
            .chunks(refused.len().div_ceil(4))
            .map(|part| {
                scope.spawn(move || {
                    part.iter()
                        .map(|row| {
                            let (entry, words) = answer(row).expect("a refused row");
                            let row = row_of(row);
                            let source = formals("&Paged<Held>", std::slice::from_ref(&row));
                            let failure = match judge(&source) {
                                Ok(()) => return Err(format!("{row} is accepted")),
                                Err(_) => rejected(&source),
                            };
                            let text = failure.0.to_string();
                            if (failure.0.rule_id(), failure.1)
                                != (Some("EFF-1"), spelled(entry).as_str())
                                || !text.contains(words)
                            {
                                return Err(format!(
                                    "{row}, not cited at {} for `{words}`: {text}",
                                    spelled(entry)
                                ));
                            }
                            Ok(if words.starts_with("also names") {
                                vec![
                                    quoted(&text, "declare the row as `").to_owned(),
                                    quoted(&text, ", or as `").to_owned(),
                                ]
                            } else {
                                Vec::new()
                            })
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flat_map(|part| part.join().expect("a part is judged"))
            .collect::<Vec<_>>()
    });
    let mut wrong = Vec::new();
    for row in judged {
        match row {
            Ok(repaired) => valid.extend(repaired),
            Err(failure) => wrong.push(failure),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert_accepted(&formals("&Paged<Held>", &valid));
}

/// `row` with the repair of its written measure carried out as printed: the
/// entry at `cited` replaced, each other entry whose path is written at or
/// below the new one or is the page count the repair names deleted, and each
/// length it lists added in `category` where no entry names it.
fn with_the_replacement(ty: &str, row: &str, category: &str) -> String {
    let source = formals(ty, &[row.to_owned()]);
    let (failure, cited) = rejected(&source);
    let text = failure.to_string();
    assert!(text.contains("names no measure but"), "{row}: {text}");
    let instead = quoted(&text, "replace this entry with `");
    let path = quoted(&text, "each other entry at or below `");
    let count = text
        .contains(" or for `")
        .then(|| quoted(&text, " or for `"));
    let lengths = text
        .split_once("and also name ")
        .and_then(|(_, rest)| rest.split_once(", each unless"))
        .map_or("", |(listed, _)| listed)
        .split('`')
        .skip(1)
        .step_by(2)
        .filter(|length| {
            let window = length.strip_suffix(".len").expect("a length");
            !row.contains(&format!("({length})")) && !row.contains(&format!("({window})"))
        })
        .map(|length| format!("{category}({length})"))
        .collect::<Vec<_>>();
    let mut entries = row
        .split(", ")
        .filter(|entry| *entry != cited)
        .filter(|entry| {
            let (_, other) = entry
                .trim_end_matches(')')
                .split_once('(')
                .expect("an entry");
            !at_or_below(other, path) && Some(other) != count
        })
        .chain([instead])
        .chain(lengths.iter().map(String::as_str))
        .collect::<Vec<_>>();
    entries.sort_by_key(|entry| {
        (
            entry.starts_with("writes"),
            entry
                .trim_start_matches("reads")
                .trim_start_matches("writes"),
        )
    });
    entries.join(", ")
}

/// [DIAG-5] a repair carried out as it directs lets EFF-1 succeed: a read of
/// the page count beside its write, or beside a write of a page's length, is
/// under the `writes(w.len)` that takes the write's place, so the repair says
/// that it goes too.
#[test]
fn the_repair_of_a_written_page_count_leaves_no_covered_read() {
    let mut wrong = Vec::new();
    for (ty, row) in [
        ("&Paged<u64>", "reads(w.pages.len), writes(w.pages.len)"),
        ("&Paged<u64>", "reads(w.pages.len), writes(w.pages[k].len)"),
        (
            "&Box<Paged<u64>>",
            "reads(w.inner.pages.len), writes(w.inner.next), writes(w.inner.pages[k].len)",
        ),
        // The new entry lies in a part, so the repair names a length as well.
        (
            "&Slots<Box<Paged<u64>>, 4>",
            "reads(w.last.inner.pages.len), writes(w.last.inner.pages[k].len)",
        ),
    ] {
        let repaired = with_the_replacement(ty, row, "reads");
        if let Err(failure) = judge(&formals(ty, std::slice::from_ref(&repaired))) {
            wrong.push(format!(
                "{row} over {ty}, repaired as {repaired}: {failure}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [DIAG-5] the entry the repair of a written measure writes is itself
/// admitted where the measure belongs to a value in a window's part or page.
#[test]
fn the_repair_of_a_written_measure_in_a_part_names_the_length() {
    let mut wrong = Vec::new();
    for (ty, row) in [
        ("&Slots<Box<Slots<u64>>, 4>", "writes(w.last.inner.cap)"),
        ("&Slots<Held, 4>", "writes(w.last.items.head)"),
        ("&Paged<u64>", "writes(w.pages[k].len)"),
        (
            "&Paged<u64>",
            "reads(w.pages[k].len), writes(w.pages[k].len)",
        ),
        (
            "&Slots<Box<Paged<u64>>, 4>",
            "writes(w.last.inner.pages[k].len)",
        ),
        (
            "&Slots<Box<Segments<u64>>, 4>",
            "writes(w.last.inner[k].len)",
        ),
        // Two windows, and a length that an entry before or after names.
        (
            "&Slots<Slots<Held, 2>, 4>",
            "writes(w.last.last.items.head)",
        ),
        ("&Slots<Held, 4>", "reads(w.len), writes(w.last.items.head)"),
        (
            "&Slots<Held, 4>",
            "writes(w.last.items.head), writes(w.len)",
        ),
    ] {
        for category in ["reads", "writes"] {
            let repaired = with_the_replacement(ty, row, category);
            if let Err(failure) = judge(&formals(ty, std::slice::from_ref(&repaired))) {
                wrong.push(format!(
                    "{row} over {ty}, repaired as {repaired}: {failure}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [DIAG-5] in every small row that writes a measure it may not, the entry the
/// repair writes meets the conditions: what may still fail is another entry's
/// own fault, and not that the new entry covers it. Where the repair only deletes, a write covers the change.
#[test]
fn no_small_rows_repair_writes_a_refused_entry() {
    let rows = small_rows()
        .into_iter()
        .filter(|row| answer(row).is_some_and(|(_, words)| words.starts_with("names no measure")))
        .collect::<Vec<_>>();
    assert!(rows.len() > 30, "{}", rows.len());
    let mut wrong = Vec::new();
    let mut valid = Vec::new();
    for row in &rows {
        let (cited, _) = answer(row).expect("a refused row");
        // The length of a page changes only with its window's [EFF-1].
        let changed = word(&cited.1.replace(".pages[k].len", ".len"));
        let covers =
            |entry: &Entry<'_>| *entry != cited && entry.0 && at_or_below(&changed, &word(entry.1));
        if row.iter().any(covers) {
            continue;
        }
        let repaired = with_the_replacement("&Paged<Held>", &row_of(row), "reads");
        let entries = repaired
            .split(", ")
            .map(|entry| {
                let (category, path) = entry
                    .trim_end_matches(')')
                    .split_once('(')
                    .expect("an entry");
                (category == "writes", path)
            })
            .collect::<Vec<Entry<'_>>>();
        match answer(&entries) {
            None => valid.push(repaired),
            Some((entry, words)) if row.contains(&entry) && words != "covering" => {}
            Some((entry, words)) => wrong.push(format!(
                "{}, repaired as {repaired}: {} for `{words}`",
                row_of(row),
                spelled(entry)
            )),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert!(valid.len() > 10, "{}", valid.len());
    assert_accepted(&formals("&Paged<Held>", &valid));
}

/// [EFF-1, EFF-2] functions whose bodies reach a part or a page have an exact
/// row that both conditions admit, the row EFF-2 prints for `pure`.
#[test]
fn a_body_that_reaches_a_part_or_a_page_has_an_admitted_exact_row() {
    let types = "struct Two {\n  a: Slots<u64, 4>;\n  b: Box<Paged<u64>>;\n}\n\nfn touch(q: &Paged<u64>, k: u64) -> result: unit reads(q.pages.len), writes(q.pages[k]) {\n  if k < q^.pages.len {\n    let page = &q^.pages[k];\n    if 0_u64 < page^.len {\n      set page^[0_u64] = 1_u64;\n    }\n  }\n  return unit;\n}\n\n";
    let mut wrong = Vec::new();
    for (parameters, row, body) in [
        // A page subscripted with no reference formed.
        (
            "p: &Paged<u64>, k: u64, i: u64",
            "reads(p.len), reads(p.pages[k].len), reads(p.pages[k][i])",
            "  if k < p^.pages.len {\n    if i < p^.pages[k].len {\n      let one = p^.pages[k][i];\n    }\n  }\n",
        ),
        (
            "p: &Paged<u64>, k: u64",
            "reads(p.len), reads(p.pages[k].len)",
            "  if k < p^.pages.len {\n    let width = p^.pages[k].len;\n  }\n",
        ),
        // The page is a local's value: the whole filled part of a nested window.
        (
            "s: &Two",
            "reads(s.b.inner.len), writes(s.b.inner.filled)",
            "  let j = 0_u64;\n  touch(q: &s^.b.inner, k: j);\n",
        ),
        // The page stays the caller's parameter.
        (
            "s: &Two, k: u64",
            "reads(s.b.inner.len), writes(s.b.inner.pages[k])",
            "  touch(q: &s^.b.inner, k: k);\n",
        ),
        // Two windows of one value, one emptied and one selected from.
        (
            "s: &Two, k: u64",
            "reads(s.b.inner.len), writes(s.a.filled), writes(s.a.len), writes(s.b.inner.pages[k])",
            "  clear(window: &s^.a);\n  touch(q: &s^.b.inner, k: k);\n",
        ),
    ] {
        // [EFF-5] `clear` reads the capacity in its contract.
        let contract = if body.contains("clear(") {
            " contract {\n  ensures s^.a.cap == entry(s)^.a.cap;\n}"
        } else {
            ""
        };
        let source = |row: &str| {
            format!(
                "{types}fn body({parameters}) -> result: unit {row}{contract} {{\n{body}  return unit;\n}}\n{MAIN}"
            )
        };
        if let Err(failure) = judge(&source(row)) {
            wrong.push(format!("{row} under {failure}"));
        }
        let (failure, _) = rejected(&source("pure"));
        if failure.rule_id() != Some("EFF-2") || !failure.to_string().contains(row) {
            wrong.push(format!(
                "the row printed for `pure` is not {row}: {failure}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [OWN-7, EFF-5] a measure overlaps no element, range or part, so one ring
/// passed twice is admitted where one side only reads such a measure, and is
/// refused where both name the length and one writes it.
#[test]
fn a_measure_and_a_slot_of_one_ring_are_apart_in_a_call() {
    let source = |row: &str, own: &str| {
        format!(
            "fn both<fn visit(a: &Ring<u64, 4>, b: &Ring<u64, 4>, i: u64) -> result: unit {row}>(r: &Ring<u64, 4>, i: u64) -> result: unit {own} contract {{\n  requires i < r^.len;\n}} {{\n  visit(a: r, b: r, i: i);\n  return unit;\n}}\n{MAIN}"
        )
    };
    for (row, own) in [
        ("reads(a.head), writes(b[i])", "reads(r.head), writes(r[i])"),
        (
            "reads(a.cap), reads(a.head), writes(b.last), writes(b.len)",
            "reads(r.cap), reads(r.head), writes(r.last), writes(r.len)",
        ),
        (
            "reads(a.len), reads(b.len), writes(b.filled)",
            "reads(r.len), writes(r.filled)",
        ),
    ] {
        assert_accepted(&source(row, own));
    }
    let refused = source(
        "reads(a.len), writes(b.last), writes(b.len)",
        "writes(r.last), writes(r.len)",
    );
    let (failure, cited) = rejected(&refused);
    assert_eq!(
        (failure.rule_id(), cited),
        (Some("EFF-5"), "visit(a: r, b: r, i: i)"),
        "{failure}"
    );
}
