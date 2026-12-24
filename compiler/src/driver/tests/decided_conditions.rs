//! [DER-1, STATE-1] What the new checker derives of a branch condition,
//! held against the program's run. The active checker owes nothing at most
//! conditions, so a comparison of the two checkers' obligations shows no
//! wrong fact there; the run does.
//!
//! Each branch edge the derivation proves is never taken gets, as its first
//! statement, an allocation no heap can serve, which ends the process
//! [STOR-8]. The program with these statements must end as it ends without
//! them. An edge the run does not reach shows nothing, so a program judged
//! here takes the branch the checker decides.

use std::path::Path;

use super::redundant_deletion::{checker_unit, span_of};
use super::{CompilerLimits, check, compile};
use crate::driver::{FormatGrammar, canonical_format};
use crate::semantic::kernel::derive::{Outcome, Shortcuts, judge};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::redundancy::{self, Instance};
use crate::semantic::kernel::relation::{Relation, Sum, Written, compare};
use crate::semantic::kernel::state::StateFailure;
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::tests::kernel_derive::redundancy::instance;
use crate::syntax::views::SyntaxView;
use crate::SourceInput;

/// A branch edge the derivation proves is never taken.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Untaken {
    function: String,
    condition: String,
    /// The end of the condition in the source.
    end: usize,
    /// The truth of the condition on the edge.
    truth: bool,
}

/// What a source with its untaken edges marked is, and the edges left
/// unmarked: the `else if` of a chain has no block of its own.
struct Marked {
    source: Vec<u8>,
    unmarked: Vec<Untaken>,
}

/// The edges of `kept`'s conditions the derivation proves are never taken,
/// each condition by its site, over the facts the fact sources publish.
fn untaken(kept: &KeptForm) -> Result<Vec<(redundancy::Condition, bool)>, StateFailure> {
    let mut state = kept.state()?;
    kept.judged(&mut state, Shortcuts::On)?;
    let mut found = Vec::new();
    for condition in redundancy::conditions(&kept.form, &kept.function) {
        if !state.reachable(condition.block) {
            continue;
        }
        let point = state.end(condition.block);
        let held = state.class(condition.scrutinee)?;
        let tag = state.tag(held)?;
        for truth in [true, false] {
            let other = Sum::constant(Num::from(i128::from(!truth)));
            let goal: Relation<ValueId> = compare(&Sum::term(tag), Written::Equal, &other);
            if judge(&mut state, point, &goal)?.outcome == Outcome::Proved {
                found.push((condition.clone(), truth));
            }
        }
    }
    Ok(found)
}

/// The untaken edges of every function of `source`, in source order. A
/// concrete instance of a generic body is left out: what holds in it need
/// not hold in the others its one source is.
fn untaken_edges(source: &[u8]) -> Result<Vec<Untaken>, StateFailure> {
    let inputs = [SourceInput::new("case.wf", source)];
    let recording = Recording::keeping_all();
    let accepted = check(&inputs, CompilerLimits::default());
    let (_, kept) = recording.finish();
    accepted.expect("the active checker accepts the program");
    let unit = checker_unit(&inputs);
    let view = SyntaxView::new(&unit).expect("a view");
    let forms = kept.iter().collect::<Vec<_>>();
    let mut found: Vec<Untaken> = Vec::new();
    for form in &forms {
        if instance(&forms, form) == Instance::Concrete {
            continue;
        }
        for (condition, truth) in untaken(form)? {
            let site = span_of(&view, &condition.site);
            // The prelude's functions are not the program's source.
            if site.source != 0 {
                continue;
            }
            let edge = Untaken {
                function: form.function.name.clone(),
                condition: String::from_utf8_lossy(&source[site.start..site.end]).into_owned(),
                end: site.end,
                truth,
            };
            if !found.contains(&edge) {
                found.push(edge);
            }
        }
    }
    found.sort_by_key(|edge| (edge.end, edge.truth));
    Ok(found)
}

/// The offset of the first `{` of `source` from `at` on, and that of the
/// `}` that closes it, a string literal's braces left out.
fn block(source: &[u8], at: usize) -> (usize, usize) {
    let (mut depth, mut open, mut text) = (0_usize, None, false);
    let mut index = at;
    while index < source.len() {
        match source[index] {
            b'\\' if text => index += 1,
            b'"' => text = !text,
            b'{' if !text => {
                open.get_or_insert(index);
                depth += 1;
            }
            b'}' if !text && open.is_some() => {
                depth -= 1;
                if depth == 0 {
                    return (open.unwrap_or(index), index);
                }
            }
            _ => {}
        }
        index += 1;
    }
    panic!("a block follows offset {at}");
}

/// `source` with the ending statement first on each edge of `edges`.
fn marked(source: &[u8], edges: &[Untaken]) -> Marked {
    let mut inserted: Vec<(usize, String)> = Vec::new();
    let mut unmarked = Vec::new();
    for (index, edge) in edges.iter().enumerate() {
        let ending = format!(
            " let untaken_{index} = box_array_filled::<u8>(count: 18446744073709551615_u64, value: 0_u8); "
        );
        let (open, close) = block(source, edge.end);
        if edge.truth {
            inserted.push((open + 1, ending));
            continue;
        }
        let rest = source[close + 1..].trim_ascii_start();
        if !rest.starts_with(b"else") {
            inserted.push((close + 1, format!(" else {{{ending}}}")));
        } else if rest[b"else".len()..].trim_ascii_start().starts_with(b"{") {
            inserted.push((block(source, close + 1).0 + 1, ending));
        } else {
            unmarked.push(edge.clone());
        }
    }
    inserted.sort_by_key(|(at, _)| *at);
    let mut bytes = source.to_vec();
    for (at, text) in inserted.into_iter().rev() {
        bytes.splice(at..at, text.into_bytes()).for_each(drop);
    }
    let inputs = [SourceInput::new("case.wf", &bytes)];
    let mut rendered = canonical_format(&inputs, FormatGrammar::Program, CompilerLimits::default())
        .unwrap_or_else(|failure| panic!("{failure}\n{}", String::from_utf8_lossy(&bytes)));
    Marked {
        source: rendered.remove(0).bytes,
        unmarked,
    }
}

/// How the program `source` ends, with no argument.
fn ends(source: &[u8]) -> Option<i32> {
    let inputs = [SourceInput::new("case.wf", source)];
    let module = compile(&inputs, CompilerLimits::default())
        .unwrap_or_else(|failure| panic!("{failure}\n{}", String::from_utf8_lossy(source)));
    crate::backend::tests::compile_and_run_with(module.as_str(), &[]).status.code()
}

/// Holds what the derivation decides of `source`'s conditions against its
/// run, which exits with 0, and gives the edges it proves are never taken.
fn holds_in_the_run(name: &str, source: &[u8]) -> Vec<Untaken> {
    let edges = untaken_edges(source).unwrap_or_else(|stop| panic!("{name}: {}", stop.0));
    let whole = marked(source, &edges);
    assert!(whole.unmarked.is_empty(), "{name}: edges with no block: {:?}", whole.unmarked);
    assert_eq!(ends(source), Some(0), "{name} runs to its success");
    if ends(&whole.source) != Some(0) {
        let taken = edges
            .iter()
            .filter(|edge| ends(&marked(source, std::slice::from_ref(*edge)).source) != Some(0))
            .collect::<Vec<_>>();
        panic!("{name}: the run takes edges the new checker proves are never taken: {taken:#?}");
    }
    edges
}

fn case(id: &str) -> Vec<u8> {
    std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf")))
        .unwrap_or_else(|_| panic!("{id} reads"))
}

/// The control: an edge the run takes, named as one it never takes, ends the
/// marked program, on a branch with statements of its own and on an absent
/// `else` alike.
#[test]
fn a_run_that_takes_a_marked_edge_ends_there() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  doc \"Takes the true edge of one condition and the false edge of the next.\";\n  let values = box_slots_new::<u64>(capacity: 2_u64);\n  if values.inner.len == 0_u64 {\n    place_back(window: &values.inner, value: 7_u64);\n  }\n  if values.inner.len == 0_u64 {\n    return std::process::exit_status(code: 1_u8);\n  }\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let ends_of = |from: usize, truth: bool| {
        let condition = "values.inner.len == 0_u64";
        let text = std::str::from_utf8(source).expect("UTF-8");
        let end = from + text[from..].find(condition).expect("the condition") + condition.len();
        let edge = Untaken {
            function: "main".to_owned(),
            condition: condition.to_owned(),
            end,
            truth,
        };
        (ends(&marked(source, &[edge]).source), end)
    };
    assert_eq!(ends(source), Some(0));
    let (taken, first) = ends_of(0, true);
    assert_eq!(taken, None, "the first condition holds");
    assert_eq!(ends_of(0, false).0, Some(0));
    assert_eq!(ends_of(first, false).0, None, "the second does not");
    assert_eq!(ends_of(first, true).0, Some(0));
}

/// [REF-4, STATE-2] a page's length after an append through its window is
/// the page's own, not the one a reference captured before it.
#[test]
fn a_page_length_after_an_append_is_the_runs() {
    let edges = holds_in_the_run("op4-pos-paged-page-place", &case("op4-pos-paged-page-place"));
    eprintln!("{edges:#?}");
}

/// [REF-4, STATE-2] a segment's length and that of a reference to it after
/// an element write.
#[test]
fn a_segment_length_after_an_element_write_is_the_runs() {
    let edges = holds_in_the_run(
        "op4-pos-segment-place-measure-and-element",
        &case("op4-pos-segment-place-measure-and-element"),
    );
    eprintln!("{edges:#?}");
}
