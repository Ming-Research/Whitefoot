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
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Relation, Sum, Written, compare};
use crate::semantic::kernel::state::{StateFailure, truth_tag};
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
            let other = Sum::constant(Num::from(i128::from(truth_tag(!truth))));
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
    let relations = Relations::start();
    let accepted = check(&inputs, CompilerLimits::default());
    relations.finish();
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

/// Whether `edges` has the edge of `condition` at `truth`.
fn decides(edges: &[Untaken], condition: &str, truth: bool) -> bool {
    edges.iter().any(|edge| edge.condition == condition && edge.truth == truth)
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
    let source = b"fn same(value: u64) -> result: u64 pure {\n  doc \"Return the value, promising nothing of it.\";\n  return value;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  doc \"Take the true edge of the first condition and the false edge of the second.\";\n  let first = same(value: 3_u64);\n  let code = 1_u8;\n  if first == 3_u64 {\n    set code = 0_u8;\n  }\n  let next = same(value: 4_u64);\n  if next == 3_u64 {\n    set code = 2_u8;\n  }\n  return std::process::exit_status(code: code);\n}\n";
    let ends_of = |condition: &str, truth: bool| {
        let text = std::str::from_utf8(source).expect("UTF-8");
        let edge = Untaken {
            function: "main".to_owned(),
            condition: condition.to_owned(),
            end: text.find(condition).expect("the condition") + condition.len(),
            truth,
        };
        ends(&marked(source, &[edge]).source)
    };
    assert_eq!(ends(source), Some(0));
    assert_eq!(ends_of("first == 3_u64", true), None, "the first condition holds");
    assert_eq!(ends_of("first == 3_u64", false), Some(0));
    assert_eq!(ends_of("next == 3_u64", false), None, "the second does not");
    assert_eq!(ends_of("next == 3_u64", true), Some(0));
}

/// [REF-4, STATE-2] a page's length after an append through its window is
/// the page's own, not the one a reference captured before it, and the
/// reference keeps the one it captured.
#[test]
fn a_page_length_after_an_append_is_the_runs() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  doc "A reference keeps the length its page had, and the page has the length it has now.";
  let storage = box_paged_new::<u64>(capacity: 3_u64);
  place_back(window: &storage.inner, value: 7_u64);
  if storage.inner.pages.len < 1_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  let captured = &storage.inner.pages[0_u64];
  if storage.inner.pages[0_u64].len != 1_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  place_back(window: &storage.inner, value: 11_u64);
  if captured^.len != 1_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if storage.inner.pages.len < 1_u64 {
    return std::process::exit_status(code: 5_u8);
  }
  if storage.inner.pages[0_u64].len != 2_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let edges = holds_in_the_run("a page after an append", source);
    assert!(decides(&edges, "captured^.len != 1_u64", true), "{edges:#?}");
}

/// [REF-4, STATE-2] a segment's length and that of a reference to it after
/// an element write.
#[test]
fn a_segment_length_after_an_element_write_is_the_runs() {
    let edges = holds_in_the_run(
        "op4-pos-segment-place-measure-and-element",
        &case("op4-pos-segment-place-measure-and-element"),
    );
    assert!(decides(&edges, "slot < borrowed^.len", false), "{edges:#?}");
}

/// [STATE-1, STATE-4] a value only one earlier branch computed, or read
/// from a payload, is named at a later fork by conditional facts alone. A
/// later join whose arms compare it bounds it over both arms, and the run
/// that computed it on neither, where `a - b` has no result and the payload
/// is absent, agrees with every condition the checker decides after it.
#[test]
fn bounds_over_a_value_only_a_conditional_fact_names_agree_with_the_run() {
    let source = br#"enum Held {
  Empty();
  Full(amount: u64);
}

fn gaps(a: u64, b: u64, first: Bool, second: Bool) -> code: u8 pure {
  doc "Compare one difference in two branches, where the later run may compute it in neither.";
  let low = 0_u64;
  if first {
    if a >= b {
      let gap = a - b;
      if gap <= 5_u64 {
        set low = gap;
      }
    }
  }
  let high = 0_u64;
  if second {
    if a >= b {
      let gap = a - b;
      if gap <= 7_u64 {
        set high = gap;
      }
    }
  } else if a >= b {
    let gap = a - b;
    if gap <= 9_u64 {
      set high = gap +wrap 1_u64;
    }
  }
  if a < b {
    return 1_u8;
  }
  if low == high {
    return 2_u8;
  }
  return 3_u8;
}

fn amounts(from: &Held, first: Bool, second: Bool) -> code: u8 reads(from) {
  doc "Compare one payload in two branches, where the later run may hold no payload.";
  let low = 0_u64;
  if first {
    match from^ {
      Empty() => {
        set low = 1_u64;
      }
      Full(amount: n) => {
        if n^ <= 5_u64 {
          set low = n^;
        }
      }
    }
  }
  let high = 0_u64;
  match from^ {
    Empty() => {
      set high = 20_u64;
    }
    Full(amount: n) => {
      if second {
        if n^ <= 7_u64 {
          set high = n^;
        }
      } else if n^ <= 9_u64 {
        set high = n^ +wrap 1_u64;
      }
    }
  }
  if high == 20_u64 {
    return 1_u8;
  }
  if low == high {
    return 2_u8;
  }
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  doc "Take each path, those that compute the shared value and those that do not.";
  let yes = True();
  let no = False();
  let result_1 = gaps(a: 1_u64, b: 3_u64, first: yes, second: yes);
  if result_1 != 1_u8 {
    return std::process::exit_status(code: 1_u8);
  }
  let result_2 = gaps(a: 1_u64, b: 3_u64, first: no, second: no);
  if result_2 != 1_u8 {
    return std::process::exit_status(code: 2_u8);
  }
  let result_3 = gaps(a: 7_u64, b: 3_u64, first: yes, second: yes);
  if result_3 != 2_u8 {
    return std::process::exit_status(code: 3_u8);
  }
  let result_4 = gaps(a: 7_u64, b: 3_u64, first: yes, second: no);
  if result_4 != 3_u8 {
    return std::process::exit_status(code: 4_u8);
  }
  let empty = Held::Empty();
  let full = Held::Full(amount: 4_u64);
  let result_5 = amounts(from: &empty, first: yes, second: yes);
  if result_5 != 1_u8 {
    return std::process::exit_status(code: 5_u8);
  }
  let result_6 = amounts(from: &full, first: yes, second: yes);
  if result_6 != 2_u8 {
    return std::process::exit_status(code: 6_u8);
  }
  let result_7 = amounts(from: &full, first: no, second: no);
  if result_7 != 3_u8 {
    return std::process::exit_status(code: 7_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    holds_in_the_run("a value one branch computed", source);
}
