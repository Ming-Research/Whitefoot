//! [DER-1, STATE-1] What the checker derives of a branch condition, held against the program's run.
//! A condition is no obligation unless the basis decides it, so a wrong fact there shows in no
//! verdict; the run shows it.
//!
//! Each branch edge the derivation proves is never taken gets, as its first
//! statement, an allocation no heap can serve, which ends the process
//! [STOR-8]. The program with these statements must end as it ends without
//! them. An edge the run does not reach shows nothing, so a program judged
//! here takes the branch the checker decides.

use std::path::Path;

use super::redundant_deletion::{checker_unit, span_of};
use super::{CompilerLimits, check, compile};
use crate::SourceInput;
use crate::driver::{FormatGrammar, canonical_format};
use crate::semantic::kernel::derive::{Outcome, Shortcuts, judge};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::redundancy::{self, Instance};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Relation, Sum, Written, compare};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{StateFailure, truth_tag};
use crate::semantic::tests::kernel_derive::redundancy::instance;
use crate::syntax::views::SyntaxView;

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
    accepted.expect("the checker accepts the program");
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
    crate::backend::tests::compile_and_run_with(module.as_str(), &[])
        .status
        .code()
}

/// What the derivation decides of a source's conditions, held against its
/// run.
struct Held {
    /// The edges it proves are never taken.
    edges: Vec<Untaken>,
    /// Those of them with no block to mark.
    unmarked: usize,
    /// Those of them the run takes.
    taken: Vec<Untaken>,
}

/// Holds what the derivation decides of `source`'s conditions against its
/// run, which exits with `exit`.
fn held(source: &[u8], exit: i32) -> Result<Held, StateFailure> {
    let edges = untaken_edges(source)?;
    let whole = marked(source, &edges);
    let mut taken = Vec::new();
    if edges.len() > whole.unmarked.len() && ends(&whole.source) != Some(exit) {
        taken = edges
            .iter()
            .filter(|edge| ends(&marked(source, std::slice::from_ref(*edge)).source) != Some(exit))
            .cloned()
            .collect();
        assert!(
            !taken.is_empty(),
            "the marked program ends otherwise, and no one edge does it"
        );
    }
    Ok(Held {
        unmarked: whole.unmarked.len(),
        edges,
        taken,
    })
}

/// Holds what the derivation decides of `source`'s conditions against its
/// run, which exits with 0, and gives the edges it proves are never taken.
fn holds_in_the_run(name: &str, source: &[u8]) -> Vec<Untaken> {
    let held = held(source, 0).unwrap_or_else(|stop| panic!("{name}: {}", stop.0));
    assert_eq!(
        held.unmarked, 0,
        "{name}: edges with no block: {:?}",
        held.edges
    );
    assert_eq!(ends(source), Some(0), "{name} runs to its success");
    assert!(
        held.taken.is_empty(),
        "{name}: the run takes edges the checker proves are never taken: {:#?}",
        held.taken
    );
    held.edges
}

/// Whether `edges` has the edge of `condition` at `truth`.
fn decides(edges: &[Untaken], condition: &str, truth: bool) -> bool {
    edges
        .iter()
        .any(|edge| edge.condition == condition && edge.truth == truth)
}

fn case(id: &str) -> Vec<u8> {
    std::fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf")),
    )
    .unwrap_or_else(|_| panic!("{id} reads"))
}

fn next_case(id: &str) -> Vec<u8> {
    std::fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf")),
    )
    .unwrap_or_else(|_| panic!("{id} reads"))
}

/// [OP-5] The check rejects `source` at the `if` on `condition` because the
/// state decides it false, and the run agrees: with the condition's value
/// passed through a call that promises nothing, so that the test is no longer
/// decided, the program still exits with 0.
fn decided_false_in_the_run(name: &str, source: &[u8], condition: &str) {
    let text = std::str::from_utf8(source).expect("UTF-8");
    let failure = check(
        &[SourceInput::new("case.wf", source)],
        CompilerLimits::default(),
    )
    .expect_err("the condition is decided");
    assert_eq!(failure.rule_id(), Some("OP-5"), "{name}: {failure}");
    let rendered = failure.to_string();
    assert!(
        rendered.contains(&format!("\n  residual: {condition}\n  decided: False\n")),
        "{name}: {rendered}"
    );
    let test = format!("  if {condition} {{\n");
    assert_eq!(text.matches(&test).count(), 1, "{name}");
    let told = text.replace(
        &test,
        &format!("  let seen = {condition};\n  let told = same(value: seen);\n  if told {{\n"),
    );
    let run =
        format!("fn same(value: Bool) -> result: Bool pure {{\n  return value;\n}}\n\n{told}");
    assert_eq!(
        ends(run.as_bytes()),
        Some(0),
        "{name}: the run finds the condition true"
    );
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
    assert_eq!(
        ends_of("first == 3_u64", true),
        None,
        "the first condition holds"
    );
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
    decided_false_in_the_run("a page after an append", source, "captured^.len != 1_u64");
}

/// [REF-4, STATE-2] a segment's length and that of a reference to it after
/// an element write.
#[test]
fn a_segment_length_after_an_element_write_is_the_runs() {
    let edges = holds_in_the_run(
        "op4-pos-segment-place-measure-and-element-test-undecided",
        &next_case("op4-pos-segment-place-measure-and-element-test-undecided"),
    );
    for condition in [
        "storage.inner[0_u64].len != 2_u64",
        "arrays.inner[0_u64].len != 2_u64",
    ] {
        assert!(decides(&edges, condition, true), "{condition}: {edges:#?}");
    }
}

/// [STATE-1, STATE-4] a sum only one earlier branch computed is named at a
/// later fork by facts under that branch's condition alone. A later join
/// whose arms both compare the sum bounds it with no condition, by what each
/// arm states and not by what the earlier branch did: the run that skipped
/// that branch has a sum above the earlier bound.
#[test]
fn bounds_over_a_value_only_a_conditional_fact_names_agree_with_the_run() {
    let source = br#"fn sums(a: u64, b: u64, first: Bool, second: Bool) -> code: u8 pure {
  doc "Bound one sum by 5 in a branch that may be skipped, and by 200 or 150 in two that may not.";
  if first {
    let early = a +wrap b;
    if early > 5_u64 {
      return 9_u8;
    }
  }
  if second {
    let left = a +wrap b;
    if left > 200_u64 {
      return 8_u8;
    }
  } else {
    let right = a +wrap b;
    if right > 150_u64 {
      return 7_u8;
    }
  }
  let sum = a +wrap b;
  if sum > 200_u64 {
    return 6_u8;
  }
  if sum > 5_u64 {
    return 1_u8;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  doc "Skip the first branch with a sum above its bound.";
  let yes = True();
  let no = False();
  let code = sums(a: 60_u64, b: 40_u64, first: no, second: yes);
  if code != 1_u8 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    decided_false_in_the_run("a sum one branch computed", source, "sum > 200_u64");
}

/// The manifest's cases that run one file with no arrangement of the host,
/// each with its exit status.
fn run_cases() -> Vec<(String, i32)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance");
    let manifest =
        std::fs::read_to_string(root.join("manifest.jsonl")).expect("the manifest reads");
    manifest
        .lines()
        .filter(|line| !line.contains("\"arrange\":"))
        .filter_map(|line| {
            let id = line.split_once("\"id\":\"")?.1.split_once('"')?.0;
            // The object's keys stand in either order.
            let expect = line.split_once("\"expect\":{")?.1.split_once('}')?.0;
            if !expect.contains("\"kind\":\"run\"") {
                return None;
            }
            let exit = expect
                .split_once("\"exit\":")?
                .1
                .split(',')
                .next()?
                .trim()
                .parse();
            root.join(format!("cases/{id}.wf")).is_file().then(|| {
                (
                    id.to_owned(),
                    exit.unwrap_or_else(|_| panic!("{id} has an exit status")),
                )
            })
        })
        .collect()
}

/// [STATE-1] no condition the checker decides in a conformance case is decided against the case's
/// run.
#[test]
fn no_condition_the_checker_decides_is_contradicted_by_a_run() {
    let cases = run_cases();
    assert!(
        cases.len() > 500,
        "the manifest is read: {} cases",
        cases.len()
    );
    let results = crate::in_parallel(&cases, |(id, exit)| held(&case(id), *exit));
    let (mut deciding, mut edges, mut unmarked) = (0, 0, 0);
    let mut wrong = Vec::new();
    for ((id, _), result) in cases.iter().zip(results) {
        match result {
            Ok(held) => {
                deciding += usize::from(!held.edges.is_empty());
                edges += held.edges.len();
                unmarked += held.unmarked;
                if !held.taken.is_empty() {
                    wrong.push(format!("{id}: {:?}", held.taken));
                }
            }
            Err(stop) => wrong.push(format!("{id}: {}", stop.0)),
        }
    }
    println!(
        "{} cases, {deciding} with decided conditions, {edges} edges never taken, {unmarked} of them with no block to mark",
        cases.len()
    );
    assert!(deciding > 0, "the corpus has decided conditions");
    assert!(
        wrong.is_empty(),
        "a run takes an edge the checker proves is never taken:\n{}",
        wrong.join("\n")
    );
}
