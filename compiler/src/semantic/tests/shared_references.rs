//! [REF-1, REF-2, EFF-2, EFF-5] references that joins formed may name twice
//! as many places at each level of a descent. The structural checker judges
//! them on the graph that holds what the places share once, so its work grows
//! with the levels.

use super::{with_semantics, with_semantics_under};
use crate::semantic::places::sets::counted::{self, Work};
use crate::{RuleSet, SemanticOutcome, SemanticRule};

/// A function that writes both of its references.
const PUT: &str = "fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {\n  set first^ = 1_u64;\n  set second^ = 2_u64;\n  return unit;\n}\n\n";

/// The structs of a descent through one of two fields at each level, down to
/// `leaf`.
pub(super) fn field_types(levels: usize, leaf: &str) -> String {
    (1..=levels)
        .map(|level| {
            let below = if level == 1 {
                leaf.to_owned()
            } else {
                format!("T{}", level - 1)
            };
            format!("struct T{level} {{\n  a: {below};\n  b: {below};\n}}\n\n")
        })
        .collect()
}

/// The references `name` takes at each level of that descent.
pub(super) fn field_steps(levels: usize, name: &str) -> String {
    (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("  let {name}{level} = &{name}{above}^.a;\n  if n > {level}_u64 {{\n    set {name}{level} = &{name}{above}^.b;\n  }}\n")
        })
        .collect()
}

/// `body` below a reference `q0` that takes one of two fields at each level.
fn fields(levels: usize, leaf: &str, body: &str) -> String {
    let (types, steps) = (field_types(levels, leaf), field_steps(levels, "q"));
    format!(
        "{types}fn descents(root: &T{levels}, n: u64) -> result: unit writes(root) {{\n  let q{levels} = root;\n{steps}{body}  return unit;\n}}\n"
    )
}

/// An observation held through such a reference in an atomic statement whose
/// block writes beside it.
fn held(levels: usize) -> String {
    let types = field_types(levels, "u64");
    let steps = field_steps(levels, "q")
        .lines()
        .map(|line| format!("  {line}\n"))
        .collect::<String>();
    format!(
        "{types}struct State {{\n  top: T{levels};\n  visits: u64;\n}}\n\nfn observe(value: &u64) -> result: u64 reads(value) contract {{\n  requires held(value);\n}} {{\n  return value^;\n}}\n\nfn sample(state: &Shared<State>, n: u64) -> result: u64 reads(state) waits {{\n  atomic current = &state^ {{\n    set current^.visits = 1_u64;\n    let q{levels} = &current^.top;\n{steps}    let seen = observe(value: q0);\n    set current^.visits = 2_u64;\n    return seen;\n  }}\n}}\n"
    )
}

/// A use, after an append on the window `root`, of a reference to one of many
/// places of one of its slots.
fn windowed(levels: usize) -> String {
    let each = |text: &dyn Fn(usize) -> String| (0..levels).map(text).collect::<String>();
    let parameters = each(&|level| format!(", x{level}: u64, y{level}: u64"));
    let bounds =
        each(&|level| format!("  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n"));
    let steps = (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("  let p{level} = &p{above}^[x{level}];\n  if n > {level}_u64 {{\n    set p{level} = &p{above}^[y{level}];\n  }}\n")
        })
        .collect::<String>();
    let ty = format!("Slots<{}, 4>", nested(levels));
    format!(
        "fn elements(root: &{ty}, more: &{ty}, n: u64{parameters}, lo: u64) -> result: unit writes(root), writes(more) contract {{\n{bounds}  requires lo < root^.len;\n  requires more^.len <= 4_u64 - root^.len;\n}} {{\n  let p{levels} = &root^[lo];\n{steps}  append(destination: root, source: more);\n  set p0^ = 5_u64;\n  return unit;\n}}\n"
    )
}

fn nested(levels: usize) -> String {
    (0..levels).fold("u64".to_owned(), |inner, _| format!("Array<{inner}, 2>"))
}

/// `body` below references `p0` and, for `two`, `q0`, which take one of two
/// elements at each level below the elements `lo` and `hi` of `root`.
fn elements(levels: usize, two: bool, callee: &str, body: &str) -> String {
    let each = |text: &dyn Fn(usize) -> String| (0..levels).map(text).collect::<String>();
    let parameters = each(&|level| format!(", x{level}: u64, y{level}: u64"));
    let bounds =
        each(&|level| format!("  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n"));
    let descent = |name: &str, top: &str| {
        let steps = (0..levels)
            .rev()
            .map(|level| {
                let above = level + 1;
                format!("  let {name}{level} = &{name}{above}^[x{level}];\n  if n > {level}_u64 {{\n    set {name}{level} = &{name}{above}^[y{level}];\n  }}\n")
            })
            .collect::<String>();
        format!("  let {name}{levels} = &root^[{top}];\n{steps}")
    };
    let second = if two {
        descent("q", "hi")
    } else {
        String::new()
    };
    let ty = nested(levels + 1);
    let first = descent("p", "lo");
    format!(
        "{callee}fn elements(root: &{ty}, n: u64{parameters}, lo: u64, hi: u64) -> result: unit writes(root) contract {{\n{bounds}  requires lo < hi;\n  requires hi < 2_u64;\n}} {{\n{first}{second}{body}  return unit;\n}}\n"
    )
}

/// A function that writes one row of what `levels` levels hold.
fn reset(levels: usize) -> String {
    format!(
        "fn reset(row: &{}) -> result: unit writes(row) {{\n  set row^{} = 1_u64;\n  return unit;\n}}\n\n",
        nested(levels),
        "[0_u64]".repeat(levels)
    )
}

fn work(source: &str) -> Work {
    counted::take();
    with_semantics(source.as_bytes(), |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{source}\n{outcome:?}"
        );
    });
    counted::take()
}

/// Holds the checker's work on one shape to the levels of its descents: no
/// path is listed for a judgment, and two levels more meet at most two and a
/// half times the pairs of nodes.
fn grows_with_the_levels(name: &str, shape: impl Fn(usize) -> String) {
    let mut before: Option<Work> = None;
    for levels in [4, 6, 8] {
        let work = work(&shape(levels));
        eprintln!("{name}, {levels} levels: {work:?}");
        assert_eq!(work.own, 0, "{name}, {levels} levels: {work:?}");
        assert!(work.pairs > 0, "{name}, {levels} levels: {work:?}");
        // The active flow reads which places each body writes: those of both
        // descents and a few beside them, in each of the checker's two views.
        assert!(
            work.written <= 5 << levels,
            "{name}, {levels} levels: {work:?}"
        );
        if let Some(before) = before {
            assert!(
                2 * work.pairs <= 5 * before.pairs,
                "{name}, {levels} levels: {work:?} after {before:?} at two levels fewer"
            );
            assert!(
                2 * work.records <= 5 * before.records,
                "{name}, {levels} levels: {work:?} after {before:?} at two levels fewer"
            );
        }
        before = Some(work);
    }
}

/// A function whose references `p0` and below take one of two elements at each
/// level below `root^[hi]`, or below `root^[lo]` once `lo` no longer has the
/// value its row names. The places the row writes come first.
fn rewritten(levels: usize, callee: &str, body: &str) -> String {
    let each = |text: &dyn Fn(usize) -> String| (0..levels).map(text).collect::<String>();
    let parameters = each(&|level| format!(", x{level}: u64, y{level}: u64"));
    let bounds =
        each(&|level| format!("  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n"));
    // No row names a local's value, so the row to suggest stays short.
    let locals = each(&|level| format!("  let a{level} = x{level};\n  let b{level} = y{level};\n"));
    let steps = (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("  let p{level} = &p{above}^[a{level}];\n  if n > {level}_u64 {{\n    set p{level} = &p{above}^[b{level}];\n  }}\n")
        })
        .collect::<String>();
    let ty = nested(levels + 1);
    format!(
        "{callee}fn elements(root: &{ty}, n: u64{parameters}, lo: u64, hi: u64) -> result: unit writes(root[hi]), writes(root[lo]) contract {{\n{bounds}  requires lo < hi;\n  requires hi < 2_u64;\n}} {{\n{locals}  set lo = 0_u64;\n  let p{levels} = &root^[hi];\n  if n > 9_u64 {{\n    set p{levels} = &root^[lo];\n  }}\n{steps}{body}  return unit;\n}}\n"
    )
}

/// Holds the search for the place a refused write names to the levels.
fn finds_the_refused_place(name: &str, rule: SemanticRule, shape: impl Fn(usize) -> String) {
    let mut before: Option<Work> = None;
    for levels in [4, 6, 8] {
        let source = shape(levels);
        counted::take();
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::SourceIssue { issue, .. } = &outcome else {
                panic!("{source}\n{outcome:?}");
            };
            assert_eq!(issue.rule(), rule, "{source}\n{outcome:?}");
            let text = format!("{issue:?}");
            assert!(
                text.contains("`set lo = 0_u64;`"),
                "the repair names the write of the index: {text}"
            );
            assert!(
                !text.contains("root^[hi]"),
                "the row writes the places below `hi`: {text}"
            );
        });
        let work = counted::take();
        eprintln!("{name}, {levels} levels: {work:?}");
        // A row's text lists its own entries, which are few here.
        assert!(work.own <= 4, "{name}, {levels} levels: {work:?}");
        if let Some(before) = before {
            assert!(
                2 * work.pairs <= 5 * before.pairs,
                "{name}, {levels} levels: {work:?} after {before:?} at two levels fewer"
            );
        }
        before = Some(work);
    }
}

#[test]
fn a_refused_write_through_a_joined_reference_is_found_on_the_graph() {
    finds_the_refused_place("refused write", SemanticRule::Set1, |levels| {
        rewritten(levels, "", "  set p0^ = 5_u64;\n")
    });
}

#[test]
fn a_refused_element_write_through_a_joined_range_is_found_on_the_graph() {
    finds_the_refused_place("refused element", SemanticRule::Set1, |levels| {
        rewritten(
            levels,
            "",
            "  let run = &p1^[0_u64..1_u64];\n  set run^[0_u64] = 5_u64;\n",
        )
    });
}

#[test]
fn a_call_that_explains_a_row_is_found_on_the_graph() {
    let store = "fn store(value: &u64) -> result: unit writes(value) {\n  set value^ = 1_u64;\n  return unit;\n}\n\n";
    finds_the_refused_place("refused call", SemanticRule::Eff2, |levels| {
        rewritten(levels, store, "  store(value: p0);\n")
    });
}

/// Holds what the graph alone serves to the levels too: for these shapes the
/// active flow has no question to list.
fn asks_nothing(name: &str, shape: impl Fn(usize) -> String) {
    for levels in [4, 6, 8] {
        let work = work(&shape(levels));
        assert_eq!(work.questions, 0, "{name}, {levels} levels: {work:?}");
    }
}

#[test]
fn a_write_below_joined_fields_grows_with_its_levels() {
    let shape = |levels| fields(levels, "u64", "  set q0^ = 5_u64;\n");
    grows_with_the_levels("fields", shape);
    asks_nothing("fields", shape);
}

#[test]
fn a_write_below_joined_subscripts_grows_with_its_levels() {
    grows_with_the_levels("write", |levels| {
        elements(levels, false, "", "  set p0^ = 5_u64;\n")
    });
}

#[test]
fn a_call_with_two_joined_references_grows_with_their_levels() {
    grows_with_the_levels("call", |levels| {
        elements(levels, true, PUT, "  put(first: p0, second: q0);\n")
    });
}

#[test]
fn a_joined_reference_used_after_a_call_beside_it_grows_with_its_levels() {
    grows_with_the_levels("keep", |levels| {
        elements(
            levels,
            false,
            &reset(levels),
            "  reset(row: &root^[hi]);\n  set p0^ = 5_u64;\n",
        )
    });
}

#[test]
fn an_exchange_of_joined_references_grows_with_their_levels() {
    // The places may agree down to the leaf, whose two fields differ.
    let shape = |levels| {
        let more = format!("  let p{levels} = root;\n{}", field_steps(levels, "p"));
        let exchange = "  swap(first: &p0^.x, second: &q0^.y);\n";
        let pair = "struct Pair {\n  x: Box<u64>;\n  y: Box<u64>;\n}\n\n";
        format!(
            "{pair}{}",
            fields(levels, "Pair", &format!("{more}{exchange}"))
        )
    };
    grows_with_the_levels("exchange", shape);
    asks_nothing("exchange", shape);
}

#[test]
fn a_match_on_a_joined_reference_grows_with_its_levels() {
    let body = "  match q0^ {\n    None() => {\n    }\n    Some(value: item) => {\n      set item^ = 5_u64;\n    }\n  }\n";
    let shape = |levels| fields(levels, "Option<u64>", body);
    grows_with_the_levels("match", shape);
    asks_nothing("match", shape);
}

#[test]
fn a_payload_selected_through_a_joined_reference_grows_with_its_levels() {
    // The arm selects the payload again, through the reference and an alias.
    let body = "  let kept = q0;\n  match q0^ {\n    None() => {\n    }\n    Some(..) => {\n      let one = &q0^.Some.value;\n      let other = &kept^.Some.value;\n      set one^ = 5_u64;\n      set other^ = 6_u64;\n    }\n  }\n";
    let shape = |levels| fields(levels, "Option<u64>", body);
    grows_with_the_levels("payload", shape);
    asks_nothing("payload", shape);
}

#[test]
fn a_joined_reference_used_after_an_append_on_its_window_grows_with_its_levels() {
    grows_with_the_levels("window", windowed);
}

#[test]
fn an_observation_held_through_a_joined_reference_grows_with_its_levels() {
    grows_with_the_levels("held", held);
    asks_nothing("held", held);
}

#[test]
fn two_atomic_targets_through_joined_references_grow_with_their_levels() {
    // [SHARE-2] the statement compares the two handle places, which may agree
    // down to the leaf, whose two handles differ.
    let pair = "struct Pair {\n  x: Shared<u64>;\n  y: Shared<u64>;\n}\n\n";
    let shape = |levels| {
        let types = field_types(levels, "Pair");
        let (first, second) = (field_steps(levels, "p"), field_steps(levels, "q"));
        format!(
            "{pair}{types}fn pour(root: &T{levels}, n: u64) -> result: unit reads(root) waits {{\n  let p{levels} = root;\n{first}  let q{levels} = root;\n{second}  atomic source = &p0^.x, target = &q0^.y {{\n    set target^ = target^ +wrap source^;\n  }}\n  return unit;\n}}\n"
        )
    };
    grows_with_the_levels("atomic", shape);
    asks_nothing("atomic", shape);
}

#[test]
fn an_update_through_a_joined_reference_grows_with_its_levels() {
    // [OP-12, OWN-1] a later argument is compared with the places the update
    // took its value from.
    let bumped = "fn bumped(current: Box<u64>, by: u64) -> result: Box<u64> pure {\n  set current.inner = current.inner +wrap by;\n  return move current;\n}\n\nstruct Pair {\n  x: Box<u64>;\n  y: Box<u64>;\n}\n\n";
    let shape = |levels| {
        let update = "  set q0^.x = bumped(current: move q0^.x, by: q0^.y.inner);\n";
        format!("{bumped}{}", fields(levels, "Pair", update))
    };
    grows_with_the_levels("update", shape);
    asks_nothing("update", shape);
}

/// [REF-1] under the draft's rules a loop header takes one place for each root
/// from the places a rebound reference enters with, so it lists one at every
/// depth of a descent, where the active rules list each place.
#[test]
fn a_loop_header_lists_one_place_of_a_descent_under_the_drafts_rules() {
    let body = "  for (i in 0_u64..n) {\n    set q0^ = i;\n    set q0 = &q1^.a;\n  }\n";
    for (rule_set, levels, listed) in [
        (RuleSet::Draft, 6, 1),
        (RuleSet::Draft, 9, 1),
        // The count sees a list.
        (RuleSet::Active, 6, 64),
    ] {
        let source = fields(levels, "u64", body);
        counted::take();
        with_semantics_under(source.as_bytes(), rule_set, |outcome| {
            assert!(
                matches!(outcome, SemanticOutcome::Complete(_)),
                "{source}\n{outcome:?}"
            );
        });
        let work = counted::take();
        assert_eq!(work.header, listed, "{rule_set:?}, {levels} levels: {work:?}");
    }
}

/// [REF-1, REF-2, PRE-1] a loop header that joins two entering places to one
/// cover ends a reference to a third place below it, for the places a holder
/// names and for the key sets it follows. The active rules keep both entering
/// places, so they accept both programs until the switch. The ledger holds the
/// first program's verdict under the draft's rules alone, and no case for key
/// sets.
#[test]
fn a_third_place_ends_at_a_header_entered_on_two_only_under_the_drafts_rules() {
    let named = include_str!(
        "../../../../tests/conformance/next/cases/ref2-neg-loop-entered-on-two-fields-covers-a-third.wf"
    );
    let followed = "const names: Array<u8, 2> =[97_u8, 98_u8];\n\nstruct Keys {\n  a: KeySet;\n  b: KeySet;\n  c: KeySet;\n}\n\nfn count(m: &ConcurrentHashMap<u8>, keys: &Keys, pick: Bool) -> result: u64 reads(m), reads(keys.a), reads(keys.b), writes(keys.c) {\n  let chosen = &m^[keys^.a];\n  if pick {\n    set chosen = &m^[keys^.b];\n  }\n  for (i in 0_u64..2_u64) {\n    set chosen = &m^[keys^.a];\n  }\n  key_set_insert(keys: &keys^.c, key: &names[0_u64..1_u64]);\n  return chosen^.len;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    for source in [named, followed] {
        with_semantics_under(source.as_bytes(), RuleSet::Active, |outcome| {
            assert!(matches!(outcome, SemanticOutcome::Complete(_)), "{source}\n{outcome:?}");
        });
        with_semantics_under(source.as_bytes(), RuleSet::Draft, |outcome| {
            let SemanticOutcome::SourceIssue { issue, .. } = &outcome else {
                panic!("{source}\n{outcome:?}");
            };
            assert_eq!(issue.rule(), SemanticRule::Ref2, "{source}\n{outcome:?}");
        });
    }
}
