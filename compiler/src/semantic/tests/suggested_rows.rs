//! [EFF-2, DIAG-1] the row a rejection suggests for a body that reads and
//! writes through references that joins formed. Such a reference names twice
//! as many paths at each level of a descent; the suggestion lists them while
//! they are few and otherwise names each access by the longest common
//! beginning of its paths, so its text does not grow with the levels.

use super::shared_references::{field_steps, field_types};
use super::with_semantics;
use crate::semantic::places::sets::counted;
use crate::{CompilerLimits, SemanticIssueKind, SemanticOutcome, SemanticRule, SourceInput};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// A callee whose row writes its reference: [SET-1] refuses a write in place
/// that the declared row does not cover, and [EFF-2] judges a callee's.
const PUT: &str = "fn put(value: &u64) -> result: unit writes(value) {\n  set value^ = 1_u64;\n  return unit;\n}\n\n";

/// What an EFF-2 rejection says: the row it suggests, its fix, and what the
/// declared row lacks and has too much.
#[derive(Debug)]
struct Refused {
    expected: Option<String>,
    fix: Option<String>,
    missing: Vec<String>,
    extra: Vec<String>,
    /// Paths the structural checker listed for it.
    listed: usize,
}

fn refused(source: &str) -> Refused {
    counted::take();
    with_semantics(source.as_bytes(), |outcome| {
        let listed = counted::take().own;
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("expected an EFF-2 rejection of\n{source}\n{outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Eff2, "{source}\n{issue:?}");
        let SemanticIssueKind::EffectMismatch {
            expected_row,
            mechanical_fix,
            missing,
            extra,
            ..
        } = issue.kind()
        else {
            panic!("unexpected kind {:?}", issue.kind());
        };
        Refused {
            expected: expected_row.clone(),
            fix: mechanical_fix.clone(),
            missing: missing.clone(),
            extra: extra.clone(),
            listed,
        }
    })
}

fn accepted(source: &str) {
    with_semantics(source.as_bytes(), |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{source}\n{outcome:?}"
        );
    });
}

/// The row suggested for `source`, whose declared row is `ROW`, in place of
/// `declared`: declaring it is accepted.
fn applied(source: &str, declared: &str) -> String {
    let refused = refused(&source.replace("ROW", declared));
    let expected = refused
        .expected
        .unwrap_or_else(|| panic!("{declared}: no row\n{source}"));
    accepted(&source.replace("ROW", &expected));
    expected
}

/// The references `q` takes, four columns further in.
fn inner_steps(levels: usize) -> String {
    field_steps(levels, "q")
        .lines()
        .map(|line| format!("    {line}\n"))
        .collect()
}

/// The types of descents of `levels` levels from two fields `x` and `y` of a
/// root that holds a `pad` beside them.
fn types(levels: usize) -> String {
    format!(
        "{}struct Root {{\n  x: T{levels};\n  y: T{levels};\n  pad: u64;\n}}\n\n{PUT}",
        field_types(levels, "u64")
    )
}

/// A function `probe` over that root whose references `q0` and `p0` take one
/// of two fields at each level below `x` and `y`, and `body`.
fn probe(levels: usize, body: &str) -> String {
    format!(
        "{}fn probe(root: &Root, n: u64) -> result: unit ROW {{\n  let q{levels} = &root^.x;\n{}  let p{levels} = &root^.y;\n{}{body}  return unit;\n}}\n{MAIN}",
        types(levels),
        field_steps(levels, "q"),
        field_steps(levels, "p"),
    )
}

/// A suggestion for each access of more paths than are listed names it by
/// one entry, and neither its text nor the paths listed for it grow with the
/// levels.
#[test]
fn a_suggested_row_does_not_grow_with_the_levels() {
    for (body, row) in [
        ("  put(value: q0);\n", "writes(root.x)"),
        (
            "  let seen = p0^;\n  put(value: q0);\n",
            "reads(root.y), writes(root.x)",
        ),
    ] {
        for levels in [7, 9, 11] {
            let refused = refused(&probe(levels, body).replace("ROW", "pure"));
            eprintln!("{row} at {levels} levels: {} listed", refused.listed);
            assert_eq!(refused.expected.as_deref(), Some(row), "{levels} levels");
            assert_eq!(refused.missing, row.split(", ").collect::<Vec<_>>());
            assert_eq!(refused.extra, [""; 0]);
            assert!(
                refused.listed <= 8,
                "{levels} levels: {} listed",
                refused.listed
            );
        }
    }
}

/// Sixty-four paths are named one by one, in the order a row's entries have,
/// and one more path makes one entry of all.
#[test]
fn sixty_four_paths_are_listed_and_one_more_is_not() {
    let source = probe(6, "MORE  put(value: q0);\n");
    let listed = (0..64)
        .map(|path| {
            let fields = (0..6)
                .rev()
                .map(|bit| if path >> bit & 1 == 0 { ".a" } else { ".b" })
                .collect::<String>();
            format!("writes(root.x{fields})")
        })
        .collect::<Vec<_>>();
    let exact = refused(&source.replace("MORE", "").replace("ROW", "pure"));
    assert_eq!(exact.expected, Some(listed.join(", ")));
    assert_eq!(exact.missing, listed);
    let more = "  if n > 90_u64 {\n    set q0 = &root^.pad;\n  }\n";
    let folded = refused(&source.replace("MORE", more).replace("ROW", "pure"));
    assert_eq!(folded.expected.as_deref(), Some("writes(root)"));
    assert_eq!(folded.missing, ["writes(root)"]);
}

/// The limit counts only the paths that no entry of a single access covers:
/// two writes that cover a descent's every path stay the whole row.
#[test]
fn entries_of_single_accesses_cover_the_paths_of_a_joined_one() {
    let fill = "fn fill(value: &T6, other: T6) -> result: unit writes(value) {\n  set value^ = other;\n  return unit;\n}\n\n";
    let body = "  let seen = q0^;\n  let whole = root^.y.a;\n  fill(value: &root^.x.a, other: whole);\n  fill(value: &root^.x.b, other: whole);\n";
    let source = format!("{fill}{}", probe(7, body));
    assert_eq!(
        applied(&source, "pure"),
        "reads(root.y.a), writes(root.x.a), writes(root.x.b)"
    );
}

/// Declaring what a rejection suggests is accepted: from no row, from one
/// that covers a part or has an entry too much, for reads beside writes, for
/// writes in place, and for places inside a payload or below a subscript.
/// The entries a declared row has already stay in it where the body exhibits
/// them.
#[test]
fn a_row_of_common_beginnings_is_accepted() {
    let called = probe(7, "  put(value: q0);\n");
    assert_eq!(applied(&called, "pure"), "writes(root.x)");
    let write = probe(7, "  set q0^ = 1_u64;\n");
    assert_eq!(
        applied(&write, "reads(root.pad), writes(root.x)"),
        "writes(root.x)"
    );
    let read = probe(7, "  let seen = q0^;\n");
    assert_eq!(applied(&read, "reads(root.x.a)"), "reads(root.x)");
    let both = probe(7, "  let seen = q0^;\n  let other = p0^;\n");
    assert_eq!(
        applied(&both, "reads(root.x)"),
        "reads(root.x), reads(root.y)"
    );
    assert_eq!(
        applied(&both, "reads(root.x.a), reads(root.x.b)"),
        "reads(root.x.a), reads(root.x.b), reads(root.y)"
    );
    let mixed = probe(
        7,
        "  let seen = p0^;\n  put(value: q0);\n  let again = q0^;\n",
    );
    assert_eq!(applied(&mixed, "pure"), "reads(root.y), writes(root.x)");

    let steps = field_steps(7, "q");
    let types = field_types(7, "u64");
    let payload = format!(
        "{types}{PUT}enum Slot {{\n  Empty();\n  Full(top: T7);\n}}\n\nfn probe(slot: &Slot, n: u64) -> result: unit ROW {{\n  match slot^ {{\n    Empty() => {{\n      return unit;\n    }}\n    Full(top: filled) => {{\n      let q7 = filled;\n{}      put(value: q0);\n      return unit;\n    }}\n  }}\n}}\n{MAIN}",
        inner_steps(7)
    );
    assert_eq!(
        applied(&payload, "pure"),
        "reads(slot), writes(slot.Full.top)"
    );
    let element = format!(
        "{types}{PUT}fn probe(all: &Array<T7, 4>, i: u64, n: u64) -> result: unit ROW contract {{\n  requires i < 4_u64;\n}} {{\n  let q7 = &all^[i];\n{steps}  put(value: q0);\n  return unit;\n}}\n{MAIN}"
    );
    assert_eq!(applied(&element, "pure"), "writes(all[i])");
}

/// [OP-4] where a call's row removed a bound that the callee's own effects
/// would keep, the repair names the row of the callee's body while it lists
/// it; a row that names several of its paths by one entry is wider than the
/// body, and is not offered.
#[test]
fn a_folded_row_is_not_offered_as_the_row_a_body_exhibits() {
    let text = |levels: usize| {
        let source = format!(
            "{}struct Ctx {{\n  blocks: Box<Slots<u64>>;\n  top: T{levels};\n}}\n\nfn bump(context: &Ctx, n: u64) -> result: unit writes(context) {{\n  let q{levels} = &context^.top;\n{}  set q0^ = 1_u64;\n  return unit;\n}}\n\nfn after(context: &Ctx, at: u64) -> result: u64 writes(context) {{\n  if at < context^.blocks.inner.len {{\n    bump(context: context, n: at);\n    let found = context^.blocks.inner[at];\n    return found;\n  }}\n  return 0_u64;\n}}\n{MAIN}",
            field_types(levels, "u64"),
            field_steps(levels, "q"),
        );
        let failure = crate::check(
            &[SourceInput::new("bounds.wf", source.as_bytes())],
            CompilerLimits::default(),
        )
        .expect_err("the bound is not proved");
        assert_eq!(failure.rule_id(), Some("OP-4"), "{failure}");
        failure.to_string()
    };
    let offered = "the paths its body accesses";
    let few = text(2);
    assert!(
        few.contains(offered) && few.contains("writes(context.top.a.a), writes(context.top.a.b)"),
        "{few}"
    );
    let (seven, nine) = (text(7), text(9));
    assert!(
        !seven.contains(offered) && !nine.contains(offered),
        "{seven}"
    );
    assert!(
        seven.contains("state equality of the entry and exit values"),
        "{seven}"
    );
    // Only line numbers and the like differ.
    assert!(
        seven.len().abs_diff(nine.len()) <= 16,
        "{} and {} bytes",
        seven.len(),
        nine.len()
    );
}

/// A row for a recursion whose accesses have many paths is found and
/// published: where the calls pass the root on unchanged, whether the body
/// writes or reads through the descent.
#[test]
fn a_recursion_on_its_own_root_gets_a_row_that_does_not_grow() {
    for (access, row) in [
        ("  put(value: q0);\n", "writes(root.x)"),
        ("  let seen = q0^;\n", "reads(root.x)"),
    ] {
        for levels in [7, 9, 11] {
            let source = format!(
                "{}fn walk(root: &Root, n: u64) -> result: unit ROW {{\n  let q{levels} = &root^.x;\n{}{access}  return walk(root: root, n: n);\n}}\n{MAIN}",
                types(levels),
                field_steps(levels, "q"),
            );
            let refused = refused(&source.replace("ROW", "pure"));
            eprintln!("{row} at {levels} levels: {} listed", refused.listed);
            assert_eq!(refused.expected.as_deref(), Some(row), "{levels} levels");
            assert_eq!(refused.missing, [row], "{levels} levels");
            assert!(
                refused.listed <= 40,
                "{levels} levels: {} listed",
                refused.listed
            );
            if levels == 7 {
                accepted(&source.replace("ROW", row));
            }
        }
    }
}

/// A recursion that writes one field itself and passes on only the reference
/// a descent forms, with `more` done to that reference before.
fn stamp(levels: usize, more: &str) -> String {
    format!(
        "{}{PUT}struct Node {{\n  f: u64;\n  top: T{levels};\n}}\n\nenum Slot {{\n  Empty();\n  Full(node: Box<Node>);\n}}\n\nfn stamp(root: &Slot, n: u64) -> result: unit ROW {{\n  match root^ {{\n    Empty() => {{\n      return unit;\n    }}\n    Full(node: filled) => {{\n      put(value: &filled^.inner.f);\n      let q{levels} = &filled^.inner.top;\n{}{more}      return stamp(root: q0, n: n);\n    }}\n  }}\n}}\n{MAIN}",
        field_types(levels, "Slot"),
        inner_steps(levels),
    )
}

/// The same where the calls pass on what the descent forms, whose paths grow
/// with each call. The entry that also answers for reads is missing first.
/// Both a direct recursive call and one after a read must give the same
/// finite row even when the possible paths exceed the listing limit.
#[test]
fn a_recursion_on_a_joined_reference_gets_a_row_that_does_not_grow() {
    let row = "reads(root), writes(root.Full.node.inner.f), writes(root.Full.node.inner.top)";
    let seen = "      match q0^ {\n        Empty() => {\n        }\n        Full(node: below) => {\n          let seen = below^.inner.f;\n        }\n      }\n";
    for more in ["", seen] {
        for levels in [7, 8] {
            let source = stamp(levels, more);
            let refused = refused(&source.replace("ROW", "pure"));
            eprintln!("{levels} levels: {} listed", refused.listed);
            assert_eq!(refused.expected.as_deref(), Some(row), "{levels} levels");
            let missing = [
                "reads(root)",
                "writes(root.Full.node.inner.top)",
                "writes(root.Full.node.inner.f)",
            ];
            assert_eq!(refused.missing, missing);
            assert!(
                refused.listed <= 40,
                "{levels} levels: {} listed",
                refused.listed
            );
            if levels == 7 {
                accepted(&source.replace("ROW", row));
            }
        }
    }
}

/// Where the row of common beginnings makes the recursion's own call overlap
/// [EFF-5], no row and no repair is published, and what the declared row
/// lacks is named all the same.
#[test]
fn a_recursive_row_that_a_call_refuses_is_withheld() {
    let source = |levels: usize| {
        format!(
            "{}{PUT}struct Part {{\n  top: T{levels};\n  more: u64;\n  side: u64;\n}}\n\nstruct Root {{\n  part: Part;\n}}\n\nfn walk(root: &Root, other: &u64, n: u64) -> result: unit pure {{\n  let q{levels} = &root^.part.top;\n{}  if n > 90_u64 {{\n    set q0 = &root^.part.more;\n  }}\n  let seen = other^;\n  put(value: q0);\n  return walk(root: root, other: &root^.part.side, n: n);\n}}\n{MAIN}",
            field_types(levels, "u64"),
            field_steps(levels, "q"),
        )
    };
    let few = refused(&source(2));
    assert!(
        few.expected
            .is_some_and(|row| row.contains("writes(root.part.more)"))
    );
    let many = refused(&source(7));
    assert_eq!((&many.expected, &many.fix), (&None, &None), "{many:?}");
    assert_eq!(many.missing, ["reads(other)", "writes(root.part)"]);
}

/// A joined reference that no function of the recursion reads or writes
/// through changes no row.
#[test]
fn a_joined_reference_the_recursion_never_uses_adds_nothing() {
    let source = format!(
        "{}fn walk(root: &Root, spare: &u64, n: u64) -> result: unit ROW {{\n  let q7 = &root^.x;\n{}  put(value: &root^.pad);\n  return walk(root: root, spare: q0, n: n);\n}}\n{MAIN}",
        types(7),
        field_steps(7, "q"),
    );
    assert_eq!(applied(&source, "pure"), "writes(root.pad)");
}

/// A function of a recursion whose own row covers what it does is not the
/// one refused, nor asked to change.
#[test]
fn a_row_that_covers_a_joined_access_is_not_blamed() {
    let source = format!(
        "{}fn exact(root: &Root, n: u64) -> result: unit writes(root.x) {{\n  let q7 = &root^.x;\n{}  set q0^ = 1_u64;\n  return other(root: root, n: n);\n}}\n\nfn other(root: &Root, n: u64) -> result: unit ROW {{\n  return exact(root: root, n: n);\n}}\n{MAIN}",
        types(7),
        field_steps(7, "q"),
    );
    let refused = refused(&source.replace("ROW", "pure"));
    assert_eq!(refused.expected.as_deref(), Some("writes(root.x)"));
    assert!(
        refused.fix.is_some_and(|fix| !fix.contains("also declare")),
        "only the row of `other` changes"
    );
    accepted(&source.replace("ROW", "writes(root.x)"));
}

/// The sixty-four paths below `root.x` that a descent of six levels names.
fn sixty_four() -> Vec<String> {
    (0..64)
        .map(|path| {
            let fields = (0..6)
                .rev()
                .map(|bit| if path >> bit & 1 == 0 { ".a" } else { ".b" })
                .collect::<String>();
            format!("root.x{fields}")
        })
        .collect()
}

/// A path that a body both reads and writes is one path: a descent of
/// sixty-four that is read and then written is within the limit, and its row
/// is the one [EFF-1] asks for, a `writes` entry for each.
#[test]
fn a_path_read_and_written_counts_once() {
    let writes = sixty_four()
        .iter()
        .map(|path| format!("writes({path})"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = probe(6, "  let seen = q0^;\n  put(value: q0);\n");
    assert_eq!(applied(&source, "pure"), writes);
}

/// The same for a recursion on its own root.
#[test]
fn a_path_a_recursion_reads_and_writes_counts_once() {
    let writes = sixty_four()
        .iter()
        .map(|path| format!("writes({path})"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        "{}fn walk(root: &Root, n: u64) -> result: unit ROW {{\n  let q6 = &root^.x;\n{}  let seen = q0^;\n  put(value: q0);\n  return walk(root: root, n: n);\n}}\n{MAIN}",
        types(6),
        field_steps(6, "q"),
    );
    assert_eq!(applied(&source, "pure"), writes);
}

/// Two payload fields of one variant share only the enum's own path, a step
/// into a box shares the box's content, and reads of two parameters share
/// nothing: each access past the limit has the entry its own paths begin
/// with, and declaring the row is accepted.
#[test]
fn a_common_beginning_above_a_payload_a_box_or_a_parameter_is_accepted() {
    let types = field_types(7, "u64");
    let steps = field_steps(7, "q");
    let payload = format!(
        "{types}{PUT}enum Slot {{\n  Empty();\n  Full(one: T7, two: T7);\n}}\n\nfn probe(slot: &Slot, n: u64) -> result: unit ROW {{\n  match slot^ {{\n    Empty() => {{\n      return unit;\n    }}\n    Full(one: first, two: second) => {{\n      let q7 = first;\n      if n > 50_u64 {{\n        set q7 = second;\n      }}\n{}      put(value: q0);\n      return unit;\n    }}\n  }}\n}}\n{MAIN}",
        inner_steps(7)
    );
    assert_eq!(applied(&payload, "pure"), "writes(slot)");
    let boxed = format!(
        "{types}{PUT}struct Held {{\n  one: T7;\n  two: T7;\n  pad: u64;\n}}\n\nfn probe(whole: &Box<Held>, n: u64) -> result: unit ROW {{\n  let q7 = &whole^.inner.one;\n  if n > 50_u64 {{\n    set q7 = &whole^.inner.two;\n  }}\n{steps}  put(value: q0);\n  let seen = whole^.inner.pad;\n  return unit;\n}}\n{MAIN}"
    );
    assert_eq!(applied(&boxed, "pure"), "writes(whole.inner)");
    let apart = format!(
        "{types}{PUT}fn probe(one: &T7, two: &T7, n: u64) -> result: unit ROW {{\n  let q7 = one;\n  if n > 50_u64 {{\n    set q7 = two;\n  }}\n{steps}  let seen = q0^;\n  return unit;\n}}\n{MAIN}"
    );
    assert_eq!(applied(&apart, "pure"), "reads(one), reads(two)");
    let elements = format!(
        "{types}{PUT}fn probe(all: &Array<T7, 4>, i: u64, j: u64, n: u64) -> result: unit ROW contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n}} {{\n  let q7 = &all^[i];\n  if n > 50_u64 {{\n    set q7 = &all^[j];\n  }}\n{steps}  put(value: q0);\n  return unit;\n}}\n{MAIN}"
    );
    assert_eq!(applied(&elements, "pure"), "writes(all)");
}
