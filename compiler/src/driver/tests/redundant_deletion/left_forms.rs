//! [OP-5, TYPE-6, FN-11] what a deletion leaves is an admitted form: no name
//! the kept branch's block declares is declared twice, and every statement the
//! deletion leaves unreachable is listed for a person to delete.

use super::delays::{choose, listed, request_all};
use super::{
    SourceInput, applied, canonical, deletes_to, node_at, one, pin_decided, program, spelled,
    test_repair, text, unreachable_at, with_main,
};
use crate::diagnostic_repairs::redundant::{RedundantWords, redundant_fix};
use crate::semantic::kernel::redundancy::Change;
use crate::syntax::grammar::Production;

const TEST: &str = "if x < 9_u64";

/// [OP-5, TYPE-6] a name of the kept branch's block that a later statement of
/// the enclosing block declares, at any depth and by any form, or that the
/// `let` taking the branch's value declares: the test is listed and left.
#[test]
fn a_kept_branch_whose_name_competes_is_listed_and_left() {
    for (name, body) in [
        (
            "later-let.wf",
            "  if x < 9_u64 {\n    let y = 1_u64;\n  }\n  let y = x;\n",
        ),
        (
            "nested-let.wf",
            "  if x < 9_u64 {\n    let y = 1_u64;\n  }\n  if x < 2_u64 {\n    let y = x;\n  }\n",
        ),
        (
            "counted.wf",
            "  if x < 9_u64 {\n    let i = 1_u64;\n  }\n  let y = x;\n  for (i in 0_u64..2_u64) {\n    set y = i;\n  }\n",
        ),
        (
            "arm-binder.wf",
            "  if x < 9_u64 {\n    let v = 1_u64;\n  }\n  let maybe = Some<u64>(value: x);\n  match maybe {\n    Some(value: v) => {\n      let low = v;\n    }\n    None() => {\n    }\n  }\n",
        ),
        (
            "invariant.wf",
            "  if x < 9_u64 {\n    invariant low: x <= 8_u64;\n  }\n  invariant low: x <= 9_u64;\n",
        ),
        (
            "value-later.wf",
            "  let r = if x < 9_u64 {\n    let y = x;\n    give y;\n  } else {\n    give 1_u64;\n  }\n  let y = r;\n",
        ),
        (
            "value-own-name.wf",
            "  let r = if x < 9_u64 {\n    let r = x;\n    give r;\n  } else {\n    give 1_u64;\n  }\n",
        ),
    ] {
        listed(name, &choose(body), TEST);
    }
    let pair = "struct Pair {\n  first: u64;\n  second: u64;\n}\n\n";
    listed(
        "destructured.wf",
        &format!(
            "{pair}{}",
            choose(
                "  if x < 9_u64 {\n    let pair = Pair(first: x, second: x);\n    let Pair(first: y, second: rest) = pair;\n  }\n  let y = x;\n"
            )
        ),
        TEST,
    );
}

/// [OP-5, TYPE-6] what keeps a deletion one: a name an inner block of the kept
/// branch declares, a later link's, which stays in its block, and one spelling
/// in the two domains, a value and an invariant.
#[test]
fn a_name_that_does_not_compete_leaves_its_test_deleted() {
    for (name, written, expected) in [
        (
            "inner-block.wf",
            "  if x < 9_u64 {\n    if x < 2_u64 {\n      let y = 1_u64;\n    }\n  }\n  let y = x;\n",
            "  if x < 2_u64 {\n    let y = 1_u64;\n  }\n  let y = x;\n",
        ),
        (
            "later-link.wf",
            "  if x < 2_u64 {\n    let low = x;\n  } else if x < 9_u64 {\n    let y = 1_u64;\n  }\n  let y = x;\n",
            "  if x < 2_u64 {\n    let low = x;\n  } else {\n    let y = 1_u64;\n  }\n  let y = x;\n",
        ),
        (
            "two-domains.wf",
            "  if x < 9_u64 {\n    invariant y: x <= 8_u64;\n  }\n  let y = x;\n",
            "  invariant y: x <= 8_u64;\n  let y = x;\n",
        ),
    ] {
        let outcome = deletes_to(name, &choose(written), "OP-5", &choose(expected));
        assert!(
            outcome.undeleted.is_empty(),
            "{name}: {:?}",
            outcome.undeleted
        );
    }
}

/// [DIAG-5, OP-5] the repair of a competing name, alone in a statement and a
/// value, and its words beside a release at the branch's end.
#[test]
fn the_repairs_of_a_competing_name_are_pinned() {
    fn render<'a>(
        condition: &'a str,
        value: bool,
        competing: &'a [&'a str],
        changes: &'a [Change],
    ) -> String {
        redundant_fix(
            RedundantWords::Decided {
                condition,
                keep: true,
                later: false,
                value,
                several: false,
                competing,
                changes,
            },
            &[],
        )
    }
    pin_decided(
        "later-let.wf",
        &choose("  if x < 9_u64 {\n    let y = 1_u64;\n  }\n  let y = x;\n"),
        |condition| render(condition, false, &["y"], &[]),
        "`x < 9_u64` always holds here, and deleting the test alone would declare `y` twice: rename `y` throughout the then branch; then delete the test and its else branch",
        &choose("  let low = 1_u64;\n  let y = x;\n"),
    );
    pin_decided(
        "value-own-name.wf",
        &choose(
            "  let r = if x < 9_u64 {\n    let r = x;\n    give r;\n  } else {\n    give 1_u64;\n  }\n",
        ),
        |condition| render(condition, true, &["r"], &[]),
        "`x < 9_u64` always holds here, and deleting the test alone would declare `r` twice: rename `r` throughout the then branch; then delete the test and its else branch, move the then branch's other statements in front of the `let`, and bind the `let` to what the branch delivers",
        &choose("  let kept = x;\n  let r = kept;\n"),
    );
    assert_eq!(
        render("x < 9_u64", false, &["y", "z"], &[Change::BlockEnd]),
        "`x < 9_u64` always holds here, and deleting the test alone would declare `y`, `z` twice and delay the releases and joins at the then branch's end: rename `y`, `z` throughout the then branch; then move the then branch's statements in front of the `if`, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`; then delete the test and its else branch"
    );
}

/// [DIAG-3] every redundant rejection of the unit given at once, two tests
/// whose branches declare one name are not both deleted: a round deletes the
/// later one, and the earlier is listed, or is deleted a round later where the
/// other's name went with its dead branch. A test nested in another meets the
/// outer block's names once the outer test is gone.
#[test]
fn of_two_tests_whose_names_compete_one_is_deleted() {
    for (name, written, expected, rounds, undeleted) in [
        (
            "both-kept.wf",
            "  if x < 9_u64 {\n    let y = 1_u64;\n  }\n  if x < 10_u64 {\n    let y = 2_u64;\n  }\n",
            "  if x < 9_u64 {\n    let y = 1_u64;\n  }\n  let y = 2_u64;\n",
            1,
            Some("if x < 9_u64"),
        ),
        (
            "one-dead.wf",
            "  if x < 9_u64 {\n    let y = 1_u64;\n  }\n  if x >= 9_u64 {\n    let y = 2_u64;\n  }\n",
            "  let y = 1_u64;\n",
            2,
            None,
        ),
        (
            "nested.wf",
            "  if x < 9_u64 {\n    if x < 10_u64 {\n      let y = 1_u64;\n    }\n  }\n  let y = x;\n",
            "  if x < 10_u64 {\n    let y = 1_u64;\n  }\n  let y = x;\n",
            1,
            Some("if x < 10_u64"),
        ),
    ] {
        let source = canonical(&with_main(&choose(written)));
        let outcome = request_all(name, &source);
        assert!(outcome.rejection.is_none(), "{name}");
        assert_eq!(
            text(&outcome.sources[0]),
            canonical(&with_main(&choose(expected))),
            "{name}"
        );
        assert_eq!(outcome.rounds, rounds, "{name}");
        let undeleted = undeleted.map(|test| format!("{name}: {test}"));
        assert_eq!(
            outcome.undeleted,
            undeleted.into_iter().collect::<Vec<_>>(),
            "{name}"
        );
    }
}

/// [FN-11, OP-5] the statements a deletion leaves unreachable are listed
/// wherever they stand, and with them deleted too the form is admitted: after
/// a loop only the dead branch left, after an outer `if` only the dead branch
/// completed, and after a kept `return` whose block declares a name they
/// declare again.
#[test]
fn every_statement_a_deletion_leaves_unreachable_is_listed() {
    for (name, test, keep, body, unreachable) in [
        (
            "loop.wf",
            "if x >= 9_u64",
            false,
            "  let y = x;\n  loop {\n    if x >= 9_u64 {\n      break;\n    }\n    set y = 1_u64;\n  }\n  let z = y;\n",
            vec!["let z = y;", "return x;"],
        ),
        (
            "outer-if.wf",
            TEST,
            true,
            "  if x < 2_u64 {\n    if x < 9_u64 {\n      return 1_u64;\n    }\n  } else {\n    return 2_u64;\n  }\n",
            vec!["return x;"],
        ),
        (
            "returning.wf",
            TEST,
            true,
            "  if x < 9_u64 {\n    let y = 1_u64;\n    return y;\n  }\n  let y = x;\n",
            vec!["let y = x;", "return x;"],
        ),
    ] {
        let source = canonical(&with_main(&choose(body)));
        let first = program(&[SourceInput::new(name, source.as_bytes())])
            .expect_err("the source is rejected");
        assert_eq!(first.rule_id(), Some("OP-5"), "{name}: {first}");
        let inputs = [SourceInput::new(name, source.as_bytes())];
        let site = node_at(&inputs, 0, test, Production::IfStmt);
        let repair = test_repair(&inputs, &program, site, keep);
        let found = repair
            .then_unreachable
            .iter()
            .map(|span| spelled(&inputs, *span))
            .collect::<Vec<_>>();
        assert_eq!(found, unreachable, "{name}");
        applied(name, &inputs, &repair);
        let outcome = one(name, source.as_bytes());
        assert_eq!(outcome.rounds, 1, "{name}");
        assert!(
            outcome.undeleted.is_empty(),
            "{name}: {:?}",
            outcome.undeleted
        );
        let lines = unreachable
            .iter()
            .map(|statement| format!("{name}: {statement}"))
            .collect::<Vec<_>>();
        assert_eq!(outcome.unreachable, lines, "{name}");
        // Names are judged before reachability, so the third stops there.
        if name != "returning.wf" {
            assert_eq!(
                unreachable_at(&outcome).as_deref(),
                unreachable.first().copied(),
                "{name}"
            );
        }
    }
}
