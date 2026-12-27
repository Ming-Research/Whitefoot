//! The repairs that put back what a goal lost on the way to it, under the
//! draft's rules [`crate::RuleSet::Draft`]: the pairs of
//! [`super::collisions_and_killed_facts`] and
//! [`super::lost_header_relations`] with the texts the new checker's answers
//! give, and rejections that name no loss because putting it back would not
//! prove the goal.

use std::sync::OnceLock;

use super::super::draft_rules::compile_under;
use super::collisions_and_killed_facts::COLLISIONS_AND_KILLED_FACTS;
use super::lost_header_relations::LOST_HEADER_RELATIONS;
use super::{CompilerLimits, RepairPair, SourceInput};
use crate::RuleSet;

/// The pair `name` of the active rules, with the rule and the sentences the
/// draft's rules print for its rejected source.
fn drafted(name: &str, rule: &'static str, sentences: &'static [&'static str]) -> RepairPair {
    let active = COLLISIONS_AND_KILLED_FACTS
        .iter()
        .chain(LOST_HEADER_RELATIONS)
        .find(|pair| pair.name == name)
        .expect("the active rules pin the pair");
    RepairPair {
        name: active.name,
        rejected: active.rejected,
        rule,
        sentences,
        repaired: active.repaired,
    }
}

/// Every pair of a lost fact under the draft's rules.
pub(super) fn draft_lost_facts() -> &'static [RepairPair] {
    static PAIRS: OnceLock<Vec<RepairPair>> = OnceLock::new();
    PAIRS.get_or_init(|| {
        vec![
            drafted(
                "bounds-after-a-covering-call.wf",
                "OP-4",
                &[
                    "\n  mechanical_fix: `at < context^.blocks.inner.len` is not proved here, but facts about `context^.blocks.inner.len` that held before the call to `bump` at line 18 would prove it, and its row, which writes `context^`, removed them: where `bump` leaves `context^.blocks.inner.len` unchanged, declare its row as `writes(context.width)`, the paths its body accesses, or state equality of the entry and exit values of `context^.blocks.inner.len` in its `ensures`; or guard the access with `if at < context^.blocks.inner.len` where skipping it is the intended behavior, adding to the effect row any read that condition makes which the row does not yet declare\n",
                ],
            ),
            drafted(
                "bounds-after-a-call-that-reads-more.wf",
                "OP-4",
                &[
                    "\n  mechanical_fix: `at < context^.blocks.inner.len` is not proved here, but facts about `context^.blocks.inner.len` that held before the call to `note` at line 13 would prove it, and its row, which writes `context^`, removed them: where `note` leaves `context^.blocks.inner.len` unchanged, declare its row as `reads(context.blocks.inner.cap), writes(context.width)`, the paths its body accesses, or state equality of the entry and exit values of `context^.blocks.inner.len` in its `ensures`; or guard the access with `if at < context^.blocks.inner.len` where skipping it is the intended behavior, adding to the effect row any read that condition makes which the row does not yet declare\n",
                ],
            ),
            drafted(
                "bounds-after-a-window-row.wf",
                "OP-4",
                &[
                    "\n  mechanical_fix: `at < context^.blocks.inner.len` is not proved here, but facts about `context^.blocks.inner.len` that held before the call to `lift_all` at line 21 would prove it, and its row, which writes `context^.blocks.inner`, removed them: where `lift_all` leaves `context^.blocks.inner.len` unchanged, state equality of the entry and exit values of `context^.blocks.inner.len` in its `ensures`; or guard the access with `if at < context^.blocks.inner.len` where skipping it is the intended behavior, adding to the effect row any read that condition makes which the row does not yet declare\n",
                ],
            ),
            drafted(
                "bounds-after-lost-header-relation.wf",
                "OP-4",
                &[
                    "\n  mechanical_fix: header invariant `fb` (`fp + 4_u64 <= stack^.inner.len`) was not kept at the join: the path through `touch` at line 15 did not prove `fp + 4_u64 <= stack^.inner.len`; make that path preserve the relation: where `touch` preserves that measure, state `ensures stack^.inner.len == entry(stack)^.inner.len;` in its contract\n",
                ],
            ),
            drafted(
                "requirement-after-lost-header-relation.wf",
                "REL-6",
                &[
                    "\n  place: Requirement\n",
                    "\n  mechanical_fix: header invariant `fb` (`fp + 4_u64 <= stack^.inner.len`) was not kept at the join: the path through `touch` at line 15 did not prove `fp + 4_u64 <= stack^.inner.len`; make that path preserve the relation: where `touch` preserves that measure, state `ensures stack^.inner.len == entry(stack)^.inner.len;` in its contract\n",
                ],
            ),
            drafted(
                "invariant-after-lost-header-relation.wf",
                "REL-6",
                &[
                    "\n  place: LocalInvariant\n",
                    "\n  mechanical_fix: header invariant `fb` (`fp + 4_u64 <= stack^.inner.len`) was not kept at the join: the path through `touch` at line 15 did not prove `fp + 4_u64 <= stack^.inner.len`; make that path preserve the relation: where `touch` preserves that measure, state `ensures stack^.inner.len == entry(stack)^.inner.len;` in its contract\n",
                ],
            ),
            drafted(
                "postcondition-after-lost-header-relation.wf",
                "REL-6",
                &[
                    "\n  place: Postcondition\n",
                    "\n  mechanical_fix: header invariant `fb` (`fp + 4_u64 <= stack^.inner.len`) was not kept at the join: the path through `touch` at line 16 did not prove `fp + 4_u64 <= stack^.inner.len`; make that path preserve the relation: where `touch` preserves that measure, state `ensures stack^.inner.len == entry(stack)^.inner.len;` in its contract\n",
                ],
            ),
        ]
    })
}

/// The rejected source of the pair `name`, with `from`, which it has once,
/// written as `to`.
fn changed(name: &str, from: &str, to: &str) -> String {
    let pair = drafted(name, "", &[]);
    let source = std::str::from_utf8(pair.rejected).expect("source is text");
    assert_eq!(source.matches(from).count(), 1, "{name}: `{from}`");
    source.replace(from, to)
}

/// What the draft's rules print for `source`, which they reject under `rule`.
fn rejection(source: &str, rule: &str) -> String {
    let inputs = [SourceInput::new("lost-facts.wf", source.as_bytes())];
    let failure = compile_under(&inputs, CompilerLimits::default(), RuleSet::Draft).expect_err("the goal is not proved");
    assert_eq!(failure.rule_id(), Some(rule), "{failure}");
    failure.to_string()
}

const NAMES_THE_CALL: &str = "that held before the call";
const NAMES_THE_JOIN: &str = "was not kept at the join";

/// A call is named only where the bound held before it and what its row
/// removed is what is missing [DIAG-1].
#[test]
fn a_call_is_named_only_where_the_bound_held_before_it() {
    let covering = "bounds-after-a-covering-call.wf";
    let named = [
        // Both paths to the access have the length the guard compared.
        changed(covering, "    bump(context: context);\n", "    if at == 7_u64 {\n      bump(context: context);\n    }\n"),
        // Each iteration calls it again.
        changed(covering, "    bump(context: context);\n", "    for (k in 0_u64..at) {\n      bump(context: context);\n    }\n"),
        // Two calls in a row.
        changed(covering, "    bump(context: context);\n", "    bump(context: context);\n    bump(context: context);\n"),
    ];
    for source in &named[..2] {
        let printed = rejection(source, "OP-4");
        assert!(printed.contains(NAMES_THE_CALL), "{printed}");
    }
    let printed = rejection(&named[2], "OP-4");
    assert!(printed.contains("held before the calls to `bump` at line 18 and to `bump` at line 19"), "{printed}");
    // The guard bounds nothing the access reads.
    let printed = rejection(&changed(covering, "  if at < context^.blocks.inner.len {", "  if 0_u64 < at {"), "OP-4");
    assert!(!printed.contains(NAMES_THE_CALL), "{printed}");
    // The guard compared the length another call then changed, but a write of
    // the function's own is between the two.
    let printed = rejection(
        &changed(
            covering,
            "    bump(context: context);\n",
            "    bump(context: context);\n    let fresh = box_slots_new::<Block>(capacity: 1_u64);\n    set context^.blocks = move fresh;\n",
        ),
        "OP-4",
    );
    assert!(!printed.contains(NAMES_THE_CALL), "{printed}");
}

/// A header relation is named only where it would prove the goal in a state it
/// does not contradict, and holds at the goal as it did at the join.
#[test]
fn a_header_relation_is_named_only_where_it_proves_the_goal() {
    let postcondition = "postcondition-after-lost-header-relation.wf";
    let end = "  return 0_u64;\n}\n\nfn read_at";
    for (before_return, named) in [
        ("  set c = 0_u64;\n", true),
        ("  touch(stack: stack);\n", false),
        ("  if c == 0_u64 {\n    touch(stack: stack);\n  }\n", false),
    ] {
        let printed = rejection(&changed(postcondition, end, &format!("{before_return}{end}")), "REL-6");
        assert_eq!(printed.contains(NAMES_THE_JOIN), named, "{printed}");
    }
    // The relation gives no bound of `c`.
    let unrelated = changed(postcondition, "ensures fp < stack^.inner.len;", "ensures c < stack^.inner.len;");
    let conflicting = unrelated.replace(end, &format!("  if stack^.inner.len <= fp {{\n    return 0_u64;\n  }}\n{end}"));
    for source in [&unrelated, &conflicting] {
        let printed = rejection(source, "REL-6");
        assert!(!printed.contains(NAMES_THE_JOIN), "{printed}");
    }
    let bounds = "bounds-after-lost-header-relation.wf";
    let printed = rejection(&changed(bounds, "set stack^.inner[fp]", "set stack^.inner[c]"), "OP-4");
    assert!(!printed.contains(NAMES_THE_JOIN), "{printed}");
    // No path keeps the relation, so none is the one to change.
    let every_path = changed(
        bounds,
        "      touch(stack: stack);\n    }\n",
        "      touch(stack: stack);\n    } else {\n      touch(stack: stack);\n    }\n",
    );
    let printed = rejection(&every_path, "OP-4");
    assert!(!printed.contains(NAMES_THE_JOIN), "{printed}");
}
