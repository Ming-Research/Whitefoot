//! [SHARE-1]'s judgments of a shared object's linear state and of a frozen
//! object's content run after every pass that may intern an instance. An
//! instance they accept once every type it reaches is complete is not judged
//! again; one judged while a type it reaches is still being completed is.
use super::super::check::object_judgments;
use super::super::model::NominalId;
use super::with_semantics;
use crate::{SemanticIssueKind, SemanticOutcome};

/// The judgments recorded while `source` is checked, with the outcome.
fn judged(source: &str, run: impl FnOnce(SemanticOutcome, &[(NominalId, String)])) {
    object_judgments::take();
    with_semantics(source.as_bytes(), |outcome| {
        let judged = object_judgments::take();
        run(outcome, &judged);
    });
}

fn times(judged: &[(NominalId, String)], instance: &str) -> usize {
    judged.iter().filter(|(_, name)| name == instance).count()
}

#[test]
fn an_accepted_object_instance_is_judged_once_whatever_the_passes() {
    // Each function's own pass meets both instances again.
    let source = "struct State {\n  count: u64;\n}\n\nstruct Data {\n  value: u64;\n}\n\n\
        fn keep_state_a(state: Shared<State>) -> result: Shared<State> pure {\n  return move state;\n}\n\n\
        fn keep_state_b(state: Shared<State>) -> result: Shared<State> pure {\n  return move state;\n}\n\n\
        fn keep_state_c(state: Shared<State>) -> result: Shared<State> pure {\n  return move state;\n}\n\n\
        fn keep_data_a(data: Frozen<Data>) -> result: Frozen<Data> pure {\n  return move data;\n}\n\n\
        fn keep_data_b(data: Frozen<Data>) -> result: Frozen<Data> pure {\n  return move data;\n}\n\n\
        fn keep_data_c(data: Frozen<Data>) -> result: Frozen<Data> pure {\n  return move data;\n}\n";
    judged(source, |outcome, judged| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{outcome:?}"
        );
        assert_eq!(times(judged, "Shared<State>"), 1, "judged: {judged:?}");
        assert_eq!(times(judged, "Frozen<Data>"), 1, "judged: {judged:?}");
        let mut distinct = judged.iter().map(|(id, _)| id.0).collect::<Vec<_>>();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), judged.len(), "judged: {judged:?}");
    });
}

#[test]
fn a_linear_state_judged_while_its_struct_completes_is_judged_again() {
    // `Shared<Node>` is interned at `next`; the `Box` field after it runs the
    // judgments while `Node` has no fields yet, so the first judgment sees a
    // linear state with no part and accepts it.
    let source = "nodrop struct Node {\n  next: Option<Shared<Node>>;\n  pad: Box<u64>;\n}\n";
    judged(source, |outcome, judged| {
        let SemanticOutcome::SourceIssue { issue } = outcome else {
            panic!("a linear state holding its own handle must reject: {outcome:?}");
        };
        assert_eq!(issue.rule_id(), "SHARE-1");
        assert!(
            matches!(issue.kind(), SemanticIssueKind::SharedStateHoldsOwnHandle { .. }),
            "{issue:?}"
        );
        assert!(
            times(judged, "Shared<Node>") >= 2,
            "the instance is judged before and after `Node` completes: {judged:?}"
        );
    });
}

#[test]
fn frozen_content_judged_while_its_struct_completes_is_judged_again() {
    // `Frozen<Data>` is interned at `me`; the `Box` field after the forbidden
    // part runs the judgments while `Data` has no fields yet, so the first
    // judgment finds no part and accepts it.
    let source = "struct Data {\n  me: Option<Frozen<Data>>;\n  bad: Option<Shared<u64>>;\n  pad: Box<u64>;\n}\n";
    judged(source, |outcome, judged| {
        let SemanticOutcome::SourceIssue { issue } = outcome else {
            panic!("frozen content holding a shared handle must reject: {outcome:?}");
        };
        assert_eq!(issue.rule_id(), "SHARE-1");
        assert!(
            matches!(issue.kind(), SemanticIssueKind::FrozenForbiddenPart { .. }),
            "{issue:?}"
        );
        assert!(
            times(judged, "Frozen<Data>") >= 2,
            "the instance is judged before and after `Data` completes: {judged:?}"
        );
    });
}
