//! [OP-5, PRF-1, EFF-1, EFF-2, DER-3] What the redundancy check finds in a
//! function, read from its fact sources' walk: each condition the basis
//! decides, with its repair, and each certificate whose target the basis
//! decides in its entering state.
//!
//! [`judge_unit`] judges every function a check builds, for the deletion
//! request's tests; [`judge_forms`] judges the forms a check kept, for the
//! corpus comparison, which reads the corpus check the kernel's corpus
//! tests share.

use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof};
use crate::semantic::kernel::certificate::{Outcome as Certificate, Stage};
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::redundancy::{
    self, Decided, Deletion, Instance, NotPosed, Posed, Redundant, entry_deletion,
};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Sum, Written, compare};
use crate::semantic::kernel::sources::derivation::{Derivation, One, Tested};
use crate::semantic::kernel::sources::obligations::{self, RecordKind};
use crate::semantic::kernel::sources::{self, Context, Slot, Vacuity};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::{StateFailure, truth_tag};
use crate::semantic::model::CheckedType;

use super::{MAIN, block_id, with_semantics};

/// The combined condition and certificate results for every function a
/// check built.
#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct Judged {
    /// Each redundant rejection, by function in build order.
    pub(crate) redundant: Vec<(String, Redundant<NodePath>)>,
    /// Conditions and certificates judged and admitted.
    pub(crate) admitted: usize,
    /// Each judgment not posed, with why.
    pub(crate) not_posed: Vec<(String, NotPosed)>,
    /// Local invariants whose relation does not enter the state, by name:
    /// one with no certificate that the derivation does not prove, and one
    /// whose certificate neither holds nor is redundant.
    pub(crate) unproved: Vec<String>,
    /// Local invariants proved at a point whose state is contradictory.
    pub(crate) contradictory_successes: Vec<String>,
    /// Records the walk left with no answer.
    pub(crate) unanswered: usize,
    /// Each function whose state stopped, with the stop.
    pub(crate) stopped: Vec<String>,
}

/// Runs `check` with the recordings on and judges every function it built.
pub(crate) fn judge_unit(check: impl FnOnce()) -> Result<Judged, StateFailure> {
    let states = Recording::keeping_all();
    let relations = Relations::start();
    check();
    relations.finish();
    let (_, kept) = states.finish();
    judge_forms(&kept, 1)
}

/// Judges each function of the forms one check `kept` `times` times, each on
/// a state formed again: a judgment that differs is a failure. A function a
/// check built more than once is judged once.
pub(crate) fn judge_forms(kept: &[KeptForm], times: usize) -> Result<Judged, StateFailure> {
    let mut forms: Vec<&KeptForm> = Vec::new();
    for form in kept {
        if !forms
            .iter()
            .any(|known| known.function.id == form.function.id)
        {
            forms.push(form);
        }
    }
    let mut first = Judged::default();
    for round in 0..times {
        let mut judged = Judged::default();
        for form in &forms {
            if let Err(stop) = judge_form(form, instance(&forms, form), &mut judged) {
                judged
                    .stopped
                    .push(format!("{}: {}", form.function.name, stop.0));
            }
        }
        if round == 0 {
            first = judged;
        } else if judged != first {
            return Err(StateFailure(format!(
                "a second judgment differs: {first:?} against {judged:?}"
            )));
        }
    }
    Ok(first)
}

/// Which instance of its declaration a built body is: one with a generic
/// type is the symbolic instance; another of a declaration built more than
/// once is a concrete instance of a generic body.
pub(crate) fn instance(forms: &[&KeptForm], form: &KeptForm) -> Instance {
    let generic = form.form.analysis.types.iter().any(|ty| {
        matches!(
            ty,
            CheckedType::Generic(_) | CheckedType::GenericInt(_) | CheckedType::GenericFloat(_)
        )
    });
    let built = forms
        .iter()
        .filter(|other| other.function.declaration == form.function.declaration)
        .count();
    match (generic, built) {
        (true, _) => Instance::Symbolic,
        (false, 1) => Instance::Own,
        (false, _) => Instance::Concrete,
    }
}

fn judge_form(
    kept: &KeptForm,
    instance: Instance,
    judged: &mut Judged,
) -> Result<(), StateFailure> {
    let name = &kept.function.name;
    let context = Context {
        vacuity: Vacuity::Asked,
        ..kept.context()
    };
    let mut state = kept.state()?;
    let (walked, _) = sources::judge_state(&mut state, &context, Shortcuts::On)?;
    judged.unanswered += walked.unanswered.len();
    for condition in redundancy::conditions(&kept.form, &kept.function) {
        if !state.reachable(condition.block) {
            continue;
        }
        match &walked.answers[condition.record as usize] {
            // [FN-2] the function's template judges it.
            Slot::Unowed => judged
                .not_posed
                .push((name.clone(), NotPosed::ConcreteInstance)),
            Slot::Condition(None) => judged.admitted += 1,
            Slot::Condition(Some(found)) => judged.redundant.push((
                name.clone(),
                Redundant {
                    rule: "OP-5",
                    site: condition.site.clone(),
                    decided: Decided::Truth(found.truth),
                    deciding_facts: found.facts.clone(),
                    repair: redundancy::repair(
                        &mut state,
                        &kept.form,
                        &kept.function,
                        &condition,
                        found.truth,
                    )?,
                },
            )),
            _ => judged.not_posed.push((name.clone(), NotPosed::Unsupported)),
        }
    }
    for (block, body) in kept.form.blocks.iter().enumerate() {
        if !state.reachable(block_id(block)) {
            continue;
        }
        for instruction in &body.instructions {
            let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) =
                instruction
            else {
                continue;
            };
            let answered = kept
                .function
                .obligations
                .iter()
                .zip(&walked.answers)
                .find_map(|(record, slot)| match slot {
                    Slot::One(answer)
                        if obligations::kind(&kept.function, record)
                            == RecordKind::LocalInvariant
                            && record
                                .site
                                .components()
                                .starts_with(proof.node_path.components()) =>
                    {
                        Some(answer)
                    }
                    _ => None,
                });
            let proved = answered.is_some_and(|answer| answer.outcome == Outcome::Proved);
            if proved && answered.is_some_and(|answer| answer.contradictory == Some(true)) {
                judged
                    .contradictory_successes
                    .push(format!("{name}: {}", proof.name));
            }
            if context
                .contracts
                .certificate(kept.function.id, &proof.node_path)
                .is_none()
            {
                if !proved {
                    judged.unproved.push(format!("{name}: {}", proof.name));
                }
                continue;
            }
            let Some(certified) = walked
                .certificates
                .iter()
                .find(|certified| certified.node == proof.node_path)
            else {
                judged.not_posed.push((name.clone(), NotPosed::NoTarget));
                continue;
            };
            let judgment = redundancy::certificate(&proof.node_path, &certified.verdict);
            // A redundant certificate's target is derived without it.
            if !matches!(certified.verdict, Certificate::Holds)
                && !matches!(judgment, Posed::Judged(Some(_)))
            {
                judged.unproved.push(format!("{name}: {}", proof.name));
            }
            if instance == Instance::Concrete {
                judged
                    .not_posed
                    .push((name.clone(), NotPosed::ConcreteInstance));
                continue;
            }
            match judgment {
                Posed::NotPosed(reason) => judged.not_posed.push((name.clone(), reason)),
                Posed::Judged(None) => judged.admitted += 1,
                Posed::Judged(Some(found)) => judged.redundant.push((name.clone(), found)),
            }
        }
    }
    Ok(())
}

/// The checker's judgment of the unit `items` and a `main`.
fn judged(items: &str) -> Judged {
    let source = format!("{items}{MAIN}");
    let judged = judge_unit(|| with_semantics(source.as_bytes(), |_| ())).expect("the states form");
    assert!(judged.stopped.is_empty(), "{judged:?}");
    judged
}

/// The one redundant rejection of `judged`.
fn only(judged: &Judged) -> &Redundant<NodePath> {
    let [(_, found)] = judged.redundant.as_slice() else {
        panic!("one redundant rejection: {judged:?}");
    };
    found
}

/// [OP-5, DER-3, FN-11] a condition its requirement decides true is
/// redundant: the rejection carries the truth, the requirement as its
/// deciding fact, and a repair that keeps the then branch and names the
/// `return` the kept `return` leaves unreachable.
#[test]
fn a_condition_its_requirement_decides_is_redundant() {
    let found = judged(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 9_u64 {\n    return x;\n  }\n  return 0_u64;\n}\n",
    );
    let found = only(&found);
    assert_eq!(found.rule, "OP-5");
    assert_eq!(found.decided, Decided::Truth(true));
    assert_eq!(found.deciding_facts, vec!["x <= 7_u64".to_owned()]);
    assert!(matches!(
        found.repair.deletion,
        Deletion::RemoveTest { keep: true, .. }
    ));
    assert_eq!(found.repair.then_unreachable.len(), 1, "{found:?}");
}

/// [OP-5, DER-3] the requirement `x < 8_u64` decides `x < 8_u64` true, with
/// no statement left unreachable where the kept branch completes.
#[test]
fn the_written_requirement_decides_its_own_condition() {
    let found = judged(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let y = x;\n  if x < 8_u64 {\n    set y = 1_u64;\n  }\n  return y;\n}\n",
    );
    let found = only(&found);
    assert_eq!(found.decided, Decided::Truth(true));
    assert!(found.repair.then_unreachable.is_empty(), "{found:?}");
}

/// [OP-5, DER-3, OP-17] the basis decides `x + x != 4_u64` under
/// `x != 2_u64` from the `+` row's result.
#[test]
fn the_basis_decides_a_condition_over_a_sum() {
    let found = judged(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 100_u64;\n  requires x != 2_u64;\n} {\n  let y = x;\n  let twice = x + x;\n  if twice != 4_u64 {\n    set y = 1_u64;\n  }\n  return y;\n}\n",
    );
    assert_eq!(only(&found).decided, Decided::Truth(true));
}

/// [OP-5, DER-3] a condition only a join probe decides is admitted: after
/// a join of 1 and 3 the bounds leave 2 possible, so the basis does not
/// decide `x != 2_u64`, though the derivation proves it by the join's
/// choice.
#[test]
fn a_condition_only_a_join_probe_decides_is_admitted() {
    let pick = |last: &str| {
        format!(
            "fn pick(n: u64) -> r: u64 pure {{\n  let x = if n < 10_u64 {{\n    give 1_u64;\n  }} else {{\n    give 3_u64;\n  }}\n  let y = x;\n{last}  return y;\n}}\n"
        )
    };
    let found = judged(&pick("  if x != 2_u64 {\n    set y = 0_u64;\n  }\n"));
    assert!(found.redundant.is_empty(), "{found:?}");
    assert_eq!(found.admitted, 2, "{found:?}");
    let derived = judged(&pick("  invariant between: x != 2_u64;\n"));
    assert!(derived.unproved.is_empty(), "{derived:?}");
}

/// [OP-5, DER-3] a contradictory entering state admits its condition.
#[test]
fn a_contradictory_state_admits_its_condition() {
    let found = judged(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 4_u64;\n  requires x > 8_u64;\n} {\n  let y = x;\n  if x < 2_u64 {\n    set y = 1_u64;\n  }\n  return y;\n}\n",
    );
    assert!(found.redundant.is_empty(), "{found:?}");
    assert_eq!(found.admitted, 1, "{found:?}");
}

/// [DER-3, STATE-2] a combination of flags a requirement states decides the condition whose edge
/// publishes that relation. A flag states that it holds the true variant and `bnot(p)` that
/// relation's negation, so `bnot(p is True)` in a contract is what `bnot(p)` states in a body.
#[test]
fn a_combination_of_flags_a_requirement_states_decides_its_condition() {
    let probe = |defines: &str, stated: &str, before: &str, test: &str| {
        format!(
            "fn probe(p: Bool, q: Bool, x: u64) -> r: u64 pure contract {{\n{defines}  requires {stated};\n}} {{\n{before}  let y = x;\n  if {test} {{\n    set y = 1_u64;\n  }}\n  return y;\n}}\n"
        )
    };
    let either = "  define either = bor(p is True, q is True);\n";
    let both = "  define both = band(p is True, q is True);\n";
    let one = "  define one = bxor(p is True, q is True);\n";
    let negated = "  define not_p = bnot(p is True);\n";
    let low = "  define low = x < 2_u64;\n";
    let off = "  let off = bnot(p);\n";
    let wrong = [
        ("a flag", probe("", "p is True", "", "p"), Some(true)),
        (
            "a negated flag",
            probe("", "p is False", "", "p"),
            Some(false),
        ),
        (
            "a disjunction",
            probe(either, "either", "", "bor(p, q)"),
            Some(true),
        ),
        (
            "a negated disjunction",
            probe(either, "bnot(either)", "", "bor(p, q)"),
            Some(false),
        ),
        (
            "a negated conjunction",
            probe(both, "bnot(both)", "", "band(p, q)"),
            Some(false),
        ),
        (
            "a disjunction of a negated flag",
            probe(negated, "bor(not_p, q is True)", off, "bor(off, q)"),
            Some(true),
        ),
        (
            "an exclusive disjunction",
            probe(one, "one", "", "bxor(p, q)"),
            Some(true),
        ),
        (
            "a negated exclusive disjunction",
            probe(one, "bnot(one)", "", "bxor(p, q)"),
            Some(false),
        ),
        (
            "a disjunction of others",
            probe(low, "bor(p is True, low)", "", "bor(p, q)"),
            None,
        ),
    ]
    .into_iter()
    .filter_map(|(name, items, expected)| {
        let judged = judged(&items);
        let found = judged
            .redundant
            .iter()
            .map(|(_, found)| found.decided.clone())
            .collect::<Vec<_>>();
        let expected = Vec::from_iter(expected.map(Decided::Truth));
        (found != expected || !judged.unproved.is_empty() || !judged.not_posed.is_empty())
            .then(|| format!("{name}: expected {expected:?}, found {judged:?}"))
    })
    .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [DER-3, STATE-2] a fact about a computed flag alone states the relation the
/// flag states, or its negation. The active front end forms no such fact: an
/// invariant compares, and REL-3 refuses a postcondition over a `Bool`. So the
/// fact is added by hand at the second condition, over the flag the first
/// tests.
#[test]
fn a_fact_about_a_computed_flag_decides_its_condition() {
    for (computed, test) in [
        ("bor(q, p)", "known"),
        ("bor(p, q)", "bor(p, q)"),
        ("band(p, q)", "known"),
        ("x < 4_u64", "x < 4_u64"),
    ] {
        let (kept, _) = super::checked(
            &format!(
                "fn probe(p: Bool, q: Bool, x: u64) -> r: u64 pure {{\n  let known = {computed};\n  let y = x;\n  if known {{\n    set y = 1_u64;\n  }}\n  if {test} {{\n    set y = 2_u64;\n  }}\n  return y;\n}}\n"
            ),
            "probe",
        );
        let conditions = redundancy::conditions(&kept.form, &kept.function);
        let [first, second] = conditions.as_slice() else {
            panic!("two conditions: {conditions:?}");
        };
        for (stated, expected) in [
            (None, Tested::Admitted),
            (Some(true), Tested::Decided(true)),
            (Some(false), Tested::Decided(false)),
        ] {
            let mut state = kept.state().expect("the state forms");
            let known = state.class(first.scrutinee).expect("the flag's value");
            let tag = state.tag(known).expect("the flag's variant");
            let point = state.end(second.block);
            if let Some(truth) = stated {
                let number = Sum::constant(Num::from(i128::from(truth_tag(truth))));
                state.add(
                    point,
                    Fact::Relation(compare(&Sum::term(tag), Written::Equal, &number)),
                );
            }
            let tested = state.class(second.scrutinee).expect("the tested value");
            let found = One::new(Shortcuts::On)
                .condition(&mut state, point, tested)
                .expect("the condition is judged");
            assert_eq!(found, expected, "{computed}, {test}, stated {stated:?}");
        }
    }
}

/// [DIAG-1, OP-17] the facts that decide a condition are spelled as source: a
/// comparison with the locals and parameters it is written over, a selection
/// as the comparison with its variant, `Bool`'s as the value or its negation,
/// and none where a type's range alone decides.
#[test]
fn deciding_facts_are_spelled_as_source() {
    let probe = |tests: &str| {
        judged(&format!(
            "enum Sign {{\n  Neg();\n  Zero();\n}}\n\nfn probe(flag: Bool, sign: Sign, x: u64) -> r: u64 pure contract {{\n  requires x < 8_u64;\n}} {{\n  let y = x + 1_u64;\n{tests}  return y;\n}}\n"
        ))
    };
    for (tests, facts) in [
        (
            "  if y > 9_u64 {\n    set y = 1_u64;\n  }\n",
            vec!["x <= 7_u64", "x + 1_u64 == y"],
        ),
        (
            "  if flag {\n    if flag {\n      set y = 1_u64;\n    }\n  }\n",
            vec!["flag"],
        ),
        (
            "  if flag {\n    set y = 2_u64;\n  } else {\n    if flag {\n      set y = 1_u64;\n    }\n    set y = 3_u64;\n  }\n",
            vec!["bnot(flag)"],
        ),
        (
            "  match sign {\n    Neg() => {\n      let least = Sign::Neg();\n      if sign == least {\n        set y = 1_u64;\n      }\n    }\n    Zero() => {\n      set y = 2_u64;\n    }\n  }\n",
            vec!["sign == Neg()"],
        ),
        ("  if x >= 0_u64 {\n    set y = 1_u64;\n  }\n", vec![]),
    ] {
        let found = probe(tests);
        assert_eq!(only(&found).deciding_facts, facts, "{tests}");
    }
}

/// [DIAG-1, OP-17] the facts an arm or a combination gives are spelled as
/// source too: an integer arm's as the equality with its value, the `else`
/// arm's as the inequalities with the others, an arm with fields as its
/// variant in words, since no source tests it, and a combination by its rows,
/// their grouping kept. A fact that holds only under a condition decides
/// nothing [DER-3], so none is among them.
#[test]
fn deciding_facts_of_arms_and_combinations_are_spelled_as_source() {
    let probe = |requires: &str, tests: &str| {
        judged(&format!(
            "enum Sign {{\n  Neg();\n  Pos(magnitude: u64);\n}}\n\nfn probe(p: Bool, q: Bool, sign: Sign, x: u64) -> r: u64 pure contract {{\n{requires}}} {{\n  let y = 0_u64;\n{tests}  return y;\n}}\n"
        ))
    };
    let arms = |one: &str, rest: &str| {
        format!(
            "  match x {{\n    1_u64 => {{\n{one}      set y = 1_u64;\n    }}\n    2_u64 => {{\n      set y = 2_u64;\n    }}\n    else => {{\n{rest}      set y = 3_u64;\n    }}\n  }}\n"
        )
    };
    let test = |depth: usize, condition: &str| {
        let indent = "  ".repeat(depth);
        format!("{indent}if {condition} {{\n{indent}  set y = 4_u64;\n{indent}}}\n")
    };
    let small = "  requires x <= 100_u64;\n";
    for (requires, tests, facts) in [
        (small, arms(&test(3, "x == 1_u64"), ""), vec!["x == 1_u64"]),
        (small, arms("", &test(3, "x == 2_u64")), vec!["band(x != 1_u64, x != 2_u64)"]),
        (
            small,
            "  match sign {\n    Neg() => {\n      set y = 1_u64;\n    }\n    Pos(magnitude: m) => {\n      let least = Sign::Neg();\n      if sign == least {\n        set y = m;\n      }\n    }\n  }\n".to_owned(),
            vec!["sign is \u{2039}a Pos value\u{203a}"],
        ),
        (small, format!("  if bor(p, q) {{\n{}  }}\n", test(2, "bor(p, q)")), vec!["bor(p, q)"]),
        (
            small,
            format!("  if band(p, q) {{\n    set y = 1_u64;\n  }} else {{\n{}    set y = 2_u64;\n  }}\n", test(2, "band(p, q)")),
            vec!["bnot(band(p, q))"],
        ),
        (
            "  define below = x < 2_u64;\n  define above = x > 5_u64;\n  requires bor(below, above);\n",
            format!("  let low = x < 2_u64;\n  let high = x > 5_u64;\n{}", test(1, "bor(low, high)")),
            vec!["bor(x <= 1_u64, 6_u64 <= x)"],
        ),
    ] {
        let found = probe(requires, &tests);
        assert_eq!(found.redundant.len(), 1, "{tests}{found:?}");
        assert_eq!(only(&found).deciding_facts, facts, "{tests}");
    }
}

/// [PRF-1, DER-3] a certificate whose target the basis decides in its
/// entering state is redundant, and one whose target it does not decide is
/// not. The redundant one deletes its certificate and names no deciding
/// facts: PRF-1's payload names the target and the disposition instead.
#[test]
fn a_certificate_is_redundant_where_its_basis_decides_the_target() {
    let found = judged(
        "fn retain(value: u64, limit: u64) -> result: unit pure contract {\n  requires value <= limit;\n} {\n  invariant upper_bound: value <= limit {\n    use (value <= limit);\n  }\n  return unit;\n}\n",
    );
    let found = only(&found);
    assert_eq!(found.rule, "PRF-1");
    assert_eq!(found.decided, Decided::Target);
    assert!(found.deciding_facts.is_empty(), "{found:?}");
    assert!(matches!(
        found.repair.deletion,
        Deletion::RemoveUseBlock { .. }
    ));
    let kept = judged(
        "fn retain(value: u64) -> result: unit pure contract {\n  requires value <= 10_u64;\n} {\n  invariant small: value <= 5_u64 {\n    use (value <= 10_u64);\n  }\n  return unit;\n}\n",
    );
    assert!(kept.redundant.is_empty(), "{kept:?}");
    assert_eq!(kept.admitted, 1, "{kept:?}");
}

/// [PRF-1] a certificate's redundancy is read from the certificate check in PRF-1's order: a
/// certificate the check rejects at a step's formation, before its redundancy, is not judged
/// redundant though its basis decides the target;
/// one rejected after its redundancy, at a repeated step, is admitted by it.
#[test]
fn a_certificate_s_redundancy_is_read_in_prf1_order() {
    use crate::semantic::kernel::certificate::rejection::{Condition, Prf1, Rejection};
    let node = NodePath {
        components: vec![0],
    };
    let rejected = |condition: Condition| {
        Certificate::Rejected(Rejection::Prf1(Prf1 {
            node: node.clone(),
            step: None,
            condition,
            derivation: None,
            repair: Vec::new(),
        }))
    };
    let judgment = |verdict| match redundancy::certificate(&node, &verdict) {
        Posed::Judged(found) => Ok(found.map(|found| found.rule)),
        Posed::NotPosed(reason) => Err(reason),
    };
    assert_eq!(judgment(rejected(Condition::Redundant)), Ok(Some("PRF-1")));
    assert_eq!(
        judgment(rejected(Condition::Formation)),
        Err(NotPosed::EarlierRejection)
    );
    assert_eq!(
        judgment(rejected(Condition::Multiplicity {
            reason: "a decimal multiplicity"
        })),
        Err(NotPosed::EarlierRejection)
    );
    assert_eq!(
        judgment(rejected(Condition::Repeated {
            earlier: "(j < n)".to_owned()
        })),
        Ok(None)
    );
    assert_eq!(
        judgment(rejected(Condition::Count { steps: 4097 })),
        Ok(None)
    );
    assert_eq!(judgment(Certificate::Holds), Ok(None));
    let stopped = |stage| Certificate::Unsupported {
        stage,
        why: "a gap".to_owned(),
    };
    assert_eq!(
        judgment(stopped(Stage::Formation)),
        Err(NotPosed::Unsupported)
    );
    for later in [Stage::Repetition, Stage::Derivation, Stage::Target] {
        assert_eq!(judgment(stopped(later)), Ok(None), "{later:?}");
    }
}

/// [EFF-1, EFF-2] an effect-row entry the structural checker judged
/// covered or unexhibited is the same deletion, under its rule.
#[test]
fn a_redundant_row_entry_deletes_the_entry() {
    let covered = entry_deletion("reads(stats.count)", Some("reads(stats)".to_owned()));
    assert_eq!(covered.rule, "EFF-1");
    assert_eq!(
        covered.repair.deletion,
        Deletion::RemoveRowEntry {
            entry: "reads(stats.count)"
        }
    );
    let unexhibited = entry_deletion("writes(cell)", None);
    assert_eq!(unexhibited.rule, "EFF-2");
    assert_eq!(unexhibited.decided, Decided::Entry { covering: None });
}
