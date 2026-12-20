//! [OP-5, PRF-1, EFF-1, EFF-2, DER-3] The redundancy check uses the
//! stand-in's facts for conditions. A condition is redundant when its
//! basis decides it. A join probe alone does not suffice. A contradictory
//! state admits its condition, and a condition without an edge relation is
//! not posed. The repair names the statements deletion leaves unreachable.
//! Certificate redundancy comes from the fact sources' walk at the local
//! invariant's entering state.
//!
//! [`judge_unit`] judges every function a check builds, for the deletion
//! request's tests; [`judge_forms`] judges the forms a check kept, for the
//! corpus comparison, which reads the corpus check the kernel's corpus
//! tests share.

use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof};
use crate::semantic::kernel::certificate::Outcome as Certificate;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, contradictory, judge};
use crate::semantic::kernel::redundancy::{
    self, Decided, Deletion, Instance, NotPosed, Posed, Redundant, entry_deletion,
};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations, Site};
use crate::semantic::kernel::relation::{Exact, Relation, Sum, Written, compare};
use crate::semantic::kernel::stand_in::{Edges, Mode, Sources, relation_at, try_walk_with, walk};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::CheckedType;

use super::{MAIN, block_id, checked, with_semantics};
use crate::semantic::kernel::derive::basis;
use crate::semantic::kernel::redundancy::EdgeRelations;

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
    /// Requirements and invariants the stand-in could not pose, which its
    /// walk skipped.
    pub(crate) unposed: usize,
    /// Each function whose state stopped, with the stop.
    pub(crate) stopped: Vec<String>,
}

/// Runs `check` with the recordings on and judges every function it built.
pub(crate) fn judge_unit(check: impl FnOnce()) -> Result<Judged, StateFailure> {
    let states = Recording::keeping_all();
    let relations = Relations::start();
    check();
    let records = relations.finish();
    let (_, kept) = states.finish();
    judge_forms(&kept, &records, 1)
}

/// Judges each function of the forms one check `kept`, over the relations
/// it formed, `times` times, each on a state formed again: a judgment that
/// differs is a failure. A function a check built more than once is judged
/// once.
pub(crate) fn judge_forms(kept: &[KeptForm], records: &[FormationRecord], times: usize) -> Result<Judged, StateFailure> {
    let mut forms: Vec<&KeptForm> = Vec::new();
    for form in kept {
        if !forms.iter().any(|known| known.function.id == form.function.id) {
            forms.push(form);
        }
    }
    let mut first = Judged::default();
    for round in 0..times {
        let mut judged = Judged::default();
        for form in &forms {
            if let Err(stop) = judge_form(form, instance(&forms, form), records, &mut judged) {
                judged.stopped.push(format!("{}: {}", form.function.name, stop.0));
            }
        }
        if round == 0 {
            first = judged;
        } else if judged != first {
            return Err(StateFailure(format!("a second judgment differs: {first:?} against {judged:?}")));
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
    relations: &[FormationRecord],
    judged: &mut Judged,
) -> Result<(), StateFailure> {
    let name = &kept.function.name;
    // Each certificate as the fact sources' walk judged it, for a form that
    // writes one [PRF-1].
    let writes_a_certificate = kept.form.blocks.iter().flat_map(|body| &body.instructions).any(|instruction| {
        matches!(
            instruction,
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) if !proof.uses.is_empty()
        )
    });
    let certified = if writes_a_certificate {
        kept.judged(&mut kept.state()?, Shortcuts::On)?.0.certificates
    } else {
        Vec::new()
    };
    let sources = Sources {
        relations,
        certified: &certified,
    };
    let mut state = kept.state()?;
    let walked = try_walk_with(&kept.form, &kept.function, sources, &mut state, Mode::Lenient, Shortcuts::On)?;
    judged.unposed += walked.skipped;
    for (invariant, outcome) in &walked.invariants {
        if *outcome != Outcome::Proved {
            judged.unproved.push(format!("{name}: {invariant}"));
        }
    }
    let mut edges = Edges { form: &kept.form };
    for condition in redundancy::conditions(&kept.form, &kept.function) {
        if !state.reachable(condition.block) {
            continue;
        }
        match redundancy::condition(&mut state, &kept.form, &kept.function, &condition, instance, &mut edges)? {
            Posed::NotPosed(reason) => judged.not_posed.push((name.clone(), reason)),
            Posed::Judged(None) => judged.admitted += 1,
            Posed::Judged(Some(found)) => judged.redundant.push((name.clone(), found)),
        }
    }
    for (block, body) in kept.form.blocks.iter().enumerate() {
        let block = block_id(block);
        if !state.reachable(block) {
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) = instruction else {
                continue;
            };
            let point = Point { block, index };
            let Some(goal) =
                relation_at(sources.relations, Site::LocalInvariant, &proof.node_path, &mut state, point, Mode::Lenient)?
            else {
                if !proof.uses.is_empty() {
                    judged.not_posed.push((name.clone(), NotPosed::NoTarget));
                }
                continue;
            };
            if contradictory(&mut state, point)?.0 && judge(&mut state, point, &goal)?.outcome == Outcome::Proved {
                judged.contradictory_successes.push(format!("{name}: {}", proof.name));
            }
            if proof.uses.is_empty() {
                continue;
            }
            // The fact sources' walk judged the certificate in its entering
            // state with the certificate check [PRF-1].
            let Some(certified) = certified.iter().find(|certified| certified.node == proof.node_path) else {
                return Err(StateFailure(format!(
                    "the certificate of `{}` was not recorded",
                    proof.name
                )));
            };
            let judgment = redundancy::certificate(&proof.node_path, &certified.verdict);
            // A redundant certificate's target is derived without it.
            if !matches!(certified.verdict, Ok(Certificate::Holds)) && !matches!(judgment, Posed::Judged(Some(_))) {
                judged.unproved.push(format!("{name}: {}", proof.name));
            }
            if instance == Instance::Concrete {
                judged.not_posed.push((name.clone(), NotPosed::ConcreteInstance));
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

/// The new checker's judgment of the unit `items` and a `main`.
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
    assert!(matches!(found.repair.deletion, Deletion::RemoveTest { keep: true, .. }));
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
/// `x != 2_u64` from the `+` row's result, which the stand-in states.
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
    let items = "fn pick(n: u64) -> r: u64 pure {\n  let x = if n < 10_u64 {\n    give 1_u64;\n  } else {\n    give 3_u64;\n  }\n  let y = x;\n  if x != 2_u64 {\n    set y = 0_u64;\n  }\n  return y;\n}\n";
    let (kept, records) = checked(items, "pick");
    let mut state = kept.state().expect("the state forms");
    walk(&kept.form, &kept.function, &records, &mut state, Shortcuts::On);
    let conditions = redundancy::conditions(&kept.form, &kept.function);
    let [_, probed] = conditions.as_slice() else {
        panic!("two conditions: {conditions:?}");
    };
    let mut edges = Edges { form: &kept.form };
    let posed = redundancy::condition(&mut state, &kept.form, &kept.function, probed, Instance::Own, &mut edges)
        .expect("judged");
    assert_eq!(posed, Posed::Judged(None));
    let relation = edges
        .edge(&mut state, probed.block, 1)
        .expect("an edge")
        .expect("the stand-in states the comparison");
    let point = state.end(probed.block);
    assert!(!basis(&mut state, point, Some(&relation)).expect("a basis"));
    assert_eq!(judge(&mut state, point, &relation).expect("judged").outcome, Outcome::Proved);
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

/// [OP-5, DER-3] a contradictory entering state admits its condition before
/// the condition's edges are asked for: a condition with no edge relation
/// is admitted there, not left unposed.
#[test]
fn a_contradictory_state_admits_a_condition_with_no_edge_relation() {
    let found = judged(
        "fn choose(flag: Bool, x: u64) -> r: u64 pure contract {\n  requires x < 4_u64;\n  requires x > 8_u64;\n} {\n  let y = x;\n  if flag {\n    set y = 1_u64;\n  }\n  return y;\n}\n",
    );
    assert!(found.redundant.is_empty(), "{found:?}");
    assert!(found.not_posed.is_empty(), "{found:?}");
    assert_eq!(found.admitted, 1, "{found:?}");
}

/// [DIAG-1, OP-17] deciding facts are spelled as source: a selection as the
/// comparison with its variant by name, `Bool`'s as `True()` or `False()`,
/// and a variant with fields described by its name; an integer selection
/// with its type's suffix; a combination by the truth rows `band`, `bor`
/// and `bnot`, which keep their grouping; and a guarded fact with the
/// condition it holds under in words.
#[test]
fn deciding_facts_are_spelled_as_source() {
    let items = "enum Sign {\n  Neg();\n  Pos(magnitude: u64);\n}\n\nfn probe(flag: Bool, sign: Sign, x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let y = x;\n  if flag {\n    set y = 1_u64;\n  }\n  match sign {\n    Neg() => {\n      set y = 2_u64;\n    }\n    Pos(magnitude: m) => {\n      set y = m;\n    }\n  }\n  return y;\n}\n";
    let (kept, records) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept.form, &kept.function, &records, &mut state, Shortcuts::On);
    let spell = |state: &State<'_>, fact: &Fact| redundancy::spell_fact(state, &kept.form, &kept.function, fact);
    let mut selections = std::collections::BTreeSet::new();
    let mut requirement = None;
    for block in 0..kept.form.blocks.len() {
        let block = block_id(block);
        if !state.reachable(block) {
            continue;
        }
        for fact in state.facts(Point { block, index: 0 }).expect("the facts") {
            match &fact {
                Fact::Selection { .. } => {
                    selections.insert(spell(&state, &fact));
                }
                Fact::Relation(_) if spell(&state, &fact) == "x <= 7_u64" => requirement = Some(fact.values()[0]),
                _ => {}
            }
        }
    }
    for expected in ["flag == True()", "flag == False()", "sign == Neg()", "sign is \u{2039}a Pos value\u{203a}"] {
        assert!(selections.contains(expected), "{expected} in {selections:?}");
    }
    let x = requirement.expect("the requirement over x");
    let at_most = |bound: i128| {
        compare(&Sum::term(x), Written::LessEqual, &Sum::constant(Exact::from(bound))).expect("a comparison")
    };
    let at_least = compare(&Sum::term(x), Written::GreaterEqual, &Sum::constant(Exact::from(2_i128))).expect("a comparison");
    let combined = Relation::And(vec![
        Relation::Or(vec![at_most(1), at_least]),
        Relation::Not(Box::new(at_most(6))),
    ]);
    assert_eq!(
        spell(&state, &Fact::Relation(combined)),
        "band(bor(x <= 1_u64, 2_u64 <= x), bnot(x <= 6_u64))"
    );
    assert_eq!(
        spell(&state, &Fact::Selection { value: x, selected: Selected::Integer(3) }),
        "x == 3_u64"
    );
    assert_eq!(
        spell(&state, &Fact::Selection { value: x, selected: Selected::Other(vec![1, 2]) }),
        "band(x != 1_u64, x != 2_u64)"
    );
    assert_eq!(
        spell(
            &state,
            &Fact::Guarded {
                join: block_id(0),
                excluded: vec![0],
                fact: Box::new(Fact::Relation(at_most(7))),
            }
        ),
        "x <= 7_u64 \u{2039}on the paths through an earlier join that keep it\u{203a}"
    );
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
    assert!(matches!(found.repair.deletion, Deletion::RemoveUseBlock { .. }));
    let kept = judged(
        "fn retain(value: u64) -> result: unit pure contract {\n  requires value <= 10_u64;\n} {\n  invariant small: value <= 5_u64 {\n    use (value <= 10_u64);\n  }\n  return unit;\n}\n",
    );
    assert!(kept.redundant.is_empty(), "{kept:?}");
    assert_eq!(kept.admitted, 1, "{kept:?}");
}

/// [PRF-1] a certificate's redundancy is read from the certificate check in
/// PRF-1's order: a certificate the check rejects at a step's formation,
/// before its redundancy, is not judged redundant though its basis decides
/// the target; so is one with a step the draft retires; one rejected after
/// its redundancy, at a repeated step, is admitted by it.
#[test]
fn a_certificate_s_redundancy_is_read_in_prf1_order() {
    use crate::semantic::kernel::certificate::rejection::{Condition, Prf1, Rejection};
    let node = NodePath { components: vec![0] };
    let rejected = |condition: Condition| {
        Ok(Certificate::Rejected(Rejection::Prf1(Prf1 {
            node: node.clone(),
            step: None,
            condition,
            derivation: None,
            repair: Vec::new(),
        })))
    };
    let judgment = |verdict| match redundancy::certificate(&node, &verdict) {
        Posed::Judged(found) => Ok(found.map(|found| found.rule)),
        Posed::NotPosed(reason) => Err(reason),
    };
    assert_eq!(judgment(rejected(Condition::Redundant)), Ok(Some("PRF-1")));
    assert_eq!(judgment(rejected(Condition::Formation)), Err(NotPosed::EarlierRejection));
    assert_eq!(
        judgment(rejected(Condition::Multiplicity { reason: "a decimal multiplicity" })),
        Err(NotPosed::EarlierRejection)
    );
    assert_eq!(judgment(rejected(Condition::Repeated { earlier: "(j < n)".to_owned() })), Ok(None));
    assert_eq!(judgment(rejected(Condition::Count { steps: 4097 })), Ok(None));
    assert_eq!(judgment(Ok(Certificate::Holds)), Ok(None));
    assert_eq!(judgment(Ok(Certificate::Unsupported("a gap".to_owned()))), Err(NotPosed::Unsupported));
    // A decimal multiplicity is a spelling the draft retires, so the
    // certificate is not posed, where the basis would decide its target.
    let retired = judged(
        "fn retain(value: u64, limit: u64) -> result: unit pure contract {\n  requires value <= limit;\n} {\n  invariant upper_bound: value <= limit {\n    use 2 times (value <= limit);\n  }\n  return unit;\n}\n",
    );
    assert!(retired.redundant.is_empty(), "{retired:?}");
    assert_eq!(retired.not_posed, vec![("retain".to_owned(), NotPosed::RetiredStep)]);
}

/// [OP-5, STATE-2] a condition whose edges no fact source states, a `Bool`
/// parameter's, is not posed.
#[test]
fn a_condition_with_no_edge_relation_is_not_posed() {
    let found = judged(
        "fn choose(flag: Bool, x: u64) -> r: u64 pure {\n  let y = x;\n  if flag {\n    set y = 1_u64;\n  }\n  return y;\n}\n",
    );
    assert!(found.redundant.is_empty(), "{found:?}");
    assert_eq!(found.not_posed, vec![("choose".to_owned(), NotPosed::NoEdgeRelation)]);
}

/// [EFF-1, EFF-2] an effect-row entry the structural checker judged
/// covered or unexhibited is the same deletion, under its rule.
#[test]
fn a_redundant_row_entry_deletes_the_entry() {
    let covered = entry_deletion("reads(stats.count)", Some("reads(stats)".to_owned()));
    assert_eq!(covered.rule, "EFF-1");
    assert_eq!(covered.repair.deletion, Deletion::RemoveRowEntry { entry: "reads(stats.count)" });
    let unexhibited = entry_deletion("writes(cell)", None);
    assert_eq!(unexhibited.rule, "EFF-2");
    assert_eq!(unexhibited.decided, Decided::Entry { covering: None });
}
