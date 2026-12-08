//! The new checker's certificates [PRF-1, PRF-2] on small programs, beside
//! the active checker, which stays the acceptance path: a recording keeps
//! the function's analysis-phase form, the relations the new formation
//! formed and the certificates as written; the stand-in gives the facts
//! #471's fact sources will, and the test judges a local invariant's
//! certificate at its point.

use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrIntegerOperation, IrOperation, IrProof,
};
use crate::semantic::kernel::certificate::recording::{
    NotPosed, Records, Recording as Certificates, Retired, WrittenPremise,
};
use crate::semantic::kernel::certificate::rejection::{Alternative, Condition, Disposition, Rejection, Rel6};
use crate::semantic::kernel::certificate::{
    self, Multiplicity, Named, Outcome, Premise, STEPS, Step, Target, over_values,
};
use crate::semantic::kernel::derive::domain::{Domain, row_domain};
use crate::semantic::kernel::derive::{Outcome as Derived, Shortcuts, contradictory};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations, Site};
use crate::semantic::kernel::relation::{
    Atom, DomainSide, Formed, FormationFailure, Linear, Operand, Read, Refusal, Relation, Root, Sum, Version, Written,
    compare,
};
use crate::semantic::kernel::stand_in::{Mode, Sources, walk_with};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::{CheckedType, IntegerType};

use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// A function, its requirements bounding the operands of its two products,
/// and an invariant whose target only a multiplied step derives:
/// `n * (p - k + 1) <= 0` folds to `base - span + n <= 0`, and with
/// `j < n` gives `base + j < span`.
fn scaled(steps: &str) -> String {
    format!(
        "fn inner(p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {{\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  let at = base + j;\n  invariant fits: base + j < span {{\n{steps}  }}\n  return at;\n}}\n"
    )
}

/// The certificate of `fits` with the multiplication its product folds to
/// in one arm of a branch only, so that its fold fails [PRF-1].
const ONE_ARM: &str = "fn inner(p: u64, k: u64, n: u64, flag: Bool) -> at: u64 pure contract {\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n} {\n  let span = n * k;\n  if flag {\n    let base = n * p;\n  }\n  invariant fits: n <= span {\n    use n times (p < k);\n  }\n  return span;\n}\n";

/// One function's form and what the recordings saw in checking it.
struct Fixture {
    kept: KeptForm,
    relations: Vec<FormationRecord>,
    certificates: Records,
}

fn fixture(items: &str, name: &str) -> Fixture {
    let source = format!("{items}{MAIN}");
    let states = Recording::keeping(&[name]);
    let relations = Relations::start();
    let certificates = Certificates::start();
    with_semantics(source.as_bytes(), |_| ());
    let certificates = certificates.finish();
    let relations = relations.finish();
    let (_, kept) = states.finish();
    let kept = kept
        .into_iter()
        .find(|form| form.function.name == name)
        .unwrap_or_else(|| panic!("{name} builds an analysis phase"));
    Fixture {
        kept,
        relations,
        certificates,
    }
}

impl Fixture {
    fn sources(&self) -> Sources<'_> {
        Sources {
            relations: &self.relations,
            certificates: &self.certificates,
        }
    }

    /// The state after the stand-in's walk, which judges every invariant.
    fn walked(&self) -> (State<'_>, Vec<certificate::Outcome>) {
        let mut state = self.kept.state().expect("the state forms");
        let walked = walk_with(
            &self.kept.form,
            &self.kept.function,
            self.sources(),
            &mut state,
            Mode::Strict,
            Shortcuts::On,
        );
        let outcomes = walked
            .certified
            .into_iter()
            .map(|row| row.verdict.expect("the certificate is posed"))
            .collect();
        (state, outcomes)
    }

    /// The certificate of `invariant`, its steps edited by `edit`, judged on
    /// the stand-in's facts at the invariant's point, with its target.
    fn judge(&self, invariant: &str, edit: impl FnOnce(&mut Vec<Step>)) -> (Outcome, Target) {
        let (mut state, _) = self.walked();
        let (point, node) = invariant_point(&self.kept.form, invariant);
        let target = self.target(&mut state, point, &node);
        let mut steps = self.certificates.steps(&node, &self.relations).expect("the steps are posed");
        edit(&mut steps);
        let outcome = certificate::judge(&mut state, point, &target, &steps).expect("judged");
        (outcome, target)
    }

    fn target(&self, state: &mut State<'_>, point: Point, node: &NodePath) -> Target {
        let record = self
            .relations
            .iter()
            .rev()
            .find(|record| record.site == Site::LocalInvariant && record.node.as_ref() == Some(node))
            .expect("the invariant is formed");
        let Ok(Formed::Plain(relation)) = &record.new else {
            panic!("a plain relation: {:?}", record.new);
        };
        Target {
            node: node.clone(),
            spelling: record.spelling.clone(),
            goal: over_values(relation, &mut |read| state.value_of(point, read))
                .expect("a read")
                .expect("the state names every read"),
        }
    }
}

fn invariant_point(form: &IrFunction, name: &str) -> (Point, NodePath) {
    for (block, body) in form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) = instruction
                && proof.name == name
            {
                let block = IrBlockId(u32::try_from(block).expect("a block id"));
                return (Point { block, index }, proof.node_path.clone());
            }
        }
    }
    panic!("{name} is a local invariant of the form");
}

fn prf1(outcome: &Outcome) -> &certificate::rejection::Prf1 {
    match outcome {
        Outcome::Rejected(Rejection::Prf1(payload)) => payload,
        other => panic!("a PRF-1 rejection: {other:?}"),
    }
}

/// The certificate of `fits` in `items`, as written, judged by the walk.
fn verdict(items: &str) -> Outcome {
    let fixture = fixture(items, "inner");
    let (_, mut outcomes) = fixture.walked();
    assert_eq!(outcomes.len(), 1, "one certificate is judged");
    outcomes.remove(0)
}

/// [PRF-1] a multiplied comparison step makes a target derivable that is
/// open without it: its products fold to `base` and `span`, the results of
/// the two multiplications whose domains the requirements give, and the
/// target follows from the steps together (F1).
#[test]
fn a_multiplied_step_makes_its_target_derivable() {
    assert_eq!(verdict(&scaled("    use n times (p < k);\n    use (j < n);\n")), Outcome::Holds);
    let fixture = fixture(&scaled("    use n times (p < k);\n    use (j < n);\n"), "inner");
    let (outcome, target) = fixture.judge("fits", |steps| {
        steps.remove(0);
    });
    let Outcome::TargetNotDerived(judgment) = &outcome else {
        panic!("the target is not derived without the multiplied step: {outcome:?}");
    };
    assert!(matches!(judgment.outcome, Derived::Open { .. }), "{judgment:?}");
    // [REL-6] the local invariant rejects with its own payload (F10).
    let rejection = Rel6::of(&target, "fits", judgment);
    assert_eq!(rejection.disposition, Disposition::Unproved);
    assert_eq!(rejection.place, "fits");
    assert_eq!(rejection.node, target.node);
    assert_eq!(rejection.repair.first().map(Alternative::kind), Some("add-step"));
    assert!(rejection.render().starts_with("[REL-6]"), "{}", rejection.render());
}

/// [PRF-1, DER-3] a certificate whose target the basis decides in the
/// entering state is redundant, whatever else is wrong with its steps
/// later in the order; deleting its steps leaves an invariant the
/// derivation proves (F2, F8).
#[test]
fn a_redundant_certificate_rejects_before_a_repeated_step() {
    let items = "fn inner(j: u64, n: u64) -> r: u64 pure contract {\n  requires j < n;\n} {\n  invariant fits: j < n {\n    use (j < n);\n    use (n > j);\n  }\n  return j;\n}\n";
    let payload = prf1(&verdict(items)).clone();
    assert_eq!(payload.condition, Condition::Redundant);
    assert_eq!(payload.derivation.as_ref().map(|derivation| derivation.disposition), Some(Disposition::Redundant));
    assert_eq!(payload.repair, vec![Alternative::DeleteSteps]);
    // The repair carried out: no step, and the target is proved in a state
    // that is not contradictory.
    let applied = fixture(
        "fn inner(j: u64, n: u64) -> r: u64 pure contract {\n  requires j < n;\n} {\n  invariant fits: j < n;\n  return j;\n}\n",
        "inner",
    );
    let mut state = applied.kept.state().expect("the state forms");
    let walked = walk_with(
        &applied.kept.form,
        &applied.kept.function,
        applied.sources(),
        &mut state,
        Mode::Strict,
        Shortcuts::On,
    );
    assert_eq!(walked.invariants, vec![("fits".to_owned(), Derived::Proved)]);
    let (point, _) = invariant_point(&applied.kept.form, "fits");
    assert!(!contradictory(&mut state, point).expect("decided").0);
}

/// The certificate of `fits` with one step whose target the basis decides
/// from the requirement, so that it is redundant [DER-3].
const REDUNDANT: &str = "fn inner(j: u64, n: u64) -> r: u64 pure contract {\n  requires j < n;\n} {\n  invariant fits: j < n {\n    use (j < n);\n  }\n  return j;\n}\n";

/// A plain fact the new formation formed in `fixture`: one of its
/// requirements, as a found name's fact.
fn requirement(fixture: &Fixture) -> Formed<Read> {
    fixture
        .relations
        .iter()
        .find_map(|record| match (&record.site, &record.new) {
            (Site::Requires, Ok(formed @ Formed::Plain(_))) => Some(formed.clone()),
            _ => None,
        })
        .expect("a requirement is formed")
}

/// A named step `use fact(..);` at the node 9, at `count` values, whose
/// name each lookup set finds as `found`.
fn named_step(found: &Formed<Read>, lexical: bool, by_type: bool, count: usize) -> Step {
    Step {
        node: NodePath { components: vec![9] },
        spelling: "use fact(j);".to_owned(),
        premise: Premise::Named(Named {
            name: "fact".to_owned(),
            values: Ok(vec![
                Operand::Integer(Linear::constant(0), CheckedType::Integer(IntegerType::U64));
                count
            ]),
            lexical: lexical.then(|| Ok(found.clone())),
            by_type: by_type.then(|| Ok(found.clone())),
        }),
    }
}

/// [PRF-2] a named step whose name neither lookup finds rejects as it
/// forms, before the certificate's redundancy (F8, F9).
#[test]
fn an_unknown_name_rejects_before_redundancy() {
    let fixture = fixture(REDUNDANT, "inner");
    let found = requirement(&fixture);
    for (lexical, by_type, found_by) in [(false, false, 0), (true, true, 2)] {
        let (outcome, _) = fixture.judge("fits", |steps| steps.push(named_step(&found, lexical, by_type, 0)));
        let Outcome::Rejected(Rejection::Prf2(payload)) = &outcome else {
            panic!("PRF-2 before redundancy: {outcome:?}");
        };
        assert_eq!(payload.found_by.len(), found_by);
        assert_eq!(payload.takes, None);
        assert_eq!(payload.node, NodePath { components: vec![9] });
    }
    // One lookup finds a plain fact, which takes no value: one written
    // value is a wrong count.
    let (outcome, _) = fixture.judge("fits", |steps| steps.push(named_step(&found, true, false, 1)));
    let Outcome::Rejected(Rejection::Prf2(payload)) = &outcome else {
        panic!("PRF-2 for a wrong count: {outcome:?}");
    };
    assert_eq!(payload.takes, Some(0));
    assert_eq!(payload.repair.first().map(Alternative::kind), Some("write-values"));
    // A name the lexical lookup finds whose range fact the new formation
    // did not form is the compiler's gap, not a lookup's failure.
    let (outcome, _) = fixture.judge("fits", |steps| {
        let mut step = named_step(&found, true, false, 0);
        if let Premise::Named(named) = &mut step.premise {
            named.lexical = Some(Err("not formed".to_owned()));
        }
        steps.push(step);
    });
    assert!(matches!(outcome, Outcome::Unsupported(_)), "{outcome:?}");
}

/// [PRF-1, REL-5] a step that does not form rejects at the node the
/// formation refuses, before the certificate's redundancy, and is found with
/// no state (the formation case).
#[test]
fn a_step_that_does_not_form_rejects_before_redundancy() {
    let fixture = fixture(REDUNDANT, "inner");
    let unformed = Step {
        node: NodePath { components: vec![8] },
        spelling: "use (j * n < n);".to_owned(),
        premise: Premise::Comparison {
            relation: Err(FormationFailure::Refused {
                node: NodePath { components: vec![8, 1] },
                reason: Refusal::Product,
            }),
            multiplicity: None,
        },
    };
    let (_, node) = invariant_point(&fixture.kept.form, "fits");
    let mut steps = fixture.certificates.steps(&node, &fixture.relations).expect("the steps are posed");
    assert_eq!(certificate::form(&steps), None, "the written steps form");
    steps.push(unformed.clone());
    let stateless = certificate::form(&steps).expect("a formation failure needs no state");
    let (outcome, _) = fixture.judge("fits", |steps| steps.push(unformed));
    assert_eq!(outcome, stateless);
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Formation);
    assert_eq!(payload.node, NodePath { components: vec![8, 1] });
    assert_eq!(
        payload.repair.iter().map(Alternative::kind).collect::<Vec<_>>(),
        vec!["form-step", "delete-step"]
    );
}

/// [PRF-1, PRF-2] a named step whose name one lookup finds at the count its
/// instance takes forms; its certificate is judged for redundancy and its
/// count of steps, and then stops as unsupported, since its instance needs
/// a fact the new state does not hold yet.
#[test]
fn a_named_step_whose_lookups_pass_stops_after_the_count() {
    let redundant = fixture(REDUNDANT, "inner");
    let found = requirement(&redundant);
    let (outcome, _) = redundant.judge("fits", |steps| steps.push(named_step(&found, true, false, 0)));
    assert_eq!(prf1(&outcome).condition, Condition::Redundant);
    let open = fixture(&scaled("    use n times (p < k);\n    use (j < n);\n"), "inner");
    let found = requirement(&open);
    let (outcome, _) = open.judge("fits", |steps| steps.push(named_step(&found, true, false, 0)));
    assert!(matches!(outcome, Outcome::Unsupported(_)), "{outcome:?}");
    let (outcome, _) = open.judge("fits", |steps| steps.resize(STEPS + 1, named_step(&found, true, false, 0)));
    assert_eq!(prf1(&outcome).condition, Condition::Count { steps: STEPS + 1 });
}

/// [PRF-2, INV-2] the type lookup finds a name only among the invariants the
/// first written value's type declares: a part's invariant is not found on
/// the whole, nor the whole's on the part, and a first value that is no
/// place finds none.
#[test]
fn the_type_lookup_reads_the_first_value_s_type() {
    let items = "struct Part {\n  value: u64;\n  invariant part_ok(part): part.value <= 10_u64;\n}\n\nstruct Whole {\n  part: Part;\n  count: u64;\n  invariant whole_ok(whole): whole.count <= 5_u64;\n}\n\nfn inner(whole: Whole) -> r: u64 pure {\n  return whole.count;\n}\n\nfn other(part: Part) -> r: u64 pure {\n  return part.value;\n}\n";
    let fixture = fixture(items, "inner");
    let nominal = |name: &str| {
        fixture
            .certificates
            .type_invariants
            .iter()
            .find(|declared| declared.name == name)
            .map(|declared| declared.nominal)
            .unwrap_or_else(|| panic!("{name} is recorded"))
    };
    let place = |name: &str| {
        Operand::Place(
            Read {
                root: Root::Parameter(0),
                steps: Vec::new(),
                version: Version::Entry,
                domain: DomainSide::ProvedBefore,
            },
            CheckedType::Nominal(nominal(name)),
        )
    };
    let lookup = |name: &str, first: Operand| fixture.certificates.type_lookup(name, Some(&vec![first]), &fixture.relations);
    assert!(matches!(lookup("part_ok", place("part_ok")), Some(Ok(_))), "{:?}", lookup("part_ok", place("part_ok")));
    assert!(matches!(lookup("whole_ok", place("whole_ok")), Some(Ok(_))), "{:?}", lookup("whole_ok", place("whole_ok")));
    assert_eq!(lookup("part_ok", place("whole_ok")), None, "a part's invariant on the whole");
    assert_eq!(lookup("whole_ok", place("part_ok")), None, "the whole's invariant on its part");
    let integer = Operand::Integer(Linear::constant(0), CheckedType::Integer(IntegerType::U64));
    assert_eq!(lookup("part_ok", integer), None, "a first value that is no place");
}

/// [PRF-1] two steps that state one comparison as DER-1 writes it reject at
/// the later, whatever their spellings: `j < n` and `n > j` (F3).
#[test]
fn a_repeated_step_rejects_at_the_later() {
    let outcome = verdict(&scaled("    use n times (p < k);\n    use (j < n);\n    use (n > j);\n"));
    let payload = prf1(&outcome);
    assert_eq!(
        payload.condition,
        Condition::Repeated {
            earlier: "use (j < n);".to_owned()
        }
    );
    assert_eq!(payload.step.as_deref(), Some("use (n > j);"));
    let fixture = fixture(&scaled("    use n times (p < k);\n    use (j < n);\n    use (n > j);\n"), "inner");
    let (_, node) = invariant_point(&fixture.kept.form, "fits");
    let written = fixture.certificates.certificate(&node).expect("recorded");
    assert_eq!(payload.node, written.steps[2].node, "at the later step's node");
    assert_eq!(
        payload.repair,
        vec![Alternative::DeleteStep {
            step: "use (n > j);".to_owned()
        }]
    );
}

/// [PRF-1, OP-17] a product folds only to an exact multiplication of the
/// same two values applied on every path to the step with its domain
/// derived; the step's comparison is derived before its products fold
/// (F4, F6).
#[test]
fn a_product_folds_only_to_a_multiplication_on_every_path() {
    // No multiplication of n by j.
    let outcome = verdict(&scaled("    use n times (j < n);\n    use n times (p < k);\n"));
    assert_eq!(prf1(&outcome).condition, Condition::Fold { term: 1 });
    assert_eq!(prf1(&outcome).repair.first().map(Alternative::kind), Some("bind-product"));
    // The multiplication of n by p in one arm only.
    assert!(matches!(prf1(&verdict(ONE_ARM)).condition, Condition::Fold { .. }));
    // Corner products past the operand type's range: no domain.
    let wide = "fn inner(p: u8, k: u8, n: u8) -> at: u8 pure contract {\n  requires n <= 100_u8;\n  requires k <= 100_u8;\n  requires p < k;\n} {\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base < span {\n    use n times (p < k);\n  }\n  return base;\n}\n";
    assert!(matches!(prf1(&verdict(wide)).condition, Condition::Fold { .. }));
    // A false comparison is refuted before any product folds.
    let outcome = verdict(&scaled("    use n times (k < p);\n    use (j < n);\n"));
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation);
    assert_eq!(payload.derivation.as_ref().map(|derivation| derivation.disposition), Some(Disposition::Refuted));
    assert_eq!(payload.repair.first().map(Alternative::kind), Some("replace-or-delete-step"));
}

/// [PRF-1] an unproved step rejects with the repair that establishes it
/// first; carried out as a requirement, the certificate holds (F6).
#[test]
fn an_unproved_step_is_established_first() {
    let unproved = scaled("    use n times (p < k);\n    use (j < n);\n").replace("  requires j < n;\n", "");
    let outcome = verdict(&unproved);
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation);
    assert_eq!(payload.derivation.as_ref().map(|derivation| derivation.disposition), Some(Disposition::Unproved));
    assert_eq!(payload.repair.first().map(Alternative::kind), Some("prove-step-first"));
    let applied = fixture(&scaled("    use n times (p < k);\n    use (j < n);\n"), "inner");
    let (mut state, outcomes) = applied.walked();
    assert_eq!(outcomes, vec![Outcome::Holds]);
    let (point, _) = invariant_point(&applied.kept.form, "fits");
    assert!(!contradictory(&mut state, point).expect("decided").0);
}

/// [PRF-1] a multiplicity names a live binding or a named const of an
/// unsigned integer type, before a comparison other than `!=`: a signed one
/// rejects as it forms, before its comparison's formation, which is written
/// after it; a scaled `!=` rejects once it forms, and its repair deletes the
/// step (F5).
#[test]
fn a_multiplicity_is_unsigned() {
    fn signed(steps: &mut [Step]) {
        if let Premise::Comparison {
            multiplicity: Some(Multiplicity::Binding { ty, .. }),
            ..
        } = &mut steps[0].premise
        {
            *ty = CheckedType::Integer(IntegerType::I64);
        }
    }
    fn comparison(steps: &mut [Step], formed: Result<Relation<Read>, FormationFailure>) {
        if let Premise::Comparison { relation, .. } = &mut steps[0].premise {
            *relation = formed;
        }
    }
    let fixture = fixture(&scaled("    use n times (p < k);\n    use (j < n);\n"), "inner");
    let (outcome, _) = fixture.judge("fits", |steps| signed(steps));
    assert!(matches!(prf1(&outcome).condition, Condition::Multiplicity { .. }), "{outcome:?}");
    assert_eq!(prf1(&outcome).repair.first().map(Alternative::kind), Some("bind-unsigned"));
    let refused = || {
        Err(FormationFailure::Refused {
            node: NodePath { components: vec![8, 1] },
            reason: Refusal::Product,
        })
    };
    let (outcome, _) = fixture.judge("fits", |steps| {
        signed(steps);
        comparison(steps, refused());
    });
    assert!(matches!(prf1(&outcome).condition, Condition::Multiplicity { .. }), "{outcome:?}");
    let (outcome, _) = fixture.judge("fits", |steps| comparison(steps, refused()));
    assert_eq!(prf1(&outcome).condition, Condition::Formation);
    let (outcome, _) = fixture.judge("fits", |steps| {
        let Premise::Comparison {
            relation: Ok(Relation::Atom(Atom::Compare(atom))),
            ..
        } = &steps[0].premise
        else {
            panic!("`p < k` forms as one comparison: {:?}", steps[0].premise);
        };
        let [(left, _), (right, _)] = atom.terms() else {
            panic!("`p < k` reads two values: {atom:?}");
        };
        let unequal = compare(&Sum::term(left.clone()), Written::NotEqual, &Sum::term(right.clone()));
        comparison(steps, Ok(unequal.expect("within i128")));
    });
    assert!(matches!(prf1(&outcome).condition, Condition::Multiplicity { .. }), "{outcome:?}");
    assert_eq!(
        prf1(&outcome).repair.iter().map(Alternative::kind).collect::<Vec<_>>(),
        vec!["delete-step"]
    );
}

/// [PRF-1] a certificate holds at most 4096 steps: one more rejects at the
/// count, at the first step beyond it, before a repeated step, and 4096 do
/// not (F7).
#[test]
fn a_certificate_holds_at_most_4096_steps() {
    let fixture = fixture(&scaled("    use n times (p < k);\n    use (j < n);\n"), "inner");
    let beyond = NodePath { components: vec![99] };
    let repeated = |count: usize| {
        let beyond = beyond.clone();
        move |steps: &mut Vec<Step>| {
            let step = steps[1].clone();
            steps.resize(count, step);
            if let Some(step) = steps.get_mut(STEPS) {
                step.node = beyond;
            }
        }
    };
    let (outcome, _) = fixture.judge("fits", repeated(STEPS + 1));
    assert_eq!(prf1(&outcome).condition, Condition::Count { steps: STEPS + 1 });
    assert_eq!(prf1(&outcome).node, beyond, "the count fails at the first step beyond it");
    assert_eq!(prf1(&outcome).repair, vec![Alternative::SplitTarget]);
    let (outcome, _) = fixture.judge("fits", repeated(STEPS));
    assert!(matches!(prf1(&outcome).condition, Condition::Repeated { .. }), "{outcome:?}");
}

/// [PRF-1] a step in a spelling the draft's grammar refuses is not posed to
/// the new checker (F11).
#[test]
fn a_retired_spelling_is_not_posed() {
    let fixture = fixture(&scaled("    use 2 times (p < k);\n    use (j < n);\n"), "inner");
    let (_, node) = invariant_point(&fixture.kept.form, "fits");
    assert_eq!(
        fixture.certificates.steps(&node, &fixture.relations).map(|steps| steps.len()),
        Err(NotPosed::Retired(Retired::DecimalMultiplicity))
    );
}

/// [PRF-1, REL-5] a step's comparison forms as a local invariant's relation
/// forms: `use (j < n);` forms the relation of `invariant less: j < n;`.
#[test]
fn a_step_s_comparison_forms_as_an_invariant() {
    let items = scaled("    use n times (p < k);\n    use (j < n);\n")
        .replace("  invariant fits:", "  invariant less: j < n;\n  invariant fits:");
    let fixture = fixture(&items, "inner");
    let (_, fits) = invariant_point(&fixture.kept.form, "fits");
    let (_, less) = invariant_point(&fixture.kept.form, "less");
    let written = fixture.certificates.certificate(&fits).expect("recorded");
    let WrittenPremise::Comparison(Ok(step)) = &written.steps[1].premise else {
        panic!("a comparison step: {:?}", written.steps[1].premise);
    };
    let invariant = fixture
        .relations
        .iter()
        .find(|record| record.site == Site::LocalInvariant && record.node.as_ref() == Some(&less))
        .and_then(|record| record.new.clone().ok())
        .expect("the invariant forms");
    assert_eq!(*step, invariant);
}

/// [OP-17, OP-18] the exact `*` row's domain: a constant operand is judged
/// as the linear relation; otherwise the four corner products of the
/// operands' intervals lie in the type's range, a negative corner among
/// them, and an operand unbounded on a side derives none.
#[test]
fn the_exact_multiplication_s_domain_is_its_four_corners() {
    let items = "fn inner(a: i64, b: i64, c: i64, u: u64) -> r: i64 pure contract {\n  requires a >= -10_i64;\n  requires a <= 10_i64;\n  requires b >= -1000_i64;\n  requires b <= 1000_i64;\n  requires c >= -1000000000000000000_i64;\n  requires c <= 1000000000000000000_i64;\n  requires u <= 1000_u64;\n} {\n  let small = a * b;\n  let large = a * c;\n  let rb = r0(x: b);\n  let free = a * rb;\n  let scaled = 3_u64 * u;\n  return small;\n}\n\nfn r0(x: i64) -> r: i64 pure {\n  return x;\n}\n";
    let fixture = fixture(items, "inner");
    let mut state = fixture.kept.state().expect("the state forms");
    walk_with(
        &fixture.kept.form,
        &fixture.kept.function,
        fixture.sources(),
        &mut state,
        Mode::Strict,
        Shortcuts::On,
    );
    let mut domains = Vec::new();
    for (block, body) in fixture.kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Define {
                operation:
                    operation @ IrOperation::Integer {
                        operation: IrIntegerOperation::MultiplyExact,
                        arguments,
                        ..
                    },
                ..
            } = instruction
            {
                let operands = arguments
                    .iter()
                    .map(|operand| state.class(*operand).expect("a class"))
                    .collect::<Vec<ValueId>>();
                let point = Point {
                    block: IrBlockId(u32::try_from(block).expect("a block id")),
                    index,
                };
                domains.push(row_domain(&mut state, point, operation, &operands).expect("judged"));
            }
        }
    }
    assert_eq!(
        domains,
        vec![Domain::Derived, Domain::NotDerived, Domain::NotDerived, Domain::Derived],
        "a * b fits, a * c leaves i64, a * r0(b) spans i64, 3 * u is linear"
    );
}

/// [DIAG-5] every rejection of a certificate carries a repair, and each
/// repair that rewrites a step is pinned by its applied source: carried out
/// as written, the certificate holds in a state that is not contradictory.
/// `DeleteSteps` and `ProveStepFirst` are pinned with F2 and F6.
#[test]
fn every_certificate_rejection_carries_a_repair() {
    let held = scaled("    use n times (p < k);\n    use (j < n);\n");
    let pairs = [
        (ONE_ARM.to_owned(), "bind-product", ONE_ARM.replace("  if flag {\n    let base = n * p;\n  }\n", "  let base = n * p;\n")),
        (scaled("    use n times (k < p);\n    use (j < n);\n"), "replace-or-delete-step", held.clone()),
        (scaled("    use n times (p < k);\n    use (j < n);\n    use (n > j);\n"), "delete-step", held.clone()),
        (scaled("    use (j < n);\n"), "add-step", held),
    ];
    for (rejected, kind, applied) in pairs {
        let (outcome, target) = fixture(&rejected, "inner").judge("fits", |_| ());
        let (repair, rendered) = match &outcome {
            Outcome::Rejected(rejection) => (rejection.repair().to_vec(), rejection.render()),
            Outcome::TargetNotDerived(judgment) => {
                let rejection = Rel6::of(&target, "fits", judgment);
                (rejection.repair.clone(), rejection.render())
            }
            other => panic!("a rejection: {other:?}"),
        };
        assert_eq!(repair.first().map(Alternative::kind), Some(kind), "{rendered}");
        assert!(rendered.contains("repair: ") && !rendered.contains('?'), "{rendered}");
        let applied = fixture(&applied, "inner");
        let (mut state, outcomes) = applied.walked();
        assert_eq!(outcomes, vec![Outcome::Holds], "the {kind} repair carried out holds");
        let (point, _) = invariant_point(&applied.kept.form, "fits");
        assert!(!contradictory(&mut state, point).expect("decided").0, "{kind}");
    }
}
