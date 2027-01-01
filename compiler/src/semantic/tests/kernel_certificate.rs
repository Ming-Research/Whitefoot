//! The checker's certificates [PRF-1, PRF-2] on small programs: a recording keeps the function's
//! analysis-phase form, the unit's contract table with the certificates as written, and the
//! relations the formation formed; the fact sources' walk judges each local invariant's
//! certificate at its point, and a test judges one again there with its steps edited.

use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrInstruction, IrIntegerOperation, IrOperation, IrProof,
};
use crate::semantic::kernel::certificate::recording::{Recording as Certificates, Records};
use crate::semantic::kernel::certificate::rejection::{
    Alternative, Condition, Disposition, Lookup, Rejection, Rel6,
};
use crate::semantic::kernel::certificate::written::{TypeInvariantName, WrittenPremise};
use crate::semantic::kernel::certificate::{
    self, Multiplicity, Named, Outcome, Premise, STEPS, Step, Target, over_values,
};
use crate::semantic::kernel::derive::{Outcome as Derived, Shortcuts, contradictory};
use crate::semantic::kernel::relation::Site;
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations};
use crate::semantic::kernel::relation::{
    Arguments, FormationFailure, Formed, Linear, Operand, Read, Refusal, Relation, Sum, Written,
    WrittenComparison, compare,
};
use crate::semantic::kernel::sources::derivation::{Derivation, Judged, One};
use crate::semantic::kernel::sources::obligations::{self, RecordKind};
use crate::semantic::kernel::sources::operations::integer_domain;
use crate::semantic::kernel::sources::{Goal, Slot, Sources};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::{CheckedType, IntegerType, NominalId};
use crate::{DeclarationId, NodePath, SemanticOutcome};

use super::with_semantics;

mod adversarial;
mod held_facts;
mod named;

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
    fixture_of(items, name, |_| true)
}

/// The fixture of the first function named `name` that `chosen` admits, one
/// instance of a generic function.
fn fixture_of(items: &str, name: &str, chosen: impl Fn(&KeptForm) -> bool) -> Fixture {
    let source = format!("{items}{MAIN}");
    let states = Recording::keeping(&[name]);
    let relations = Relations::start();
    let certificates = Certificates::start();
    let outcome = with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(_) => "accepted".to_owned(),
        other => format!("{other:?}"),
    });
    let certificates = certificates.finish();
    let relations = relations.finish();
    let (_, kept) = states.finish();
    let kept = kept
        .into_iter()
        .find(|form| form.function.name == name && chosen(form))
        .unwrap_or_else(|| panic!("{name} builds an analysis phase: {outcome}"));
    Fixture {
        kept,
        relations,
        certificates,
    }
}

impl Fixture {
    /// The state after the fact sources' walk, judged by the one
    /// derivation, which judges every invariant, and the sources it gave.
    fn sources(&self) -> (State<'_>, Sources) {
        let mut state = self.kept.state().expect("the state forms");
        let (sources, _) = self
            .kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        (state, sources)
    }

    /// The state after the walk, and each certificate's verdict as the walk
    /// judged it, in the order it judged them.
    fn walked(&self) -> (State<'_>, Vec<certificate::Outcome>) {
        let (state, sources) = self.sources();
        let outcomes = sources
            .certificates
            .into_iter()
            .map(|row| row.verdict)
            .collect();
        (state, outcomes)
    }

    /// The outcome the walk answered the local invariant named `name` with.
    fn invariant_outcome(&self, name: &str) -> Derived {
        let (_, node) = invariant_point(&self.kept, name);
        let (_, sources) = self.sources();
        let record = local_record(&self.kept, &node);
        let Slot::One(answer) = &sources.answers[record] else {
            panic!("{name} is answered: {:?}", sources.answers[record]);
        };
        answer.outcome.clone()
    }

    /// The steps of the certificate of the local invariant at `node`, as the
    /// walk reads them from the unit's contract table.
    fn steps(&self, node: &NodePath) -> Vec<Step> {
        let function = self.kept.function.id;
        let written = self
            .kept
            .contracts
            .certificate(function, node)
            .expect("the table keeps the certificate");
        self.kept.contracts.steps(function, written)
    }

    /// The certificate of `invariant`, its steps edited by `edit`, judged by
    /// the one derivation on the walk's facts at the invariant's point, with
    /// its target.
    fn judge(&self, invariant: &str, edit: impl FnOnce(&mut Vec<Step>)) -> (Outcome, Target) {
        self.judge_at(invariant, false, edit)
    }

    /// [`Self::judge`], where `at_template` says that the certificate's
    /// redundancy and repeated steps are judged at the generic body, and not
    /// here [FN-2].
    fn judge_at(
        &self,
        invariant: &str,
        at_template: bool,
        edit: impl FnOnce(&mut Vec<Step>),
    ) -> (Outcome, Target) {
        self.judge_with(invariant, at_template, |_, _| (), edit)
    }

    /// [`Self::judge_at`] in the walk's state as `prepare` leaves it at the
    /// invariant's point.
    fn judge_with(
        &self,
        invariant: &str,
        at_template: bool,
        prepare: impl FnOnce(&mut State<'_>, Point),
        edit: impl FnOnce(&mut Vec<Step>),
    ) -> (Outcome, Target) {
        let (mut state, _) = self.walked();
        let (point, node) = invariant_point(&self.kept, invariant);
        prepare(&mut state, point);
        let target = self.target(&mut state, point, &node);
        let mut steps = self.steps(&node);
        edit(&mut steps);
        let outcome = certificate::judge(
            &mut state,
            &mut One::new(Shortcuts::On),
            point,
            &target,
            &steps,
            at_template,
        )
        .expect("judged");
        (outcome, target)
    }

    fn target(&self, state: &mut State<'_>, point: Point, node: &NodePath) -> Target {
        let record = self
            .relations
            .iter()
            .rev()
            .find(|record| {
                record.site == Site::LocalInvariant && record.node.as_ref() == Some(node)
            })
            .expect("the invariant is formed");
        let Ok(Formed::Plain(relation)) = &record.new else {
            panic!("a plain relation: {:?}", record.new);
        };
        let goal = over_values(relation, &mut |read| state.value_of(point, read))
            .expect("a read")
            .expect("the state names every read");
        // Each part of a conjunction described in words between marks: the
        // walk spells each with the one renderer of relations.
        let parts = match &goal {
            Relation::And(parts) => (1..=parts.len())
                .map(|ordinal| format!("\u{ab}part {ordinal} of `{}`\u{bb}", record.spelling))
                .collect(),
            _ => vec![record.spelling.clone()],
        };
        Target {
            node: node.clone(),
            spelling: record.spelling.clone(),
            parts,
            goal,
        }
    }
}

/// Where the walk judges the local invariant named `name` of `kept`, its
/// record's point, and its statement.
fn invariant_point(kept: &KeptForm, name: &str) -> (Point, NodePath) {
    let node =
        kept.form
            .blocks
            .iter()
            .flat_map(|body| &body.instructions)
            .find_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(
                    proof,
                ))) if proof.name == name => Some(proof.node_path.clone()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{name} is a local invariant of the form"));
    let record = local_record(kept, &node);
    for (block, body) in kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation {
                record: placed,
            })) = instruction
                && *placed as usize == record
            {
                let block = IrBlockId(u32::try_from(block).expect("a block id"));
                return (Point { block, index }, node);
            }
        }
    }
    panic!("{name}'s record has a proof instruction");
}

/// The index of the local invariant record of the statement at `node`.
fn local_record(kept: &KeptForm, node: &NodePath) -> usize {
    kept.function
        .obligations
        .iter()
        .position(|record| {
            record.site == *node
                && obligations::kind(&kept.function, record) == RecordKind::LocalInvariant
        })
        .unwrap_or_else(|| panic!("the invariant at {node:?} has a record"))
}

fn prf1(outcome: &Outcome) -> &certificate::rejection::Prf1 {
    match outcome {
        Outcome::Rejected(Rejection::Prf1(payload)) => payload,
        other => panic!("a PRF-1 rejection: {other:?}"),
    }
}

/// Record even a rejected source that stops before building its analysis form.
fn step_formation(source: &str, name: &str, count: usize) -> Option<Outcome> {
    let relations = Relations::start();
    let certificates = Certificates::start();
    with_semantics(source.as_bytes(), |_| ());
    let certificates = certificates.finish();
    let relations = relations.finish();
    let cert = certificates
        .certificates
        .iter()
        .find(|cert| cert.name == name)
        .expect("recorded invariant");
    let steps = certificates.steps(&cert.invariant, &relations);
    assert_eq!(steps.len(), count);
    certificate::form(&steps)
}

/// [PRF-2] a separation certificate's steps form as a local invariant's do:
/// `range4-neg-wrong-arity` names `inv` with two values where its instance takes one, a step that
/// is not formed.
#[test]
fn a_separation_certificate_names_a_fact_with_the_count_of_values_it_takes() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/cases/range4-neg-wrong-arity.wf");
    let source = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{} reads: {error}", path.display()));
    let Some(Outcome::Rejected(Rejection::Prf2(payload))) = step_formation(&source, "apart", 1)
    else {
        panic!("PRF-2 for a count of values the instance does not take");
    };
    assert_eq!(payload.name, "inv");
    assert_eq!(payload.takes, Some(1));
}

/// [PRF-1, PRF-2] The type of the first value selects the invariant
/// even when that value or a later range argument has yet to arrive.
/// The active resolver needs a local name to reach certificate recording.
/// These plain invariants are outside PRF-2's lexical range lookup.
fn pending_named_step(callee: &str, premise: &str) {
    let source = |gap: &str, premise: &str| {
        format!(
            "struct Pair {{
  left: u64;
  right: u64;
  invariant ordered(pair): pair.left <= pair.right;
}}

struct Strip {{
  cells: Array<u64, 4>;
  invariant(run): forall low(k in 0_u64..run^.cells.len): run^.cells[k] <= 9_u64;
}}

fn pair() -> out: Pair pure waits {{
  return Pair(left: 1_u64, right: 2_u64);
}}

fn index() -> out: u64 pure waits {{
  return 0_u64;
}}

fn inner(strip: Strip) -> out: unit pure waits {{
  invariant ordered: 0_u64 <= 1_u64;
  invariant low: 0_u64 <= 1_u64;
  invariant absent: 0_u64 <= 1_u64;
  let pending = spawn {callee}();
  invariant ready: 0_u64 <= 1_u64 {{
    use {premise};
  }}
  {gap}let seen = pending;
  return unit;
}}
{MAIN}"
        )
    };
    let gap = "let other = 0_u64;\n  ";
    assert_eq!(step_formation(&source("", premise), "ready", 1), None);
    let unknown = step_formation(&source(gap, "absent(pending)"), "ready", 1);
    assert!(
        matches!(unknown, Some(Outcome::Rejected(Rejection::Prf2(ref p))) if p.found_by.is_empty()),
        "a genuine lookup failure: {unknown:?}"
    );
    let early = source(gap, premise);
    let outcome = step_formation(&early, "ready", 1).expect("pending argument");
    let payload = prf1(&outcome);
    let Condition::Pending(read) = &payload.condition else {
        panic!("{payload:?}")
    };
    assert_eq!(&payload.node, read.read.path());
    assert_eq!(
        read.read.coordinate().start().value(),
        early.find("pending);").unwrap() as u64
    );
    assert_eq!(read.binding, "pending");
    assert_eq!(
        read.declaration_text,
        format!("let pending = spawn {callee}();")
    );
    assert_eq!(read.join_text, "let seen = pending;");
    assert_eq!(
        payload.step.as_deref(),
        Some(format!("use {premise};").as_str())
    );
}

#[test]
fn a_pending_first_value_still_selects_its_type_invariant() {
    pending_named_step("pair", "ordered(pending)");
}

#[test]
fn a_pending_range_argument_keeps_the_first_values_type() {
    pending_named_step("index", "low(strip, pending)");
}

/// [REL-3, PRF-1] The target and the comparison only read a parameter.
/// The executable read delivers the multiplicity when it follows the proof
/// immediately. Check formation alone, before redundancy or product folding.
#[test]
fn a_pending_multiplicity_fails_step_formation() {
    let formation = |between: &str| {
        let source = format!(
            "fn worker() -> out: u64 pure waits {{
  return 3_u64;
}}

fn start(a: u64) -> r: u64 pure waits {{
  let pending = spawn worker();
  invariant ready: a >= 0_u64 {{
    use pending times (a >= 0_u64);
  }}
  {between}let seen = pending;
  return seen;
}}
{MAIN}"
        );
        step_formation(&source, "ready", 1)
    };
    assert_eq!(formation(""), None, "the multiplier is delivered");
    let outcome = formation("let other = a;\n  ").expect("the multiplier is pending");
    let Outcome::Rejected(rejection @ Rejection::Prf1(_)) = outcome else {
        panic!("expected a step formation rejection, got {outcome:?}");
    };
    let text = rejection.render();
    assert!(text.contains("binding: pending"), "{text}");
    assert!(text.contains("let seen = pending;"), "{text}");
}

/// [DIAG-5, PRF-1] Move only the proof to the existing executable join.
/// Its first step reads pending without needing a product before delivery.
/// The other two steps prove the same nonredundant target as in scaled.
#[test]
fn moving_the_proof_to_the_multiplier_join_holds() {
    const PROOF: &str = "  invariant fits: base + j < span {
    use pending times (0_u64 <= 1_u64);
    use n times (p < k);
    use (j < n);
  }
";
    let items = |before: &str, after: &str| {
        format!(
            "fn worker() -> out: u64 pure waits {{
  return 3_u64;
}}

fn inner(p: u64, k: u64, j: u64, n: u64) -> at: u64 pure waits contract {{
  requires n <= 1000_u64;
  requires k <= 1000_u64;
  requires p < k;
  requires j < n;
}} {{
  let span = n * k;
  let base = n * p;
  let pending = spawn worker();
{before}  let at = base + j;
{after}  let seen = pending;
  return at;
}}
"
        )
    };
    let applied = fixture(&items("", PROOF), "inner");
    let (mut state, outcomes) = applied.walked();
    assert_eq!(outcomes, vec![Outcome::Holds]);
    let (point, _) = invariant_point(&applied.kept, "fits");
    assert!(!contradictory(&mut state, point).expect("decided").0);

    let rejected = format!("{}{MAIN}", items(PROOF, ""));
    let outcome = step_formation(&rejected, "fits", 3).expect("the first multiplier is pending");
    let Outcome::Rejected(rejection @ Rejection::Prf1(_)) = outcome else {
        panic!("expected a repair for the pending multiplier, got {outcome:?}");
    };
    let text = rejection.render();
    assert!(text.contains("binding: pending"), "{text}");
    assert!(text.contains("let seen = pending;"), "{text}");
    assert!(text.contains("let pending = spawn worker();"), "{text}");
    assert_eq!(
        rejection
            .repair()
            .iter()
            .map(Alternative::kind)
            .collect::<Vec<_>>(),
        vec!["move-to-join"]
    );
    assert!(text.contains("repair: a proof does not join a spawned call. Use its result in the proof only where executable code has joined it, moving a local invariant immediately before that statement if its other operands are available there"), "{text}");
}

/// The only certificate of `inner`, as written.
fn verdict(items: &str) -> Outcome {
    verdict_and_record(&fixture(items, "inner")).0
}

/// The walk's certificate verdict and the corresponding local invariant
/// record. A judged record is proved exactly when the certificate holds.
fn verdict_and_record(fixture: &Fixture) -> (Outcome, Slot) {
    let (_, mut sources) = fixture.sources();
    let [row] = sources.certificates.as_slice() else {
        panic!("one certificate is judged: {:?}", sources.certificates);
    };
    let outcome = row.verdict.clone();
    let slot = sources
        .answers
        .swap_remove(local_record(&fixture.kept, &row.node));
    if !matches!(outcome, Outcome::Unsupported { .. }) {
        let Slot::One(answer) = &slot else {
            panic!(
                "the walk answers the record: {slot:?}, {:?}",
                sources.unanswered
            );
        };
        assert_eq!(
            answer.outcome == Derived::Proved,
            outcome == Outcome::Holds,
            "{outcome:?}, {answer:?}"
        );
    }
    (outcome, slot)
}

/// [PRF-1] probing the join rules out 3 where x < 3. The basis still
/// allows 2, so the certificate must establish its step even though
/// probing proves the target without it.
#[test]
fn a_target_proved_by_probing_still_requires_each_step() {
    let items = "fn inner(n: u64) -> r: u64 pure {
  let x = if n < 10_u64 {
    give 1_u64;
  } else {
    give 3_u64;
  }
  if x < 3_u64 {
    invariant tiny: x <= 1_u64 {
      use (n < 1_u64);
    }
  }
  return x;
}
";
    let plain = items.replace(" {\n      use (n < 1_u64);\n    }", ";");
    assert_eq!(
        fixture(&plain, "inner").invariant_outcome("tiny"),
        Derived::Proved
    );
    assert_eq!(prf1(&verdict(items)).condition, Condition::Derivation);
}

/// [PRF-1] a multiplied comparison step makes a target derivable that is
/// open without it: its products fold to `base` and `span`, the results of
/// the two multiplications whose domains the requirements give, and the
/// target follows from the steps together (F1).
#[test]
fn a_multiplied_step_makes_its_target_derivable() {
    assert_eq!(
        verdict(&scaled("    use n times (p < k);\n    use (j < n);\n")),
        Outcome::Holds
    );
    let fixture = fixture(
        &scaled("    use n times (p < k);\n    use (j < n);\n"),
        "inner",
    );
    let (outcome, target) = fixture.judge("fits", |steps| {
        steps.remove(0);
    });
    let Outcome::TargetNotDerived(judgment) = &outcome else {
        panic!("the target is not derived without the multiplied step: {outcome:?}");
    };
    assert!(
        matches!(judgment.outcome, Derived::Open { .. }),
        "{judgment:?}"
    );
    // [REL-6] the local invariant rejects with its own payload (F10).
    let rejection = Rel6::of(&target, "fits", judgment);
    assert_eq!(rejection.disposition, Disposition::Unproved);
    assert_eq!(rejection.place, "fits");
    assert_eq!(rejection.node, target.node);
    assert_eq!(
        rejection.repair.first().map(Alternative::kind),
        Some("add-step")
    );
    assert!(
        rejection.render().starts_with("[REL-6]"),
        "{}",
        rejection.render()
    );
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
    assert_eq!(
        payload
            .derivation
            .as_ref()
            .map(|derivation| derivation.disposition),
        Some(Disposition::Redundant)
    );
    assert_eq!(payload.repair, vec![Alternative::DeleteSteps]);
    // The repair carried out: no step, and the target is proved in a state
    // that is not contradictory.
    let applied = fixture(
        "fn inner(j: u64, n: u64) -> r: u64 pure contract {\n  requires j < n;\n} {\n  invariant fits: j < n;\n  return j;\n}\n",
        "inner",
    );
    assert_eq!(applied.invariant_outcome("fits"), Derived::Proved);
    let (mut state, _) = applied.sources();
    let (point, _) = invariant_point(&applied.kept, "fits");
    assert!(!contradictory(&mut state, point).expect("decided").0);
}

/// [PRF-1, DER-3] a certificate for a conjunction is redundant where the
/// basis decides each part, and needed where one part is not known: `b` is
/// bounded inside the branch and not before it.
#[test]
fn a_certificate_for_known_parts_is_redundant() {
    let fixture = fixture(
        "fn inner(a: u64, b: u64) -> r: u64 pure contract {\n  requires a <= 4_u64;\n} {\n  invariant first: a <= 4_u64 {\n    use (a <= 4_u64);\n  }\n  if b <= 6_u64 {\n    invariant second: b <= 6_u64;\n  }\n  return a;\n}\n",
        "inner",
    );
    let (mut state, _) = fixture.sources();
    let (outside, first) = invariant_point(&fixture.kept, "first");
    let (inside, second) = invariant_point(&fixture.kept, "second");
    let steps = fixture.steps(&first);
    let mut goals = vec![fixture.target(&mut state, outside, &first).goal];
    goals.push(fixture.target(&mut state, inside, &second).goal);
    let target = Target {
        node: first,
        spelling: "band(a <= 4_u64, b <= 6_u64)".to_owned(),
        parts: vec!["a <= 4_u64".to_owned(), "b <= 6_u64".to_owned()],
        goal: Relation::And(goals),
    };
    let mut judged = |point| {
        certificate::judge(
            &mut state,
            &mut One::new(Shortcuts::On),
            point,
            &target,
            &steps,
            false,
        )
        .expect("judged")
    };
    assert_eq!(prf1(&judged(inside)).condition, Condition::Redundant);
    let before = judged(outside);
    assert!(matches!(before, Outcome::TargetNotDerived(_)), "{before:?}");
}

/// The certificate of `fits` with one step whose target the basis decides
/// from the requirement, so that it is redundant [DER-3].
const REDUNDANT: &str = "fn inner(j: u64, n: u64) -> r: u64 pure contract {\n  requires j < n;\n} {\n  invariant fits: j < n {\n    use (j < n);\n  }\n  return j;\n}\n";

/// A plain fact the formation formed in `fixture`: one of its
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
        node: NodePath {
            components: vec![9],
        },
        spelling: "use fact(j);".to_owned(),
        premise: Premise::Named(Named {
            name: "fact".to_owned(),
            arguments: Ok(Arguments {
                values: vec![
                    Operand::Integer(
                        Linear::constant(0),
                        CheckedType::Integer(IntegerType::U64)
                    );
                    count
                ],
                checks: Vec::new(),
            }),
            lexical: lexical.then(|| {
                Ok((
                    NodePath {
                        components: vec![8],
                    },
                    found.clone(),
                ))
            }),
            by_type: by_type.then(|| {
                Ok(certificate::TypeInvariant {
                    formed: Box::new(found.clone()),
                    bound: None,
                })
            }),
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
        let (outcome, _) = fixture.judge("fits", |steps| {
            steps.push(named_step(&found, lexical, by_type, 0))
        });
        let Outcome::Rejected(Rejection::Prf2(payload)) = &outcome else {
            panic!("PRF-2 before redundancy: {outcome:?}");
        };
        assert_eq!(payload.found_by.len(), found_by);
        assert_eq!(payload.takes, None);
        assert_eq!(
            payload.node,
            NodePath {
                components: vec![9]
            }
        );
    }
    // One lookup finds a plain fact, which takes no value: one written
    // value is a wrong count.
    let (outcome, _) = fixture.judge("fits", |steps| {
        steps.push(named_step(&found, true, false, 1))
    });
    let Outcome::Rejected(Rejection::Prf2(payload)) = &outcome else {
        panic!("PRF-2 for a wrong count: {outcome:?}");
    };
    assert_eq!(payload.takes, Some(0));
    assert_eq!(
        payload.repair.first().map(Alternative::kind),
        Some("write-values")
    );
    // A name the lexical lookup finds whose range fact the formation
    // did not form is the compiler's gap, not a lookup's failure.
    let (outcome, _) = fixture.judge("fits", |steps| {
        let mut step = named_step(&found, true, false, 0);
        if let Premise::Named(named) = &mut step.premise {
            named.lexical = Some(Err("not formed".to_owned()));
        }
        steps.push(step);
    });
    assert!(
        matches!(outcome, Outcome::Unsupported { .. }),
        "{outcome:?}"
    );
}

/// [PRF-1, REL-5] a step that does not form rejects at the node the
/// formation refuses, before the certificate's redundancy, and is found with
/// no state (the formation case).
#[test]
fn a_step_that_does_not_form_rejects_before_redundancy() {
    let fixture = fixture(REDUNDANT, "inner");
    let unformed = Step {
        node: NodePath {
            components: vec![8],
        },
        spelling: "use (j * n < n);".to_owned(),
        premise: Premise::Comparison {
            relation: Err(FormationFailure::Refused {
                node: NodePath {
                    components: vec![8, 1],
                },
                reason: Refusal::Product,
            }),
            shape: None,
            multiplicity: None,
            subscripts: Vec::new(),
            payloads: Vec::new(),
        },
    };
    let (_, node) = invariant_point(&fixture.kept, "fits");
    let mut steps = fixture.steps(&node);
    assert_eq!(certificate::form(&steps), None, "the written steps form");
    steps.push(unformed.clone());
    let stateless = certificate::form(&steps).expect("a formation failure needs no state");
    let (outcome, _) = fixture.judge("fits", |steps| steps.push(unformed));
    assert_eq!(outcome, stateless);
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Formation);
    assert_eq!(
        payload.node,
        NodePath {
            components: vec![8, 1]
        }
    );
    assert_eq!(
        payload
            .repair
            .iter()
            .map(Alternative::kind)
            .collect::<Vec<_>>(),
        vec!["form-step", "delete-step"]
    );
    // A step the recorder could not read is the compiler's gap: the
    // certificate is judged unsupported, never redundant or holding.
    let unread = Step {
        node: NodePath {
            components: vec![8],
        },
        spelling: "use m times (j < n);".to_owned(),
        premise: Premise::Unread("its multiplicity does not resolve".to_owned()),
    };
    let mut steps = fixture.steps(&node);
    steps.push(unread.clone());
    let stateless = certificate::form(&steps);
    assert!(
        matches!(stateless, Some(Outcome::Unsupported { .. })),
        "{stateless:?}"
    );
    let (outcome, _) = fixture.judge("fits", |steps| steps.push(unread));
    assert_eq!(Some(outcome), stateless);
}

/// [PRF-1, PRF-2] a named step whose name one lookup finds at the count its
/// instance takes forms; its certificate is judged for redundancy and its
/// count of steps, and then stops as unsupported where the lexical lookup
/// found a plain fact, of which no instance is formed: the lexical lookup
/// finds only range facts, so this is the compiler's gap.
#[test]
fn a_named_step_whose_lookups_pass_stops_after_the_count() {
    let redundant = fixture(REDUNDANT, "inner");
    let found = requirement(&redundant);
    let (outcome, _) = redundant.judge("fits", |steps| {
        steps.push(named_step(&found, true, false, 0))
    });
    assert_eq!(prf1(&outcome).condition, Condition::Redundant);
    let open = fixture(
        &scaled("    use n times (p < k);\n    use (j < n);\n"),
        "inner",
    );
    let found = requirement(&open);
    let (outcome, _) = open.judge("fits", |steps| {
        steps.push(named_step(&found, true, false, 0))
    });
    assert!(
        matches!(outcome, Outcome::Unsupported { .. }),
        "{outcome:?}"
    );
    let (outcome, _) = open.judge("fits", |steps| {
        steps.resize(STEPS + 1, named_step(&found, true, false, 0))
    });
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Count { steps: STEPS + 1 }
    );
}

/// [PRF-2, INV-2, FN-2] the type lookup finds a name only among the
/// invariants the struct of the first written value's type declares: a
/// part's invariant is not found on the whole, nor the whole's on the part,
/// and a first value of no struct's type finds none; a value of a generic
/// struct's instance, `Pair<u64>`, finds what `Pair<T>` declares.
#[test]
fn the_type_lookup_reads_the_first_value_s_type() {
    let items = "struct Part {\n  value: u64;\n  invariant part_ok(part): part.value <= 10_u64;\n}\n\nstruct Whole {\n  part: Part;\n  count: u64;\n  invariant whole_ok(whole): whole.count <= 5_u64;\n}\n\nfn inner(whole: Whole) -> r: u64 pure {\n  return whole.count;\n}\n\nfn other(part: Part) -> r: u64 pure {\n  return part.value;\n}\n";
    let fixture = fixture(items, "inner");
    let declaration = |name: &str, ty: &str| {
        let nominal = fixture
            .kept
            .nominals
            .iter()
            .find(|item| item.name == ty)
            .expect("the struct type");
        fixture
            .certificates
            .type_invariants
            .iter()
            .find(|declared| declared.name == name)
            .map(|declared| (declared.declaration, nominal.id))
            .unwrap_or_else(|| panic!("{name} is recorded"))
    };
    // The lookup the walk reads, the unit's contract table's, and the one
    // over a test's recording agree.
    let lookup = |name: &str, first: Option<(DeclarationId, NominalId)>| {
        let table =
            first.and_then(|(decl, ty)| fixture.kept.contracts.type_invariant(name, decl, ty));
        let recorded =
            fixture
                .certificates
                .type_lookup(name, first.map(|(decl, _)| decl), &fixture.relations);
        assert_eq!(table, recorded, "{name}");
        table
    };
    let (part, whole) = (
        declaration("part_ok", "Part"),
        declaration("whole_ok", "Whole"),
    );
    assert!(
        matches!(lookup("part_ok", Some(part)), Some(Ok(_))),
        "{:?}",
        lookup("part_ok", Some(part))
    );
    assert!(
        matches!(lookup("whole_ok", Some(whole)), Some(Ok(_))),
        "{:?}",
        lookup("whole_ok", Some(whole))
    );
    assert_eq!(
        lookup("part_ok", Some(whole)),
        None,
        "a part's invariant on the whole"
    );
    assert_eq!(
        lookup("whole_ok", Some(part)),
        None,
        "the whole's invariant on its part"
    );
    assert_eq!(
        lookup("part_ok", None),
        None,
        "a first value of no struct's type"
    );
    // Two instances of one generic struct record that struct, whatever their substitutions. The
    // struct's invariant `valid` is added to the records, and the step `use valid(a, 0_u64);` at a
    // `Pair<u64>` then finds it by both lookups, `valid` being a range requirement in scope too.
    let source = format!("{GENERIC_PAIR}{MAIN}");
    let relations = Relations::start();
    let certificates = Certificates::start();
    with_semantics(source.as_bytes(), |_| ());
    let mut certificates = certificates.finish();
    let relations = relations.finish();
    let written = certificates
        .certificates
        .first()
        .expect("the certificate is recorded")
        .clone();
    let first_types = written
        .steps
        .iter()
        .map(|step| match &step.premise {
            WrittenPremise::Named { first_type, .. } => *first_type,
            other => panic!("a named step: {other:?}"),
        })
        .collect::<Vec<_>>();
    let [Some((pair, first)), Some((second_pair, second))] = first_types.as_slice() else {
        panic!("two named steps at a struct's instance: {first_types:?}");
    };
    assert_eq!(
        pair, second_pair,
        "`Pair<u64>` and `Pair<u32>` instantiate one struct"
    );
    assert_ne!(first, second, "the substitutions select distinct types");
    certificates.type_invariants.push(TypeInvariantName {
        declaration: *pair,
        name: "valid".to_owned(),
        node: written.invariant.clone(),
    });
    let steps = certificates.steps(&written.invariant, &relations);
    let Some(Outcome::Rejected(Rejection::Prf2(payload))) = certificate::form(&steps) else {
        panic!(
            "PRF-2 for a name both lookups find: {:?}",
            certificate::form(&steps)
        );
    };
    assert_eq!(payload.found_by, vec![Lookup::Lexical, Lookup::Type]);
}

/// A generic struct, two of its instances, and steps named as the
/// function's range requirement at a value of each.
const GENERIC_PAIR: &str = "struct Pair<T: copy> {\n  item: T;\n  left: u64;\n}\n\nfn inner(a: Pair<u64>, b: Pair<u32>, targets: &Array<u64, 4>) -> r: u64 reads(targets) contract {\n  requires forall valid(j in 0_u64..4_u64): targets^[j] < 4_u64;\n} {\n  let t = targets^[0_u64];\n  invariant bounded: t < 4_u64 {\n    use valid(a, 0_u64);\n    use valid(b, 0_u64);\n  }\n  return t;\n}\n";

/// [PRF-1] two steps that state one comparison as DER-1 writes it reject at
/// the later, whatever their spellings: `j < n` and `n > j` (F3).
#[test]
fn a_repeated_step_rejects_at_the_later() {
    let outcome = verdict(&scaled(
        "    use n times (p < k);\n    use (j < n);\n    use (n > j);\n",
    ));
    let payload = prf1(&outcome);
    assert_eq!(
        payload.condition,
        Condition::Repeated {
            earlier: "use (j < n);".to_owned()
        }
    );
    assert_eq!(payload.step.as_deref(), Some("use (n > j);"));
    let fixture = fixture(
        &scaled("    use n times (p < k);\n    use (j < n);\n    use (n > j);\n"),
        "inner",
    );
    let (_, node) = invariant_point(&fixture.kept, "fits");
    let written = fixture.certificates.certificate(&node).expect("recorded");
    assert_eq!(
        payload.node, written.steps[2].node,
        "at the later step's node"
    );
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
    let outcome = verdict(&scaled(
        "    use n times (j < n);\n    use n times (p < k);\n",
    ));
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Fold {
            term: 1,
            iteration: false
        }
    );
    assert_eq!(
        prf1(&outcome).repair.first().map(Alternative::kind),
        Some("bind-product")
    );
    // The multiplication of n by p in one arm only.
    assert!(matches!(
        prf1(&verdict(ONE_ARM)).condition,
        Condition::Fold { .. }
    ));
    // Corner products past the operand type's range: no domain.
    let wide = "fn inner(p: u8, k: u8, n: u8) -> at: u8 pure contract {\n  requires n <= 100_u8;\n  requires k <= 100_u8;\n  requires p < k;\n} {\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base < span {\n    use n times (p < k);\n  }\n  return base;\n}\n";
    assert!(matches!(
        prf1(&verdict(wide)).condition,
        Condition::Fold { .. }
    ));
    // A false comparison is refuted before any product folds.
    let outcome = verdict(&scaled("    use n times (k < p);\n    use (j < n);\n"));
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation);
    assert_eq!(
        payload
            .derivation
            .as_ref()
            .map(|derivation| derivation.disposition),
        Some(Disposition::Refuted)
    );
    assert_eq!(
        payload.repair.first().map(Alternative::kind),
        Some("replace-or-delete-step")
    );
}

/// The function of `scaled` with both orders of the product applied and the
/// target `target`.
fn both_orders(target: &str) -> String {
    format!(
        "fn inner(p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {{\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  let other = p * n;\n  invariant fits: {target} {{\n    use n times (p < k);\n    use (j < n);\n  }}\n  return other;\n}}\n"
    )
}

/// [STATE-3, PRF-1] `n * p` and `p * n` are one value: a certificate whose
/// step scales by `n` proves a target over either of them, and over the value
/// of a join whose arms compute one order each. A false target over them
/// stays unproved.
#[test]
fn a_product_is_one_value_in_both_orders() {
    for target in ["base + j < span", "other + j < span"] {
        let outcome = verdict(&both_orders(target));
        assert_eq!(outcome, Outcome::Holds, "{target}");
    }
    let arms = "fn inner(p: u64, k: u64, n: u64, flag: Bool) -> at: u64 pure contract {\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n} {\n  let span = n * k;\n  let base = 0_u64;\n  if flag {\n    set base = n * p;\n  } else {\n    set base = p * n;\n  }\n  invariant fits: base <= span {\n    use n times (p < k);\n  }\n  return base;\n}\n";
    assert_eq!(verdict(arms), Outcome::Holds);
    let outcome = verdict(&both_orders("span < other + j"));
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
}

/// [PRF-1] an unproved step rejects with the repair that establishes it
/// first; carried out as a requirement, the certificate holds (F6).
#[test]
fn an_unproved_step_is_established_first() {
    let unproved =
        scaled("    use n times (p < k);\n    use (j < n);\n").replace("  requires j < n;\n", "");
    let outcome = verdict(&unproved);
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation);
    assert_eq!(
        payload
            .derivation
            .as_ref()
            .map(|derivation| derivation.disposition),
        Some(Disposition::Unproved)
    );
    assert_eq!(
        payload.repair.first().map(Alternative::kind),
        Some("prove-step-first")
    );
    let applied = fixture(
        &scaled("    use n times (p < k);\n    use (j < n);\n"),
        "inner",
    );
    let (mut state, outcomes) = applied.walked();
    assert_eq!(outcomes, vec![Outcome::Holds]);
    let (point, _) = invariant_point(&applied.kept, "fits");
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
    let fixture = fixture(
        &scaled("    use n times (p < k);\n    use (j < n);\n"),
        "inner",
    );
    let (outcome, _) = fixture.judge("fits", |steps| signed(steps));
    assert!(
        matches!(prf1(&outcome).condition, Condition::Multiplicity { .. }),
        "{outcome:?}"
    );
    assert_eq!(
        prf1(&outcome).repair.first().map(Alternative::kind),
        Some("bind-unsigned")
    );
    let refused = || {
        Err(FormationFailure::Refused {
            node: NodePath {
                components: vec![8, 1],
            },
            reason: Refusal::Product,
        })
    };
    let (outcome, _) = fixture.judge("fits", |steps| {
        signed(steps);
        comparison(steps, refused());
    });
    assert!(
        matches!(prf1(&outcome).condition, Condition::Multiplicity { .. }),
        "{outcome:?}"
    );
    let (outcome, _) = fixture.judge("fits", |steps| comparison(steps, refused()));
    assert_eq!(prf1(&outcome).condition, Condition::Formation);
    // A scaled `!=` is judged as written, though its comparison forms as a
    // constant, as `p != p` forms `false`. Today's front end refuses `==`
    // and `!=` in any step before an analysis phase, so it is built on a
    // recorded step.
    let (outcome, _) = fixture.judge("fits", |steps| {
        if let Premise::Comparison {
            relation,
            shape: Some(shape),
            ..
        } = &mut steps[0].premise
        {
            *relation = Ok(Relation::False);
            shape.written = Written::NotEqual;
        }
    });
    let payload = prf1(&outcome);
    assert_eq!(
        payload.condition,
        Condition::Multiplicity {
            reason: "a multiplied step's comparison is not one of `<`, `<=`, `==`, `>=` and `>`"
        },
        "{outcome:?}"
    );
    assert_eq!(payload.step.as_deref(), Some("use n times (p < k);"));
    assert_eq!(
        payload
            .repair
            .iter()
            .map(Alternative::kind)
            .collect::<Vec<_>>(),
        vec!["delete-step"]
    );
}

/// [PRF-1] a multiplied step comparing values that are not integers, such
/// as two Bools' `==`, fails among the conditions of its multiplicity as it
/// forms: before the certificate's redundancy, before another step's
/// repeat and before the step's own derivation, whose comparison here is
/// refuted. The repair deletes it, since no binding gives a product of its
/// sides. Today's front end refuses `==` in any step before an analysis
/// phase, so the comparison's sides are set on a recorded step.
#[test]
fn a_multiplied_comparison_of_non_integers_fails_at_its_multiplicity() {
    let non_integers = |steps: &mut Vec<Step>| {
        if let Premise::Comparison { shape, .. } = &mut steps[0].premise {
            *shape = Some(WrittenComparison {
                written: Written::Equal,
                bound: None,
            });
        }
    };
    let repeated = scaled("    use n times (k < p);\n    use (j < n);\n    use (n > j);\n");
    for (items, spelling) in [
        (SCALED_REDUNDANT, "use n times (j < n);"),
        (repeated.as_str(), "use n times (k < p);"),
    ] {
        let (outcome, _) = fixture(items, "inner").judge("fits", non_integers);
        let payload = prf1(&outcome);
        assert_eq!(
            payload.condition,
            Condition::Multiplicity {
                reason: "a multiplied step's comparison is not between two integers"
            },
            "{outcome:?}"
        );
        assert_eq!(payload.step.as_deref(), Some(spelling));
        assert_eq!(
            payload.repair,
            vec![Alternative::DeleteStep {
                step: spelling.to_owned()
            }]
        );
    }
}

/// A certificate with one multiplied step whose target the requirement
/// already gives.
const SCALED_REDUNDANT: &str = "fn inner(j: u64, n: u64) -> r: u64 pure contract {\n  requires j < n;\n} {\n  invariant fits: j < n {\n    use n times (j < n);\n  }\n  return j;\n}\n";

/// [PRF-1] a certificate holds at most 4096 steps: one more rejects at the
/// count, at the first step beyond it, before a repeated step, and 4096 do
/// not (F7).
#[test]
fn a_certificate_holds_at_most_4096_steps() {
    let fixture = fixture(
        &scaled("    use n times (p < k);\n    use (j < n);\n"),
        "inner",
    );
    let beyond = NodePath {
        components: vec![99],
    };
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
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Count { steps: STEPS + 1 }
    );
    assert_eq!(
        prf1(&outcome).node,
        beyond,
        "the count fails at the first step beyond it"
    );
    assert_eq!(prf1(&outcome).repair, vec![Alternative::SplitTarget]);
    let (outcome, _) = fixture.judge("fits", repeated(STEPS));
    assert!(
        matches!(prf1(&outcome).condition, Condition::Repeated { .. }),
        "{outcome:?}"
    );
}

/// [PRF-1, REL-5] a step's comparison forms as a local invariant's relation
/// forms: `use (j < n);` forms the relation of `invariant less: j < n;`.
#[test]
fn a_step_s_comparison_forms_as_an_invariant() {
    let items = scaled("    use n times (p < k);\n    use (j < n);\n").replace(
        "  invariant fits:",
        "  invariant less: j < n;\n  invariant fits:",
    );
    let fixture = fixture(&items, "inner");
    let (_, fits) = invariant_point(&fixture.kept, "fits");
    let (_, less) = invariant_point(&fixture.kept, "less");
    let written = fixture.certificates.certificate(&fits).expect("recorded");
    let WrittenPremise::Comparison {
        formed: Ok(step), ..
    } = &written.steps[1].premise
    else {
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

/// [OP-17, OP-18] the exact `*` row's domain, as a multiplied step's fold
/// asks the walk's derivation for it: a constant operand is judged as the
/// linear relation; otherwise the four corner products of the operands'
/// intervals lie in the type's range, a negative corner among them, and an
/// operand unbounded on a side derives none.
#[test]
fn the_exact_multiplication_s_domain_is_its_four_corners() {
    let items = "fn inner(a: i64, b: i64, c: i64, u: u64) -> r: i64 pure contract {\n  requires a >= -10_i64;\n  requires a <= 10_i64;\n  requires b >= -1000_i64;\n  requires b <= 1000_i64;\n  requires c >= -1000000000000000000_i64;\n  requires c <= 1000000000000000000_i64;\n  requires u <= 1000_u64;\n} {\n  let small = a * b;\n  let large = a * c;\n  let rb = r0(x: b);\n  let free = a * rb;\n  let scaled = 3_u64 * u;\n  return small;\n}\n\nfn r0(x: i64) -> r: i64 pure {\n  return x;\n}\n";
    let fixture = fixture(items, "inner");
    let (mut state, _) = fixture.sources();
    let mut one = One::new(Shortcuts::On);
    let mut domains = Vec::new();
    for (block, body) in fixture.kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Define {
                operation:
                    IrOperation::Integer {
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
                let ty = state.type_of(operands[0]).expect("an integer operand");
                let domain = integer_domain(IrIntegerOperation::MultiplyExact, ty, &operands)
                    .expect("the exact row's domain");
                let judged = one
                    .judge(&mut state, point, &Goal::relation(domain))
                    .expect("judged")
                    .expect("posed");
                domains.push(judged.outcome == Derived::Proved);
            }
        }
    }
    assert_eq!(
        domains,
        vec![true, false, false, true],
        "a * b fits, a * c leaves i64, a * r0(b) spans i64, 3 * u is linear"
    );
}

/// [REL-6] the first atom not derived is the first part of the residual,
/// spelled as that part of the target is written: the second part where it
/// alone is left or comes first, never a part that is proved; the whole
/// target where the residual is the goal.
#[test]
fn the_first_atom_not_derived_is_the_residual_s_first_part() {
    let equal = |left: u32, right: u32| {
        compare(
            &Sum::term(ValueId(left)),
            Written::Equal,
            &Sum::term(ValueId(right)),
        )
    };
    let parts = vec![equal(0, 1), equal(2, 3), equal(4, 5)];
    let target = Target {
        node: NodePath {
            components: vec![7],
        },
        spelling: "band(band(a == b, c == d), e == f)".to_owned(),
        parts: vec![
            "a == b".to_owned(),
            "c == d".to_owned(),
            "e == f".to_owned(),
        ],
        goal: Relation::And(parts.clone()),
    };
    let open = |residual: Vec<Relation<ValueId>>| Judged {
        outcome: Derived::Open {
            undecided: Vec::new(),
        },
        residual,
        endpoint: None,
        conclusion: None,
    };
    let first = |target: &Target, residual: Vec<Relation<ValueId>>| {
        Rel6::of(target, "same", &open(residual)).first_atom
    };
    assert_eq!(first(&target, vec![parts[1].clone()]), "c == d");
    assert_eq!(
        first(&target, vec![parts[1].clone(), parts[2].clone()]),
        "c == d"
    );
    assert_eq!(first(&target, vec![parts[2].clone()]), "e == f");
    let whole = Target {
        spelling: "j < n".to_owned(),
        parts: vec!["j < n".to_owned()],
        goal: parts[0].clone(),
        ..target.clone()
    };
    assert_eq!(first(&whole, vec![parts[0].clone()]), "j < n");
}

/// [DIAG-1, PRF-1] an open step's residual names, after the step, each join
/// whose choice the derivation left undecided, described in words between
/// marks, a join having no source spelling: `n <= x` is open where `x` is
/// 1 or 2 by the arm a branch's join was reached by, and neither arm's
/// probing refutes its negation `x < n` (n is 2 to 9 in the first arm, 10
/// or more in the second), nor the step itself (n is 0 in the first).
#[test]
fn an_open_step_s_residual_names_its_undecided_joins() {
    let items = "fn pick(n: u64) -> r: u64 pure {\n  let x = if n < 10_u64 {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  invariant one: x == n {\n    use (n <= x);\n  }\n  return x;\n}\n";
    let fixture = fixture(items, "pick");
    let (outcome, _) = fixture.judge("one", |_| ());
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation, "{outcome:?}");
    let derivation = payload.derivation.as_ref().expect("a derivation");
    assert_eq!(derivation.disposition, Disposition::Unproved);
    assert_eq!(
        derivation.residual,
        vec![
            "use (n <= x);".to_owned(),
            "\u{ab}the join where 2 paths of a branch meet, its choice undecided\u{bb}".to_owned()
        ]
    );
    let Outcome::Rejected(rejection) = &outcome else {
        panic!("a rejection: {outcome:?}");
    };
    assert!(!rejection.render().contains('?'), "{}", rejection.render());
}

/// [DIAG-5] every rejection of a certificate carries a repair, and each
/// repair that rewrites a step is pinned by its applied source: carried out
/// as written, the certificate holds in a state that is not contradictory.
/// `DeleteSteps` and `ProveStepFirst` are pinned with F2 and F6.
#[test]
fn every_certificate_rejection_carries_a_repair() {
    let held = scaled("    use n times (p < k);\n    use (j < n);\n");
    let pairs = [
        (
            ONE_ARM.to_owned(),
            "bind-product",
            ONE_ARM.replace(
                "  if flag {\n    let base = n * p;\n  }\n",
                "  let base = n * p;\n",
            ),
        ),
        (
            scaled("    use n times (k < p);\n    use (j < n);\n"),
            "replace-or-delete-step",
            held.clone(),
        ),
        (
            scaled("    use n times (p < k);\n    use (j < n);\n    use (n > j);\n"),
            "delete-step",
            held.clone(),
        ),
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
        assert_eq!(
            repair.first().map(Alternative::kind),
            Some(kind),
            "{rendered}"
        );
        assert!(
            rendered.contains("repair: ") && !rendered.contains('?'),
            "{rendered}"
        );
        let applied = fixture(&applied, "inner");
        let (mut state, outcomes) = applied.walked();
        assert_eq!(
            outcomes,
            vec![Outcome::Holds],
            "the {kind} repair carried out holds"
        );
        let (point, _) = invariant_point(&applied.kept, "fits");
        assert!(
            !contradictory(&mut state, point).expect("decided").0,
            "{kind}"
        );
    }
}
