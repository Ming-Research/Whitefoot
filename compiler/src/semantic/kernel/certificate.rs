//! C6, certificates [PRF-1, PRF-2]: the steps written after a local
//! invariant, each holding in the entering state without the other steps,
//! by the one derivation [DER-1] or as the instance of a range fact that
//! state holds, then added together to the problem of the certificate's
//! target.
//!
//! [`judge`] takes a target and its steps at the entering point, the steps
//! formed by the relation formation (C5) and their reads named by the state
//! (C2), and derives each through the walk's derivation (C3). It returns
//! whether the certificate holds, the first rejection in PRF-1's order, or
//! the target not derived with the steps, which the place that owes the
//! target rejects with its own rule [REL-6, PAR-3]. [`form`] judges, with no
//! state, what comes first in that order: each step's formation and
//! multiplicity and a named step's lookups. Neither entry depends on which
//! place owes the target: a local invariant's relation is judged by the
//! walk (`invariant::local`), and a counted loop's separation obligation by
//! the overlap permission (`permission::apart`), each through [`Owed`].
//!
//! A named step states the instance of the fact its name is found for, at
//! its written values [PRF-2]. A range fact the lexical lookup finds is the
//! fact of the state at the step that the relation formation formed for it,
//! read at the point and over the versions the state holds it at, so a write
//! after it does not change what its instance says. A type invariant is read
//! over the first written value at the step. Where the state holds the fact
//! under no condition its instance holds with it, and the step owes only that
//! its written values' own reads are defined [PRF-1].
//!
//! - [`written`] holds each certificate as written, which the unit's contract
//!   table keeps for the walk.
//! - [`rejection`] holds the payloads PRF-1, PRF-2 and REL-6 carry, and each
//!   condition's repair.

#[cfg(test)]
pub(crate) mod recording;
pub(crate) mod rejection;
pub(crate) mod written;

use super::derive::Outcome as Derived;
use super::derive::Shortcuts;
use super::derive::problem::Former;
use super::number::Num;
use super::relation::{
    Arguments, Bound, CompareOp, FormationFailure, Formed, Linear, Operand, PayloadRead,
    RangeClause, Read, Refusal, Relation, Root, Selection, Subscript, Sum, Written,
    WrittenComparison, compare, in_one_order, selections,
};
use super::sources::contracts::{
    Binder, clause_measures, length_text, linear_measures, relation_measures, subscript_bound,
};
use super::sources::derivation::{Derivation as Deriving, Judged, One};
use super::sources::measures;
use super::sources::operations::integer_domain;
use super::sources::{Claim, Goal};
use super::state::facts::{ClauseName, ClauseRoot, ClauseRoots, Fact, Instance};
use super::state::loops::CountedLoop;
use super::state::type_parts::PARTS;
use super::state::values::ValueId;
use super::state::{Point, State, StateFailure};
use crate::NodePath;
use crate::diagnostic_repairs::described;
use crate::ir::{IrBlockId, IrInstruction, IrIntegerOperation, IrOperation};
use crate::semantic::model::CheckedType;
use rejection::{Alternative, Condition, Derivation, Disposition, Lookup, Prf1, Prf2, Rejection};

/// The most steps one certificate holds [PRF-1].
pub(crate) const STEPS: usize = 4096;

/// The target a certificate is written for, at its entering point.
#[derive(Clone, Debug)]
pub(crate) struct Target {
    /// The node that owes the target: a local invariant's statement.
    pub(crate) node: NodePath,
    /// The target as written.
    pub(crate) spelling: String,
    /// Each part of `goal`'s conjunction as written, in order: the one
    /// spelling where the goal is one part. The place that owes the target
    /// spells them, as the rejection names the first part not derived
    /// [REL-6].
    pub(crate) parts: Vec<String>,
    pub(crate) goal: Relation<ValueId>,
}

/// What a certificate is written for, as its judgment asks of it [PRF-1]:
/// a local invariant's relation, or the obligation of a counted loop's
/// separation certificate [PAR-3].
pub(crate) trait Owed {
    /// The node of the place that owes the target.
    fn node(&self) -> NodePath;

    /// The target as written.
    fn spelling(&self) -> String;

    /// Whether the basis decides the target in the entering state with no
    /// step [DER-3].
    fn basis(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Deriving,
        point: Point,
    ) -> Result<bool, StateFailure>;

    /// The target, derived with `added`, each step's relation, holding as
    /// well: holding, or not derived with the steps.
    fn derive(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Deriving,
        point: Point,
        added: Vec<Fact>,
    ) -> Result<Outcome, StateFailure>;
}

/// A relation the target of a local invariant [REL-3].
struct Relational<'t>(&'t Target);

impl Owed for Relational<'_> {
    fn node(&self) -> NodePath {
        self.0.node.clone()
    }

    fn spelling(&self) -> String {
        self.0.spelling.clone()
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Deriving,
        point: Point,
    ) -> Result<bool, StateFailure> {
        derivation.basis(state, point, &self.0.goal)
    }

    fn derive(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Deriving,
        point: Point,
        added: Vec<Fact>,
    ) -> Result<Outcome, StateFailure> {
        let posed = Goal {
            claim: Claim::Relation(self.0.goal.clone()),
            assuming: added,
        };
        let Some(judged) = derivation.judge(state, point, &posed)? else {
            return Ok(Outcome::Unsupported {
                stage: Stage::Target,
                why: "the derivation forms no problem of the target".to_owned(),
            });
        };
        Ok(if judged.outcome == Derived::Proved {
            Outcome::Holds
        } else {
            Outcome::TargetNotDerived(judged)
        })
    }
}

/// One written step [PRF-1].
#[derive(Clone, Debug)]
pub(crate) struct Step {
    pub(crate) node: NodePath,
    /// The step as written.
    pub(crate) spelling: String,
    pub(crate) premise: Premise,
}

/// What a step states.
#[derive(Clone, Debug)]
pub(crate) enum Premise {
    /// A comparison in parentheses, with the multiplicity written before it.
    Comparison {
        relation: Result<Relation<Read>, FormationFailure>,
        /// The operator as written and, for integer sides, the comparison
        /// as DER-1 writes it; none where the sides do not form.
        shape: Option<WrittenComparison<Read>>,
        multiplicity: Option<Multiplicity>,
        /// Each subscript the comparison reads, whose bound the step owes
        /// [REL-4].
        subscripts: Vec<Subscript>,
        /// Each payload selection it writes, whose variant the step owes.
        payloads: Vec<PayloadRead>,
    },
    /// A name applied to values [PRF-2].
    Named(Named),
    /// A step inactive at the function's concrete instance: it states
    /// nothing and is no failure [PRF-1, REL-3].
    Inactive,
    /// A step the recorder could not read, and why: the compiler's gap,
    /// judged as unsupported.
    Unread(String),
}

/// A type lookup retains the comparison before division by a common
/// divisor, just as a written comparison step does [DER-1, PRF-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeInvariant {
    pub(crate) formed: Box<Formed<Read>>,
    pub(crate) bound: Option<Box<Bound<Read>>>,
}

/// A named step and what each lookup found of its name [PRF-2].
#[derive(Clone, Debug)]
pub(crate) struct Named {
    pub(crate) name: String,
    pub(crate) arguments: Result<Arguments, FormationFailure>,
    /// The range fact the lexical lookup found: a range requirement of the
    /// function or a range invariant of an enclosing loop header; `Err`
    /// where the name is found and the formation formed no fact for it.
    pub(crate) lexical: Option<Result<(NodePath, Formed<Read>), String>>,
    /// The invariant the type of the first value declares under that name,
    /// over its binder as the parameter 0, or why it is not formed.
    pub(crate) by_type: Option<Result<TypeInvariant, String>>,
}

/// A step's written multiplicity.
#[derive(Clone, Debug)]
pub(crate) enum Multiplicity {
    Pending(Box<super::relation::PendingRead>),
    /// A binding, read where the step is written.
    Binding {
        spelling: String,
        read: Read,
        ty: CheckedType,
        live: bool,
    },
    /// A named const [CONST-2].
    Const {
        spelling: String,
        value: i128,
        ty: CheckedType,
    },
    /// A named const whose value is no integer.
    NotInteger {
        spelling: String,
    },
}

impl Multiplicity {
    fn spelling(&self) -> &str {
        match self {
            Self::Pending(read) => &read.binding,
            Self::Binding { spelling, .. }
            | Self::Const { spelling, .. }
            | Self::NotInteger { spelling } => spelling,
        }
    }
}

/// What the certificate checker found.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    /// Every step is derived and folded, and the target is derived with
    /// them.
    Holds,
    Rejected(Rejection),
    /// The steps hold and the target is not derived with them: the place
    /// that owes the target rejects [REL-6, PAR-3].
    TargetNotDerived(Judged),
    /// A form the checker cannot judge yet: a compiler capability gap, never a source verdict.
    Unsupported {
        stage: Stage,
        why: String,
    },
}

/// The step of the judgment's order [PRF-1] a capability gap stopped it at.
/// Every condition of the steps before it was judged and holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Stage {
    /// A step's formation or its multiplicity, before the certificate's
    /// redundancy.
    Formation,
    /// The comparison of the steps with one another, over the values of the
    /// entering state.
    Repetition,
    /// A step's derivation, or its product's fold.
    Derivation,
    /// The target's derivation with every step's relation.
    Target,
}

impl Stage {
    /// Whether the certificate's redundancy was judged before the stop.
    pub(crate) const fn follows_redundancy(self) -> bool {
        !matches!(self, Self::Formation)
    }

    /// Where the judgment stopped, in words.
    pub(crate) const fn words(self) -> &'static str {
        match self {
            Self::Formation => "at a step's formation",
            Self::Repetition => "at the comparison of the steps",
            Self::Derivation => "at a step's derivation",
            Self::Target => "at the target's derivation",
        }
    }
}

/// A step as it forms with no state [PRF-1, PRF-2].
enum Shape<'s> {
    Comparison {
        relation: &'s Relation<Read>,
        /// The comparison as DER-1 writes it, where both sides are
        /// integers.
        bound: Option<&'s Bound<Read>>,
        multiplicity: Option<&'s Multiplicity>,
        selections: Vec<Selection<'s>>,
    },
    /// A named step whose name one lookup found, at as many values as its
    /// instance takes: what the lookup found, the site for a lexical
    /// lookup, and the written values.
    Named {
        found: &'s Formed<Read>,
        bound: Option<&'s Bound<Read>>,
        lexical: Option<&'s NodePath>,
        arguments: &'s Arguments,
    },
}

/// A step formed over the values of the entering state.
struct FormedStep {
    /// What the step derives: a comparison, or a named step's instance.
    claim: Claim,
    /// The comparison as DER-1 writes it over the entering values, where
    /// both sides are integers: what a multiplied step scales, and what a
    /// repeated step is compared by [PRF-1].
    bound: Option<Bound<ValueId>>,
    /// The multiplicity's value and spelling, where one is written.
    multiplied: Option<(Factor, String)>,
    /// Whether the claim is the instance of a range fact the entering state
    /// holds under no condition: it holds with the fact, so it is not derived
    /// [PRF-1].
    held: bool,
}

impl FormedStep {
    /// Whether two steps state one comparison or instance once each is
    /// written as DER-1 writes it, whatever their multiplicities [PRF-1]: a
    /// comparison of integers by its bound, an equality's or a
    /// disequality's up to its sign, any other comparison by its formed
    /// relation, `one_order` giving each step's the form it has in either
    /// order of its sides. Range steps are also compared after substitution
    /// by [`Former::repeated_instance`].
    fn repeats(&self, earlier: &Self, one_order: [Option<&Relation<ValueId>>; 2]) -> bool {
        match (&self.bound, &earlier.bound) {
            (Some(bound), Some(other)) => bound.is_one_with(other),
            (None, None) => match one_order {
                [Some(relation), Some(other)] => relation == other,
                _ => self.claim == earlier.claim,
            },
            _ => false,
        }
    }

    /// The relation the step adds to its target's problem once derived,
    /// before any fold.
    fn fact(&self) -> Option<Fact> {
        match &self.claim {
            Claim::Relation(relation) => Some(Fact::Relation(relation.clone())),
            Claim::Instance(instance) => Some(Fact::Instance(instance.clone())),
            Claim::Clause { .. } | Claim::Defined(_) | Claim::Separation(_) => None,
        }
    }
}

/// A multiplicity's value: a binding's value, or a const's integer.
#[derive(Clone, Debug)]
enum Factor {
    Value(ValueId),
    Const(Num),
}

/// Why a step did not form.
enum Fault {
    Rejected(Box<Rejection>),
    Unsupported(String),
}

impl From<StateFailure> for Fault {
    fn from(failure: StateFailure) -> Self {
        Self::Unsupported(failure.0)
    }
}

impl Fault {
    /// The outcome of a certificate whose judgment meets the fault at `stage`.
    fn outcome(self, stage: Stage) -> Outcome {
        match self {
            Self::Rejected(rejection) => Outcome::Rejected(*rejection),
            Self::Unsupported(why) => Outcome::Unsupported { stage, why },
        }
    }
}

/// The first failure of `steps` that needs no state, in source order: each
/// step's formation and its multiplicity, and a named step's lookups and
/// count of values [PRF-1, PRF-2]. `None` where every step forms; the rest
/// of the certificate is judged in a state by [`judge`].
pub(crate) fn form(steps: &[Step]) -> Option<Outcome> {
    shapes(steps)
        .err()
        .map(|fault| fault.outcome(Stage::Formation))
}

/// Each step that states something, with what it forms: an inactive step
/// states nothing [PRF-1].
fn shapes(steps: &[Step]) -> Result<Vec<(&Step, Shape<'_>)>, Fault> {
    steps
        .iter()
        .filter(|step| !matches!(step.premise, Premise::Inactive))
        .map(|step| Ok((step, shape(step)?)))
        .collect()
}

fn shape(step: &Step) -> Result<Shape<'_>, Fault> {
    match &step.premise {
        Premise::Comparison {
            relation,
            shape,
            multiplicity,
            subscripts,
            payloads,
        } => {
            // The multiplicity is written before its comparison, so its
            // failure comes first in source order [PRF-1].
            if let Some(multiplicity) = multiplicity {
                admitted(step, multiplicity)?;
            }
            let relation = formation(step, relation.as_ref())?;
            if multiplicity.is_some() {
                scalable(step, shape.as_ref())?;
            }
            Ok(Shape::Comparison {
                relation,
                bound: shape.as_ref().and_then(|shape| shape.bound.as_ref()),
                multiplicity: multiplicity.as_ref(),
                selections: selections(subscripts, payloads),
            })
        }
        Premise::Named(named) => lookup(step, named),
        Premise::Inactive => Err(Fault::Unsupported(format!(
            "the inactive step {} is formed",
            step.spelling
        ))),
        Premise::Unread(why) => Err(Fault::Unsupported(format!(
            "the step {} is not read: {why}",
            step.spelling
        ))),
    }
}

/// Judges the certificate `steps` written for `target` at `point`, the
/// entering state [PRF-1], by `derivation`, as [`judge_owed`] does.
pub(crate) fn judge(
    state: &mut State<'_>,
    derivation: &mut dyn Deriving,
    point: Point,
    target: &Target,
    steps: &[Step],
    judged_at_template: bool,
) -> Result<Outcome, StateFailure> {
    judge_owed(
        state,
        derivation,
        point,
        &mut Relational(target),
        steps,
        judged_at_template,
    )
}

/// [`judge`] for any target `owed`: the certificate's steps derived in the
/// entering state by `derivation`, the target by `owed`. Whether the steps
/// are redundant and whether one repeats another are judgments of what is
/// written, which a generic body gets at its symbolic instance and at no
/// other, where `judged_at_template` is given [FN-2]: a concrete argument may decide a target
/// or make two steps one, and the repair would delete a step the body needs
/// for other arguments.
pub(crate) fn judge_owed(
    state: &mut State<'_>,
    derivation: &mut dyn Deriving,
    point: Point,
    owed: &mut dyn Owed,
    steps: &[Step],
    judged_at_template: bool,
) -> Result<Outcome, StateFailure> {
    // 1. Each step's formation and its multiplicity, in source order; a
    // named step's lookups and count are judged as it forms [PRF-2].
    let shapes = match shapes(steps) {
        Ok(shapes) => shapes,
        Err(fault) => return Ok(fault.outcome(Stage::Formation)),
    };
    // 2. Redundancy: the basis decides the target with no step [DER-3].
    if !judged_at_template && !steps.is_empty() && owed.basis(state, derivation, point)? {
        return Ok(rejected(Prf1 {
            node: owed.node(),
            step: None,
            condition: Condition::Redundant,
            derivation: Some(Derivation {
                goal: owed.spelling(),
                disposition: Disposition::Redundant,
                residual: Vec::new(),
            }),
            repair: vec![Alternative::DeleteSteps],
        }));
    }
    // 3. The count of steps, then a repeated step, compared as DER-1 writes
    // each, whatever its multiplicity.
    // The count fails at the first step beyond it.
    if let Some(beyond) = steps.get(STEPS) {
        return Ok(rejected(Prf1 {
            node: beyond.node.clone(),
            step: Some(beyond.spelling.clone()),
            condition: Condition::Count { steps: steps.len() },
            derivation: None,
            repair: vec![Alternative::SplitTarget],
        }));
    }
    // Each step over the values of the entering state: a comparison's reads,
    // and a named step's instance at its written values [PRF-2]. A read the
    // state names no value for is the compiler's gap, after every condition
    // that needs no value.
    let mut formed = Vec::with_capacity(steps.len());
    for (_, shape) in &shapes {
        let step = match shape {
            Shape::Comparison {
                relation,
                bound,
                multiplicity,
                ..
            } => on_values(state, point, relation, *bound, *multiplicity),
            Shape::Named {
                found,
                lexical,
                bound,
                arguments,
            } => named(state, point, found, *lexical, *bound, &arguments.values),
        };
        match step {
            Ok(step) => formed.push(step),
            Err(fault) => return Ok(fault.outcome(Stage::Repetition)),
        }
    }
    let compared = if judged_at_template {
        &[][..]
    } else {
        &formed[..]
    };
    let instances = compared
        .iter()
        .enumerate()
        .filter_map(|(index, step)| match &step.claim {
            Claim::Instance(instance) => Some((index, instance)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let repeated = if instances.len() > 1 {
        Former::new(state, point).repeated_instance(&instances)?
    } else {
        None
    };
    let one_order = compared
        .iter()
        .map(|step| match (&step.claim, &step.bound) {
            (Claim::Relation(relation), None) => Some(in_one_order(relation)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let written = |index: usize| shapes[index].0;
    for (later, step) in compared.iter().enumerate() {
        let by_instance = repeated.and_then(|(first, second)| (second == later).then_some(first));
        if let Some(earlier) = by_instance.or_else(|| {
            (0..later).find(|&other| {
                step.repeats(
                    &formed[other],
                    [one_order[later].as_ref(), one_order[other].as_ref()],
                )
            })
        }) {
            return Ok(rejected(Prf1 {
                node: written(later).node.clone(),
                step: Some(written(later).spelling.clone()),
                condition: Condition::Repeated {
                    earlier: written(earlier).spelling.clone(),
                },
                derivation: None,
                repair: vec![Alternative::DeleteStep {
                    step: written(later).spelling.clone(),
                }],
            }));
        }
    }
    // 4. Each step derived in the entering state, but for a held fact's
    // instance, then its products folded, in source order.
    let underived = |why: String| Outcome::Unsupported {
        stage: Stage::Derivation,
        why,
    };
    let mut added = Vec::with_capacity(formed.len());
    for (step, (written, shape)) in formed.iter().zip(shapes) {
        // A named step's arguments and a comparison's reads are read here,
        // outside the clause and before the step's own claim. A clause's
        // ranges and guards cannot discharge their obligations [REL-4,
        // PRF-1, PRF-2].
        let mut checks = Vec::new();
        match shape {
            Shape::Named { arguments, .. } => {
                checks.extend(
                    arguments
                        .checks
                        .iter()
                        .map(|check| (Claim::Defined(check.clone()), check.spelling.clone())),
                );
            }
            Shape::Comparison { selections, .. } => {
                let binder = Binder::Body {
                    at: point,
                    results: None,
                };
                for selection in selections {
                    let owed = match selection {
                        Selection::Subscript(subscript) => {
                            subscript_bound(&binder, state, subscript)?.map(|bound| {
                                bound.map(|bound| {
                                    (
                                        bound,
                                        format!(
                                            "{} < {}",
                                            subscript.offset_text,
                                            length_text(subscript)
                                        ),
                                    )
                                })
                            })
                        }
                        Selection::Payload(payload) => binder
                            .instance(state, &payload.held())?
                            .map(|held| Some((held, payload.text()))),
                    };
                    match owed {
                        Ok(Some((owed, text))) => checks.push((Claim::Relation(owed), text)),
                        Ok(None) => {}
                        Err(why) => {
                            return Ok(underived(format!(
                                "a read of the step {} has no bound: {why:?}",
                                written.spelling
                            )));
                        }
                    }
                }
            }
        }
        if !step.held {
            checks.push((step.claim.clone(), written.spelling.clone()));
        }
        for (claim, goal) in checks {
            let named = claim.named();
            let posed = Goal {
                claim,
                assuming: Vec::new(),
            };
            let Some(judged) = derivation.judge(state, point, &posed)? else {
                return Ok(underived(format!(
                    "the derivation forms no problem of the step {}",
                    written.spelling
                )));
            };
            if judged.outcome != Derived::Proved {
                return Ok(rejected(step_not_derived(
                    state, written, &goal, &named, &judged,
                )?));
            }
        }
        let fact = match &step.multiplied {
            None => match step.fact() {
                Some(fact) => fact,
                None => {
                    return Ok(underived(format!(
                        "the step {} states a range clause",
                        written.spelling
                    )));
                }
            },
            Some((factor, multiplicity)) => {
                let Some(bound) = &step.bound else {
                    return Ok(underived(format!(
                        "the multiplied step {} compares no integers",
                        written.spelling
                    )));
                };
                match fold(state, derivation, point, bound, factor)? {
                    Folded::Relation(relation) => Fact::Relation(relation),
                    Folded::Unfolded { term, iteration } => {
                        let repair = if iteration {
                            Alternative::BindBodyProduct {
                                multiplicity: multiplicity.clone(),
                            }
                        } else {
                            Alternative::BindProduct {
                                multiplicity: multiplicity.clone(),
                                term,
                                step: written.spelling.clone(),
                            }
                        };
                        return Ok(rejected(Prf1 {
                            node: written.node.clone(),
                            step: Some(written.spelling.clone()),
                            condition: Condition::Fold { term, iteration },
                            derivation: None,
                            repair: vec![repair],
                        }));
                    }
                    Folded::Unsupported(why) => return Ok(underived(why)),
                }
            }
        };
        added.push(fact);
    }
    // 5. The target, with every step's relation added to its problem.
    owed.derive(state, derivation, point, added)
}

fn rejected(payload: Prf1) -> Outcome {
    Outcome::Rejected(Rejection::Prf1(payload))
}

/// The rejection of a step the derivation does not derive in the entering
/// state: a refuted step is replaced or deleted, never proved; an unproved
/// one is established first; one over a ceiling is made smaller [DIAG-1].
/// An open step's residual names, after the step, each join whose choice
/// the derivation left undecided, described in words: a join has no source
/// spelling; and each integer or measure among `named`, the values the goal
/// names, that a join left with no bound because it comes after those it
/// bounds [STATE-4].
fn step_not_derived(
    state: &mut State<'_>,
    step: &Step,
    goal: &str,
    named: &[ValueId],
    judgment: &Judged,
) -> Result<Prf1, StateFailure> {
    let (disposition, repair) = match &judgment.outcome {
        Derived::Refuted => (
            Disposition::Refuted,
            Alternative::ReplaceOrDeleteStep {
                step: step.spelling.clone(),
            },
        ),
        Derived::OverCeiling(ceiling) => (
            Disposition::OverCeiling(*ceiling),
            Alternative::SplitStepProblem {
                step: step.spelling.clone(),
            },
        ),
        Derived::Open { .. } | Derived::Proved => (
            Disposition::Unproved,
            Alternative::ProveStepFirst {
                step: step.spelling.clone(),
            },
        ),
    };
    // A named step's read condition or instance has no relation over
    // ValueIds to carry as a residual. Retain the failed goal [DIAG-1].
    let mut residual = if judgment.residual.is_empty() && !matches!(step.premise, Premise::Named(_))
    {
        Vec::new()
    } else {
        vec![goal.to_owned()]
    };
    if let Derived::Open { undecided } = &judgment.outcome {
        residual.extend(undecided.iter().map(|join| undecided_join(state, *join)));
        for value in named {
            if let Some(path) = state.past_bounded_parts(*value)? {
                residual.push(described(&format!(
                    "{path} of the value the branches join comes after the first {PARTS} integers and lengths of its type, so the join gives it no bound"
                )));
            }
        }
    }
    Ok(Prf1 {
        node: step.node.clone(),
        step: Some(step.spelling.clone()),
        condition: Condition::Derivation,
        derivation: Some(Derivation {
            goal: goal.to_owned(),
            disposition,
            residual,
        }),
        repair: vec![repair],
    })
}

/// A join the derivation left undecided, in words between marks [DIAG-1]:
/// a loop's header, or where the paths of a branch meet.
fn undecided_join(state: &State<'_>, join: IrBlockId) -> String {
    let paths = state.arm_sources(join).len();
    if state.is_header(join) {
        format!(
            "\u{ab}the join at a loop's header of its {paths} entering paths, its choice undecided\u{bb}"
        )
    } else {
        format!("\u{ab}the join where {paths} paths of a branch meet, its choice undecided\u{bb}")
    }
}

/// Forms one comparison step over the values of the entering state.
fn on_values(
    state: &mut State<'_>,
    point: Point,
    relation: &Relation<Read>,
    bound: Option<&Bound<Read>>,
    multiplicity: Option<&Multiplicity>,
) -> Result<FormedStep, Fault> {
    Binder::Body {
        at: point,
        results: None,
    }
    .state_measures(state, relation_measures(relation))?;
    let derived = named_values(state, point, relation)?;
    let bound = match bound {
        None => None,
        Some(bound) => Some(bound_values(bound, |read| state.value_of(point, read))?),
    };
    let multiplied = match multiplicity {
        None => None,
        Some(multiplicity) => Some((
            factor(state, point, multiplicity)?,
            multiplicity.spelling().to_owned(),
        )),
    };
    Ok(FormedStep {
        claim: Claim::Relation(derived),
        bound,
        multiplied,
        held: false,
    })
}

/// Forms a named step's instance at its written values in the entering
/// state [PRF-2]: of the range fact of the state its lexical lookup finds,
/// read where the state holds it, or of the invariant the first value's
/// type declares, over that value.
fn named(
    state: &mut State<'_>,
    point: Point,
    found: &Formed<Read>,
    lexical: Option<&NodePath>,
    type_bound: Option<&Bound<Read>>,
    values: &[Operand],
) -> Result<FormedStep, Fault> {
    let entering = Binder::Body {
        at: point,
        results: None,
    };
    let mut written = Vec::with_capacity(values.len());
    for operand in values {
        if let Operand::Integer(linear, _) = operand {
            entering.state_measures(state, linear_measures(linear))?;
        }
        let value = match operand {
            Operand::Place(read, _, _) => state.value_of(point, read)?,
            Operand::Integer(linear, CheckedType::Integer(ty)) => {
                state.linear_value(point, linear, Some(*ty))?
            }
            Operand::Integer(linear, _) => state.linear_value(point, linear, None)?,
        };
        written.push(value.ok_or_else(|| {
            Fault::Unsupported("the state names no value for a named step's value".to_owned())
        })?);
    }
    let mut bound = None;
    let mut held = false;
    let claim = if let Some(site) = lexical {
        let Formed::Forall(clause) = found else {
            return Err(Fault::Unsupported(
                "the lexical lookup found no range fact".to_owned(),
            ));
        };
        let Some((at, roots, guarded)) = held_clause(state, point, site)? else {
            return Err(Fault::Unsupported(
                "the range fact a named step names is no fact of the state at the step".to_owned(),
            ));
        };
        held = !guarded;
        Claim::Instance(Instance {
            clause: clause.clone(),
            at,
            roots,
            values: written,
        })
    } else {
        let Some((first, rest)) = written.split_first() else {
            return Err(Fault::Unsupported(
                "a named step found by its first value's type has no value".to_owned(),
            ));
        };
        // Type invariants have one binder, read only at the point of
        // substitution, including reads that cancel from the comparison.
        let roots = vec![(
            Root::Parameter(0),
            super::relation::Version::AtPoint,
            ClauseRoot::Value(*first),
        )];
        let reads = match found {
            Formed::Plain(relation) => relation_measures(relation),
            Formed::Forall(clause) => clause_measures(clause),
        };
        measures::relation_reads(
            state,
            &reads,
            |_| point,
            |state, read| state.clause_value(point, &roots, &[], read),
        )?;
        if let Some(written) = type_bound {
            bound = Some(bound_values(written, |read| {
                state.clause_value(point, &roots, &[], read)
            })?);
        }
        match found {
            Formed::Plain(relation) => Claim::Relation(
                over_values(relation, &mut |read| {
                    state.clause_value(point, &roots, &[], read)
                })?
                .ok_or_else(|| {
                    Fault::Unsupported(
                        "the state names no value for a read of a type invariant".to_owned(),
                    )
                })?,
            ),
            Formed::Forall(clause) => {
                held = carried_of(state, point, clause, *first)?;
                Claim::Instance(Instance {
                    clause: clause.clone(),
                    at: point,
                    roots,
                    values: rest.to_vec(),
                })
            }
        }
    };
    Ok(FormedStep {
        claim,
        bound,
        multiplied: None,
        held,
    })
}

/// Whether one of `steps` names a range fact that is no fact of the state
/// at `point`: in an iteration judged alone, one that rests on the
/// iterations before it or on an obligation the iteration does not derive
/// [PAR-1], whose instance is not derived either.
pub(crate) fn names_absent_fact(
    state: &mut State<'_>,
    point: Point,
    steps: &[Step],
) -> Result<bool, StateFailure> {
    for step in steps {
        if let Premise::Named(Named {
            lexical: Some(Ok((site, _))),
            ..
        }) = &step.premise
            && held_clause(state, point, site)?.is_none()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Where the state holds the range fact declared at `site`: the point its
/// reads are read at, its roots, and whether it holds only under a join's
/// condition. A fact under no condition is taken before one under any.
fn held_clause(
    state: &mut State<'_>,
    point: Point,
    site: &NodePath,
) -> Result<Option<(Point, ClauseRoots, bool)>, StateFailure> {
    let mut found = None;
    for fact in &state.facts_at(point)? {
        let mut inner = fact;
        while let Fact::Guarded { fact, .. } = inner {
            inner = fact.as_ref();
        }
        if let Fact::Clause {
            name: ClauseName::Lexical(held),
            at,
            roots,
            ..
        } = inner
            && held == site
        {
            let guarded = matches!(fact, Fact::Guarded { .. });
            if !guarded {
                return Ok(Some((*at, roots.clone(), false)));
            }
            found.get_or_insert((*at, roots.clone(), true));
        }
    }
    Ok(found)
}

/// Whether the state holds, under no condition, the range invariant
/// `invariant` of the value `first`: as an invariant carried to a part that
/// is one with it without a proof [PRF-2, INV-2, STATE-3]. The invariant
/// reads its value alone, so its instance at `first` is then the held fact's
/// at the part's subscripts, in whatever version the state holds the fact.
fn carried_of(
    state: &mut State<'_>,
    point: Point,
    invariant: &RangeClause<Read>,
    first: ValueId,
) -> Result<bool, StateFailure> {
    for fact in &state.facts_at(point)? {
        if let Fact::Clause {
            name: ClauseName::Carried { declared, part },
            at,
            roots,
            ..
        } = fact
            && **declared == *invariant
            && let Some(subscripts) = state.subscripts_to(first, part)
            && state.clause_read(*at, roots, part, &subscripts)? == Some(first)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `bound` over the values its reads name at `point`, terms that name one
/// value merged.
fn bound_values(
    bound: &Bound<Read>,
    mut resolve: impl FnMut(&Read) -> Result<Option<ValueId>, StateFailure>,
) -> Result<Bound<ValueId>, Fault> {
    let (terms, constant) = bound.sum.parts();
    let mut sum = Sum::constant(constant.clone());
    for (read, coefficient) in terms {
        let value = resolve(read)?.ok_or_else(|| {
            Fault::Unsupported("the state names no value for a read of a step".to_owned())
        })?;
        sum.add_term(value, coefficient);
    }
    Ok(Bound { sum, op: bound.op })
}

/// A pending operand and a pending multiplicity share the same failure
/// at the read, even when the target would make the certificate redundant.
fn pending(step: &Step, read: &super::relation::PendingRead) -> Fault {
    let crate::SemanticLocation::SourceNode(node, _) = &read.read;
    Fault::Rejected(Box::new(Rejection::Prf1(Prf1 {
        node: node.clone(),
        step: Some(step.spelling.clone()),
        condition: Condition::Pending(Box::new(read.clone())),
        derivation: None,
        repair: vec![Alternative::MoveToJoin],
    })))
}

/// A formation's outcome as a step's: a refused form rejects at its node,
/// and any other failure is the compiler's.
fn formation<'r, T>(step: &Step, formed: Result<&'r T, &FormationFailure>) -> Result<&'r T, Fault> {
    match formed {
        Ok(formed) => Ok(formed),
        Err(FormationFailure::Pending(read)) => Err(pending(step, read)),
        Err(FormationFailure::Refused { node, reason }) => {
            let form = Alternative::FormStep {
                step: step.spelling.clone(),
                reason: *reason,
            };
            let delete = Alternative::DeleteStep {
                step: step.spelling.clone(),
            };
            Err(Fault::Rejected(Box::new(Rejection::Prf1(Prf1 {
                node: node.clone(),
                step: Some(step.spelling.clone()),
                condition: Condition::Formation,
                derivation: None,
                repair: vec![form, delete],
            }))))
        }
        Err(other) => Err(Fault::Unsupported(format!(
            "the step {} does not form: {other:?}",
            step.spelling
        ))),
    }
}

/// `relation` over the values its reads name at `point`; a read the state
/// names no value for is the compiler's gap.
fn named_values(
    state: &mut State<'_>,
    point: Point,
    relation: &Relation<Read>,
) -> Result<Relation<ValueId>, Fault> {
    over_values(relation, &mut |read| state.value_of(point, read))?.ok_or_else(|| {
        Fault::Unsupported("the state names no value for a read of a step".to_owned())
    })
}

/// Whether a multiplied step's multiplicity is admitted: a live binding or
/// a named const of an unsigned integer type [PRF-1].
fn admitted(step: &Step, multiplicity: &Multiplicity) -> Result<(), Fault> {
    let refuse = |reason: &'static str| {
        Fault::Rejected(Box::new(Rejection::Prf1(Prf1 {
            node: step.node.clone(),
            step: Some(step.spelling.clone()),
            condition: Condition::Multiplicity { reason },
            derivation: None,
            repair: vec![Alternative::BindUnsigned {
                multiplicity: multiplicity.spelling().to_owned(),
            }],
        })))
    };
    match multiplicity {
        Multiplicity::Pending(read) => Err(pending(step, read)),
        Multiplicity::Binding { live: false, .. } => {
            Err(refuse("the multiplicity names no live binding"))
        }
        Multiplicity::Binding { ty, .. } | Multiplicity::Const { ty, .. } if !unsigned(*ty) => Err(
            refuse("the multiplicity's type is not an unsigned integer type"),
        ),
        Multiplicity::Binding { .. } | Multiplicity::Const { .. } => Ok(()),
        Multiplicity::NotInteger { .. } => {
            Err(refuse("the multiplicity names a const of no integer type"))
        }
    }
}

/// Whether a multiplied step's comparison, as written, is one of `<`,
/// `<=`, `==`, `>=` and `>` between two integers [PRF-1], the
/// multiplicity's group of conditions, judged once the comparison forms.
fn scalable(step: &Step, shape: Option<&WrittenComparison<Read>>) -> Result<(), Fault> {
    let reason = match shape {
        Some(shape) if shape.written == Written::NotEqual => {
            "a multiplied step's comparison is not one of `<`, `<=`, `==`, `>=` and `>`"
        }
        Some(shape) if shape.bound.is_none() => {
            "a multiplied step's comparison is not between two integers"
        }
        Some(_) => return Ok(()),
        None => {
            return Err(Fault::Unsupported(format!(
                "the sides of the step {} do not form",
                step.spelling
            )));
        }
    };
    Err(Fault::Rejected(Box::new(Rejection::Prf1(Prf1 {
        node: step.node.clone(),
        step: Some(step.spelling.clone()),
        condition: Condition::Multiplicity { reason },
        derivation: None,
        repair: vec![Alternative::DeleteStep {
            step: step.spelling.clone(),
        }],
    }))))
}

/// The value an admitted multiplicity names in the entering state.
fn factor(
    state: &mut State<'_>,
    point: Point,
    multiplicity: &Multiplicity,
) -> Result<Factor, Fault> {
    match multiplicity {
        Multiplicity::Binding { read, .. } => match state.value_of(point, read)? {
            Some(value) => Ok(Factor::Value(value)),
            None => Err(Fault::Unsupported(
                "the state names no value for a multiplicity".to_owned(),
            )),
        },
        Multiplicity::Const { value, .. } => Ok(Factor::Const(Num::from(*value))),
        Multiplicity::Pending(_) | Multiplicity::NotInteger { .. } => Err(Fault::Unsupported(
            "an unavailable multiplicity was admitted".to_owned(),
        )),
    }
}

const fn unsigned(ty: CheckedType) -> bool {
    matches!(ty, CheckedType::Integer(ty) if !ty.signed())
}

/// What a multiplied step's fold gives.
enum Folded {
    /// n * e <= 0, or n * e == 0, each product the result of an
    /// application of the exact multiplication.
    Relation(Relation<ValueId>),
    /// The product with the term numbered `term` (from 1) of e folds to no
    /// application. With `iteration` the term is the binder of one of the two
    /// iterations a separation certificate is judged over.
    Unfolded {
        term: usize,
        iteration: bool,
    },
    Unsupported(String),
}

/// Folds n * e for a step whose comparison, as DER-1 writes it over values,
/// is `bound`, `e <= 0` or `e == 0` [PRF-1]: e is scaled as written, before
/// any division by a common divisor, and each product of n with a value w
/// of e is the result of an exact multiplication of n and w, in either
/// order, applied on every path to the step [STATE-3] where its domain is
/// derived [OP-17]; for w one of a separation certificate's two names, it is
/// the result, at that name's iteration, of one of n and the binder in the
/// loop's body, whose domain is derived where the body begins.
fn fold(
    state: &mut State<'_>,
    derivation: &mut dyn Deriving,
    point: Point,
    bound: &Bound<ValueId>,
    factor: &Factor,
) -> Result<Folded, StateFailure> {
    let written = match bound.op {
        CompareOp::Eq => Written::Equal,
        CompareOp::Le => Written::LessEqual,
        CompareOp::Ne => {
            return Ok(Folded::Unsupported(
                "a multiplied step's comparison is `!=`".to_owned(),
            ));
        }
    };
    let (terms, constant) = bound.sum.parts();
    let mut sum = Sum::<ValueId>::constant(Num::ZERO);
    match factor {
        Factor::Value(value) => sum.add_term(*value, constant),
        Factor::Const(value) => sum.add_scaled(&Sum::constant(constant.clone()), value),
    }
    for (term, (value, coefficient)) in terms.iter().enumerate() {
        let counted = derivation.iterations().cloned();
        let copy = counted.as_ref().and_then(|counted| {
            Some((
                counted,
                counted.names.iter().position(|name| name == value)?,
            ))
        });
        let found = match copy {
            // An iteration's own binder: the application its body made.
            Some((counted, position)) => {
                let mut alone = One::new(Shortcuts::On);
                match product(
                    state,
                    &mut alone,
                    point,
                    factor,
                    counted.counter,
                    Some(counted),
                )? {
                    Some(result) => {
                        let copy = u8::try_from(position + 1)
                            .map_err(|_| StateFailure("too many iterations".to_owned()))?;
                        Some(state.in_iteration(copy, result)?)
                    }
                    None => None,
                }
            }
            None => product(state, derivation, point, factor, *value, None)?,
        };
        match found {
            Some(result) => sum.add_term(result, coefficient),
            None => {
                return Ok(Folded::Unfolded {
                    term: term + 1,
                    iteration: copy.is_some(),
                });
            }
        }
    }
    Ok(Folded::Relation(compare(
        &sum,
        written,
        &Sum::constant(Num::ZERO),
    )))
}

/// The result of an exact multiplication of the multiplicity and `value`
/// applied on every path to `point` with its domain derived, where there is
/// one. The applications, in either order, have one result [STATE-3], and
/// cover the paths together; an application that lies on no path to the point
/// covers nothing.
/// With `within`, `value` is that loop's binder: the applications are those
/// of its body, on whatever path, each with its domain derived where the body
/// begins, so that the product is a value of its type in every iteration.
fn product(
    state: &mut State<'_>,
    derivation: &mut dyn Deriving,
    point: Point,
    factor: &Factor,
    value: ValueId,
    within: Option<&CountedLoop>,
) -> Result<Option<ValueId>, StateFailure> {
    let form = state.form();
    let mut applied: Option<(ValueId, Vec<Point>)> = None;
    for (block, body) in form.blocks.iter().enumerate() {
        let block = IrBlockId(
            u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
        );
        if !state.reachable(block) {
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Define {
                result,
                operation:
                    IrOperation::Integer {
                        operation: IrIntegerOperation::MultiplyExact,
                        arguments,
                        ..
                    },
                ..
            } = instruction
            else {
                continue;
            };
            let [left, right] = arguments.as_slice() else {
                continue;
            };
            #[cfg(test)]
            super::tallies::add(super::tallies::Tally::Product);
            let operands = [state.class(*left)?, state.class(*right)?];
            let matches = |state: &State<'_>, operand: ValueId| match factor {
                Factor::Value(factor) => operand == *factor,
                Factor::Const(factor) => state.integer(operand).as_ref() == Some(factor),
            };
            let one_with = (operands[1] == value && matches(&*state, operands[0]))
                || (operands[0] == value && matches(&*state, operands[1]));
            if !one_with {
                continue;
            }
            let mut at = Point { block, index };
            if let Some(counted) = within {
                let Some(body) = state.successors(counted.header).into_iter().find(|body| {
                    *body != counted.header
                        && state.in_counted(counted, block)
                        && state.dominates(*body, block)
                }) else {
                    continue;
                };
                at = Point {
                    block: body,
                    index: 0,
                };
            }
            // [OP-17] the row's domain, derived at the application, or where
            // the body begins [PRF-1].
            let domain = match state.type_of(operands[0]) {
                Some(ty @ CheckedType::Integer(_)) => {
                    integer_domain(IrIntegerOperation::MultiplyExact, ty, &operands)
                }
                _ => None,
            };
            let Some(domain) = domain else {
                continue;
            };
            let derived = derivation
                .judge(state, at, &Goal::relation(domain))?
                .is_some_and(|judged| judged.outcome == Derived::Proved);
            if derived {
                let result = state.class(*result)?;
                let (one, points) = applied.get_or_insert_with(|| (result, Vec::new()));
                if *one != result {
                    return Err(StateFailure("one product has two results".to_owned()));
                }
                points.push(at);
            }
        }
    }
    Ok(applied
        .filter(|(_, points)| within.is_some() || covers(state, points, point))
        .map(|(result, _)| result))
}

/// Whether every path from the function's entry to `point` passes one of
/// `applications` before it.
fn covers(state: &State<'_>, applications: &[Point], point: Point) -> bool {
    let first = |block: IrBlockId| {
        applications
            .iter()
            .filter(|at| at.block == block)
            .map(|at| at.index)
            .min()
    };
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![IrBlockId(0)];
    while let Some(block) = pending.pop() {
        if !seen.insert(block) {
            continue;
        }
        let applied = first(block);
        if block == point.block && applied.is_none_or(|index| index >= point.index) {
            return false;
        }
        if applied.is_some() {
            continue;
        }
        pending.extend(state.successors(block));
    }
    true
}

/// A named step's lookups [PRF-2]: its name found by exactly one lookup, at
/// as many values as the instance takes; what the lookup found, whether it
/// is the type lookup, and the values.
fn lookup<'s>(step: &Step, named: &'s Named) -> Result<Shape<'s>, Fault> {
    let mut found_by = Vec::new();
    if named.lexical.is_some() {
        found_by.push(Lookup::Lexical);
    }
    if named.by_type.is_some() {
        found_by.push(Lookup::Type);
    }
    let rejected = |takes: Option<usize>, found_by: Vec<Lookup>, repair: Alternative| {
        Fault::Rejected(Box::new(Rejection::Prf2(Prf2 {
            node: step.node.clone(),
            name: named.name.clone(),
            found_by,
            takes,
            repair: vec![repair],
        })))
    };
    // A lookup that found a declaration the compiler could not form
    // reports the compiler's gap, never a missing name.
    let unsupported = |why: &String| Fault::Unsupported(format!("{}: {why}", named.name));
    let (found, lexical, written) = match (&named.lexical, &named.by_type) {
        (Some(found), None) => {
            let (site, clause) = found.as_ref().map_err(unsupported)?;
            (clause, Some(site), None)
        }
        (None, Some(found)) => {
            let invariant = found.as_ref().map_err(unsupported)?;
            (invariant.formed.as_ref(), None, invariant.bound.as_deref())
        }
        (None, None) => {
            return Err(rejected(
                None,
                found_by,
                Alternative::NameFound {
                    name: named.name.clone(),
                },
            ));
        }
        (Some(_), Some(_)) => {
            return Err(rejected(
                None,
                found_by,
                Alternative::NameOneFact {
                    name: named.name.clone(),
                },
            ));
        }
    };
    let bound = match found {
        Formed::Plain(_) => 0,
        Formed::Forall(clause) => clause.binders.len(),
    };
    let takes = bound + usize::from(lexical.is_none());
    let arguments = formation(step, named.arguments.as_ref())?;
    if arguments.values.len() != takes {
        return Err(rejected(
            Some(takes),
            found_by,
            Alternative::WriteValues {
                name: named.name.clone(),
                takes,
            },
        ));
    }
    // The values after a type invariant's first stand for bound variables,
    // which are integers [REL-3, REL-5].
    if let Some(node) = arguments.non_integer(takes - bound) {
        let refused = FormationFailure::Refused {
            node: node.clone(),
            reason: Refusal::NotAnInteger,
        };
        formation::<Arguments>(step, Err(&refused))?;
    }
    Ok(Shape::Named {
        found,
        lexical,
        bound: written,
        arguments,
    })
}

/// A relation over the values `value` names for its reads; `None` where a
/// read names none.
pub(crate) fn over_values(
    relation: &Relation<Read>,
    value: &mut dyn FnMut(&Read) -> Result<Option<ValueId>, StateFailure>,
) -> Result<Option<Relation<ValueId>>, StateFailure> {
    let mut missing = None;
    let mapped = relation.map_keys(&mut |read| match value(read) {
        Ok(Some(value)) => Linear::term(value),
        Ok(None) => {
            missing.get_or_insert(Ok(()));
            Linear::<ValueId>::constant(0)
        }
        Err(failure) => {
            missing = Some(Err(failure));
            Linear::<ValueId>::constant(0)
        }
    });
    match missing {
        Some(Err(failure)) => Err(failure),
        Some(Ok(())) => Ok(None),
        None => Ok(Some(mapped)),
    }
}
