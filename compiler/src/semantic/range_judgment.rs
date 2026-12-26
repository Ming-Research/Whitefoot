//! [RANGE-2, RANGE-3, RANGE-5] the range judgment.
//!
//! Range facts are judged over the completed checked program, after every
//! function's ordinary entailment. Every deferrable record left open is judged
//! at its source site; unrelated ordinary debt never disables the walk. The walk proves each deferred record at
//! its own program point before assuming a local invariant's target. One forward walk per function carries the facts
//! a function's requirements, its loops' invariants and its callees'
//! postconditions establish, discharges every range fact owed at a call, a
//! loop's entry, a back edge or an exit, and checks each counted loop's
//! cross-iteration certificate. A
//! certificate that holds is retained for the counted permission judgment
//! [PAR-2]; it grants nothing by itself. That judgment asks a retained
//! certificate again with the facts of layers inside withheld [PAR-1]; the
//! answer takes permissions only and reports no issue.

mod constants;
mod facts;
pub(crate) use constants::judge as judge_constant_invariant;
mod selection;
pub(super) mod solver;
mod walk;
mod world;

pub(crate) use walk::{Answer, Question, WithheldLoop};

use std::collections::{BTreeMap, BTreeSet};

use crate::NodePath;

use super::model::{CheckedFunction, CheckedLoopId, CheckedNominal};

/// One range judgment failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RangeIssue {
    /// A range fact owed at `node` is not established [RANGE-3].
    Undischarged {
        node: NodePath,
        fact: String,
        site: &'static str,
        /// The conclusion the derivation left open, when the fact was written.
        relation: Option<NodePath>,
        /// The structural ceiling the derivation reached, if it reached one.
        capacity: Option<&'static str>,
    },
    /// No exit of an inhabited instance selects the range postcondition
    /// written at `node` [RANGE-3].
    NoSelectedExit { node: NodePath },
    /// A counted loop's certificate does not separate two iterations
    /// [RANGE-5].
    Apart {
        node: NodePath,
        failure: ApartFailure,
    },
    /// The judgment at `node` needs what this checker does not implement,
    /// so the function's verdict is an unsupported capability, never a
    /// rejection: the derivation left the checker's `i128` arithmetic,
    /// where the specified arithmetic is exact [RANGE-3], or a loop nest was
    /// deeper, or a header's written set took more walks to settle, than the
    /// checker follows, where RANGE-2 forgets only what the body can write.
    Unsupported {
        node: NodePath,
        feature: super::UnsupportedSemanticFeature,
    },
}

/// Why a certificate does not hold.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ApartFailure {
    /// A write of one iteration and an access of another are not separated.
    Overlap {
        write: NodePath,
        other: NodePath,
        other_write: bool,
        /// The body invariants one execution of the body does not prove by
        /// itself, which the derivation therefore did without.
        unproved: Vec<NodePath>,
        /// The operations and calls whose requirements one execution does
        /// not prove by itself, so that it did without what they yield.
        steps: Vec<NodePath>,
    },
    /// An access reaches storage another iteration writes at no one element.
    Unplaced { access: NodePath },
    /// A `use` step does not form an instance.
    Use {
        step: NodePath,
        reason: &'static str,
    },
    /// One pair's derivation reached a structural ceiling.
    Capacity {
        write: NodePath,
        other: NodePath,
        ceiling: &'static str,
    },
    /// The proof of one of the body's facts in one execution of the body
    /// reached a structural ceiling.
    BodyCapacity {
        fact: NodePath,
        ceiling: &'static str,
    },
}

pub(crate) use super::range_facts::CheckedCertifiedLoop as CertifiedLoop;

/// The judgment of one function.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct RangeJudgment {
    pub(crate) issues: Vec<RangeIssue>,
    pub(crate) certified: Vec<CertifiedLoop>,
    pub(crate) discharged: Vec<usize>,
    /// Records whose unrepresentable site or structural ceiling is reported by
    /// `issues`; they cannot supply an ordinary unproved-source diagnostic.
    pub(crate) inconclusive: Vec<usize>,
}

/// Range clauses are formed in both scopes [RANGE-1]. Deferred ordinary
/// obligations are judged in both; range-clause obligations wait for the
/// concrete instance, where a noninteger substitution can omit the clause.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum JudgmentScope {
    Symbolic,
    Concrete,
}

/// Whether a function takes part: it states a range clause, or it calls a
/// function with range requirements or postconditions.
pub(crate) fn takes_part(
    function: &CheckedFunction,
    boundary: impl Fn(super::model::FunctionId) -> bool,
) -> bool {
    if !function.range_facts.is_empty() {
        return true;
    }
    let mut calls = false;
    for_each_call(
        function.body.as_deref().unwrap_or_default(),
        &mut |callee, _, _| {
            calls |= boundary(callee);
        },
    );
    calls
}

/// What [`for_each_call`] visits a call with: its callee, its call node and,
/// at a call through a function parameter, the formal's contract [FN-5].
pub(crate) type CallVisitor<'v> =
    dyn FnMut(super::model::FunctionId, &crate::NodePath, Option<&super::model::CheckedCallContract>) + 'v;

/// Visits every ordinary call in `statements`.
pub(crate) fn for_each_call(statements: &[super::model::CheckedStatement], visit: &mut CallVisitor<'_>) {
    use super::model::{CheckedStatement, expression_children};
    fn expression(value: &super::model::CheckedExpression, visit: &mut CallVisitor<'_>) {
        if let super::model::CheckedExpression::UserCall { function, call, formal_contract, .. } = value {
            visit(*function, call, formal_contract.as_deref());
        }
        for child in expression_children(value) {
            expression(child, visit);
        }
    }
    for statement in statements {
        match statement {
            CheckedStatement::Let { value, .. }
            | CheckedStatement::DestructuringLet { value, .. }
            | CheckedStatement::Set { value, .. }
            | CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. }
            | CheckedStatement::Return { value, .. }
            | CheckedStatement::Give { value, .. } => expression(value, visit),
            CheckedStatement::PropagateLet { scrutinee, .. } => expression(scrutinee, visit),
            CheckedStatement::Match {
                scrutinee, arms, ..
            }
            | CheckedStatement::ValueMatchLet {
                scrutinee, arms, ..
            } => {
                expression(scrutinee, visit);
                for arm in arms {
                    for_each_call(&arm.body, visit);
                }
            }
            CheckedStatement::Loop { body, .. } => for_each_call(body, visit),
            CheckedStatement::CountedRange {
                lower, upper, body, ..
            } => {
                expression(lower, visit);
                expression(upper, visit);
                for_each_call(body, visit);
            }
            CheckedStatement::Atomic {
                targets,
                guard,
                body,
                ..
            } => {
                for target in targets
                    .iter()
                    .flat_map(crate::semantic::CheckedTarget::expressions)
                {
                    expression(target, visit);
                }
                if let Some(guard) = guard {
                    expression(guard, visit);
                }
                for_each_call(body, visit);
            }
            CheckedStatement::Proof(_)
            | CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. } => {}
        }
    }
}

/// Judges every selected function of a checked program, dense by function.
pub(crate) fn judge_program(
    functions: &[&CheckedFunction],
    nominals: &[CheckedNominal],
    elements: &[super::model::CheckedType],
    selected: &[bool],
    constants: &[super::model::CheckedConstant],
    scope: JudgmentScope,
    resolved: &crate::ResolvedSyntaxUnit,
) -> Vec<RangeJudgment> {
    let prelude = prelude_declarations(functions, resolved);
    functions
        .iter()
        .enumerate()
        .map(|(index, function)| {
            if !selected.get(index).copied().unwrap_or(false)
                || function.body.is_none()
                || !takes_part(function, |callee| {
                    functions
                        .get(callee.0 as usize)
                        .is_some_and(|callee| callee.range_facts.has_boundary())
                })
            {
                return RangeJudgment::default();
            }
            let mut walker = walk::Walker::new(
                functions,
                nominals,
                elements,
                function,
                deferred_records(function, functions, nominals, elements),
                constants,
                scope,
                &prelude,
            );
            walker.run();
            // A walk that forgot more than RANGE-2 does cannot reject: what
            // it left unproved may hold.
            let unproved = walker
                .deferred
                .iter()
                .any(|(_, answer)| *answer != walk::DeferredAnswer::Proved);
            let imprecise = walker
                .imprecise
                .take()
                .map(|node| (node, super::UnsupportedSemanticFeature::RangeLoopNesting));
            let issues = match imprecise {
                Some((node, feature)) if !walker.issues.is_empty() || unproved => {
                    vec![RangeIssue::Unsupported { node, feature }]
                }
                _ => walker.issues,
            };
            RangeJudgment {
                issues,
                certified: walker.certified,
                discharged: walker
                    .deferred
                    .iter()
                    .filter_map(|(index, answer)| {
                        (*answer == walk::DeferredAnswer::Proved).then_some(*index)
                    })
                    .collect(),
                inconclusive: walker
                    .deferred
                    .iter()
                    .filter_map(|(index, answer)| {
                        (*answer == walk::DeferredAnswer::Inconclusive).then_some(*index)
                    })
                    .collect(),
            }
        })
        .collect()
}

fn prelude_declarations(
    functions: &[&CheckedFunction],
    resolved: &crate::ResolvedSyntaxUnit,
) -> BTreeSet<crate::DeclarationId> {
    functions
        .iter()
        .filter_map(|function| {
            let declaration = resolved.declaration(function.declaration)?;
            let file = resolved
                .syntax()
                .classified_bundle()
                .source_bundle()
                .file(declaration.origin().coordinate().source())?;
            file.prelude().map(|_| function.declaration)
        })
        .collect()
}

/// An accepted program whose certificates the permission judgment asks which
/// layers inside their loops may overlap with the iterations [PAR-1].
pub(crate) struct Certificates<'program> {
    functions: Vec<&'program CheckedFunction>,
    nominals: &'program [CheckedNominal],
    elements: &'program [super::model::CheckedType],
    constants: &'program [super::model::CheckedConstant],
    prelude: BTreeSet<crate::DeclarationId>,
}

impl<'program> Certificates<'program> {
    pub(crate) fn new(
        functions: &'program [CheckedFunction],
        nominals: &'program [CheckedNominal],
        elements: &'program [super::model::CheckedType],
        constants: &'program [super::model::CheckedConstant],
        resolved: &crate::ResolvedSyntaxUnit,
    ) -> Self {
        let functions = functions.iter().collect::<Vec<_>>();
        let prelude = prelude_declarations(&functions, resolved);
        Self {
            functions,
            nominals,
            elements,
            constants,
            prelude,
        }
    }

    /// Answers `questions` about certified loops of `function`.
    pub(crate) fn ask(
        &self,
        function: &CheckedFunction,
        questions: Vec<Question>,
    ) -> BTreeMap<CheckedLoopId, Answer> {
        walk::Walker::new(
            &self.functions,
            self.nominals,
            self.elements,
            function,
            Vec::new(),
            self.constants,
            JudgmentScope::Concrete,
            &self.prelude,
        )
        .ask(questions)
    }
}

/// Whether a call in `statement` tells its caller what it ensures: a fact
/// that holds once the statement has completed [FN-9].
pub(crate) fn ensures_something<'program>(
    statement: &super::model::CheckedStatement,
    callee: impl Fn(super::model::FunctionId) -> Option<&'program CheckedFunction>,
) -> bool {
    let mut found = false;
    for_each_call(std::slice::from_ref(statement), &mut |function, _, _| {
        found |= callee(function).is_none_or(|callee| {
            !callee.postconditions.is_empty() || !callee.range_facts.postconditions.is_empty()
        });
    });
    found
}

/// Collect every deferrable record; unrelated debt never disables the walk.
fn deferred_records(
    function: &CheckedFunction,
    functions: &[&CheckedFunction],
    nominals: &[CheckedNominal],
    elements: &[super::model::CheckedType],
) -> Vec<(usize, walk::DeferredAnswer)> {
    use super::entailment::ObligationFamily;
    use super::obligations::ObligationSubject;
    let mut pending = Vec::new();
    for (index, record) in function.obligations.iter().enumerate() {
        let Some(answer) = function.entailment.answers.get(index).copied().flatten() else {
            continue;
        };
        if answer.discharged(&function.entailment) {
            continue;
        }
        match record.subject {
            ObligationSubject::Source {
                family:
                    ObligationFamily::Bounds
                    | ObligationFamily::IntegerDomain
                    | ObligationFamily::ConversionDomain,
                ..
            }
            | ObligationSubject::LoopInvariant { .. } => {
                pending.push((index, walk::DeferredAnswer::Pending))
            }
            ObligationSubject::SourceProof => {
                let super::obligations::RecordAnswer::SourceProof(proof) = answer else {
                    continue;
                };
                let Some(proof) = function.entailment.source_proofs.get(proof) else {
                    continue;
                };
                let check = &proof.check;
                // A failed target can be deferred; an invalid ordinary certificate cannot.
                if check.redundant
                    || check.source_failure.is_some()
                    || check.certificate_failure.is_some()
                    || check.residual_failure.is_some()
                    || check.first_unproved_premise.is_some()
                {
                    continue;
                }
                pending.push((index, walk::DeferredAnswer::Pending));
            }
            ObligationSubject::CallRequirement { .. }
                if record.rule != super::SemanticRule::Type11 =>
            {
                // TYPE-11 is judged as a state invariant. PRE-1 requirements
                // remain ordinary calls even when OP-14 owns their diagnostic.
                pending.push((index, walk::DeferredAnswer::Pending));
            }
            _ => {}
        }
    }
    if !pending.is_empty() {
        let selected = selection::selected_sites(function, functions, nominals, elements);
        pending.retain(|(index, _)| selected.selects(&function.obligations[*index]));
    }
    pending
}
