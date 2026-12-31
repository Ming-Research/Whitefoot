//! The rejections a certificate carries [PRF-1, PRF-2, REL-6]: each rule's
//! payload [DIAG-1] and its repair's alternatives [DIAG-5]. The repairs'
//! words are the compiler's and live with every other repair's
//! ([`crate::semantic::check::repairs`]).

use super::super::derive::Outcome as Derived;
use super::super::derive::instances::Ceiling;
use super::super::relation::{Refusal, Relation};
use super::super::sources::derivation::Judged;
use super::Target;
use crate::NodePath;
use crate::semantic::check::repairs::certificate_repair;

/// A certificate's own rejection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Rejection {
    Prf1(Prf1),
    Prf2(Prf2),
}

impl Rejection {
    pub(crate) const fn rule(&self) -> &'static str {
        match self {
            Self::Prf1(_) => "PRF-1",
            Self::Prf2(_) => "PRF-2",
        }
    }

    pub(crate) fn repair(&self) -> &[Alternative] {
        match self {
            Self::Prf1(payload) => &payload.repair,
            Self::Prf2(payload) => &payload.repair,
        }
    }

    /// The condition that fails, in words: [PRF-1]'s, or how the step's name
    /// is found and how many values its instance takes [PRF-2].
    pub(crate) fn condition(&self) -> String {
        match self {
            Self::Prf1(payload) => payload.condition.describe(),
            Self::Prf2(payload) => {
                let found = if payload.found_by.is_empty() {
                    "no lookup".to_owned()
                } else {
                    payload
                        .found_by
                        .iter()
                        .map(|lookup| lookup.describe())
                        .collect::<Vec<_>>()
                        .join(" and ")
                };
                let takes = payload.takes.map_or_else(String::new, |takes| {
                    format!("; the values its instance takes: {takes}")
                });
                format!("the name `{}` is found by {found}{takes}", payload.name)
            }
        }
    }

    /// The rejection as the payload lines a writer reads, without its repair.
    #[cfg(test)]
    pub(crate) fn payload(&self) -> String {
        let mut lines = vec![format!("[{}]", self.rule())];
        let Self::Prf1(payload) = self else {
            lines.push(format!("condition: {}", self.condition()));
            return lines.join("\n");
        };
        if let Some(step) = &payload.step {
            lines.push(format!("step: {step}"));
        }
        lines.push(format!("condition: {}", self.condition()));
        if let Some(read) = payload.condition.pending() {
            lines.push(format!("binding: {}", read.binding));
            lines.push(format!("declared_at: {}", read.declaration_text));
            lines.push(format!("join: {}", read.join_text));
        }
        if let Some(derivation) = &payload.derivation {
            lines.push(format!("goal: {}", derivation.goal));
            lines.push(format!(
                "disposition: {}",
                derivation.disposition.describe()
            ));
            lines.push(format!("residual: {}", derivation.residual.join(", ")));
        }
        lines.join("\n")
    }

    /// The payload lines, then a line for each alternative of the repair.
    #[cfg(test)]
    pub(crate) fn render(&self) -> String {
        let mut lines = vec![self.payload()];
        for alternative in self.repair() {
            lines.push(format!("repair: {}", alternative.words()));
        }
        lines.join("\n")
    }
}

/// [PRF-1]'s payload: the step, the condition it fails and, for a
/// derivation, its goal, disposition and residual.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Prf1 {
    /// The smallest node of the failure.
    pub(crate) node: NodePath,
    /// The step as written; none for the redundancy of the whole
    /// certificate.
    pub(crate) step: Option<String>,
    pub(crate) condition: Condition,
    pub(crate) derivation: Option<Derivation>,
    pub(crate) repair: Vec<Alternative>,
}

/// The conditions of [PRF-1], in the order its rejection names the first
/// failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Condition {
    /// The read's exact source coordinate, binding and join [REL-3].
    Pending(Box<super::super::relation::PendingRead>),
    /// The step does not form as a local invariant's relation forms.
    Formation,
    /// The multiplicity names no live binding or named const of an unsigned
    /// integer type, or comes before a comparison other than the five.
    Multiplicity { reason: &'static str },
    /// The basis decides the target with no step.
    Redundant,
    /// More than 4096 steps, at the first step beyond the count.
    Count { steps: usize },
    /// The step states what an earlier step states.
    Repeated { earlier: String },
    /// The step is not derived in the entering state.
    Derivation,
    /// The product of the multiplicity with the term numbered `term`, from 1,
    /// folds to no exact multiplication. With `iteration` the term is one of
    /// a separation certificate's two names, whose product is one the loop's
    /// body forms.
    Fold { term: usize, iteration: bool },
}

impl Condition {
    /// The read before its join, where that is what fails.
    pub(crate) fn pending(&self) -> Option<&super::super::relation::PendingRead> {
        match self {
            Self::Pending(read) => Some(read),
            _ => None,
        }
    }

    fn describe(&self) -> String {
        match self {
            Self::Pending(_) => "the step reads a result before its join".to_owned(),
            Self::Formation => "the step does not form".to_owned(),
            Self::Multiplicity { reason } => (*reason).to_owned(),
            Self::Redundant => "the certificate is redundant".to_owned(),
            Self::Count { steps } => format!("the certificate holds {steps} steps, more than 4096"),
            Self::Repeated { earlier } => {
                format!("the step states what the earlier step {earlier} states")
            }
            Self::Derivation => "the step is not derived in the entering state".to_owned(),
            Self::Fold {
                term,
                iteration: true,
            } => format!(
                "the product of the multiplicity with the step's term {term} is the result of no exact multiplication of the multiplicity and the loop's binder in the loop's body with its domain derived where the body begins"
            ),
            Self::Fold {
                term,
                iteration: false,
            } => format!(
                "the product of the multiplicity with the step's term {term} is the result of no exact multiplication applied on every path to the step with its domain derived"
            ),
        }
    }
}

/// A derivation's goal, disposition and residual, each as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Derivation {
    pub(crate) goal: String,
    pub(crate) disposition: Disposition,
    pub(crate) residual: Vec<String>,
}

/// [DIAG-1]'s dispositions a certificate's rejection names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Disposition {
    Unproved,
    Refuted,
    OverCeiling(Ceiling),
    Redundant,
}

impl Disposition {
    pub(crate) const fn describe(self) -> &'static str {
        match self {
            Self::Unproved => "unproved",
            Self::Refuted => "refuted",
            Self::OverCeiling(Ceiling::Atoms) => "over the ceiling of 4096 atoms",
            Self::OverCeiling(Ceiling::Instances) => {
                "over the ceiling of 256 instances of one fact"
            }
            Self::Redundant => "redundant",
        }
    }
}

/// [PRF-2]'s payload: the name, the lookups that found it and the number of
/// values its instance takes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Prf2 {
    pub(crate) node: NodePath,
    pub(crate) name: String,
    pub(crate) found_by: Vec<Lookup>,
    /// The values the instance takes, where one lookup found the name.
    pub(crate) takes: Option<usize>,
    pub(crate) repair: Vec<Alternative>,
}

/// The two lookups of a step's name [PRF-2].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Lookup {
    Lexical,
    Type,
}

impl Lookup {
    const fn describe(self) -> &'static str {
        match self {
            Self::Lexical => "the lexical lookup",
            Self::Type => "the type lookup",
        }
    }
}

/// [REL-6]'s payload for a local invariant whose target is not derived with
/// its certificate's steps: the place, the relation's clause, the instance,
/// its first atom not derived and the disposition [DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Rel6 {
    pub(crate) node: NodePath,
    /// The local invariant's name.
    pub(crate) place: String,
    /// The target as written.
    pub(crate) clause: String,
    /// The instance owed: a local invariant's row substitutes nothing, so it
    /// is the clause [REL-3].
    pub(crate) instance: String,
    pub(crate) first_atom: String,
    pub(crate) disposition: Disposition,
    pub(crate) repair: Vec<Alternative>,
}

impl Rel6 {
    /// The rejection of a local invariant named `place` whose target the
    /// certificate's steps do not derive [REL-6]. The first atom not derived
    /// is the first part of the judgment's residual, as the target's parts
    /// are written; the whole target where the residual is the goal.
    pub(crate) fn of(target: &Target, place: &str, judgment: &Judged) -> Self {
        let disposition = match &judgment.outcome {
            Derived::Refuted => Disposition::Refuted,
            Derived::OverCeiling(ceiling) => Disposition::OverCeiling(*ceiling),
            Derived::Open { .. } | Derived::Proved => Disposition::Unproved,
        };
        let first_atom = match (&target.goal, judgment.residual.first()) {
            (Relation::And(parts), Some(first)) => parts
                .iter()
                .position(|part| part == first)
                .and_then(|index| target.parts.get(index))
                .cloned()
                .unwrap_or_else(|| target.spelling.clone()),
            _ => target.spelling.clone(),
        };
        Self {
            node: target.node.clone(),
            place: place.to_owned(),
            clause: target.spelling.clone(),
            instance: target.spelling.clone(),
            first_atom,
            disposition,
            repair: vec![Alternative::AddStep {
                clause: target.spelling.clone(),
            }],
        }
    }

    pub(crate) fn render(&self) -> String {
        let mut lines = vec![
            "[REL-6]".to_owned(),
            format!("place: invariant {}", self.place),
            format!("clause: {}", self.clause),
            format!("instance: {}", self.instance),
            format!("first atom not derived: {}", self.first_atom),
            format!("disposition: {}", self.disposition.describe()),
        ];
        for alternative in &self.repair {
            lines.push(format!("repair: {}", alternative.words()));
        }
        lines.join("\n")
    }
}

/// One alternative of a certificate rejection's repair, each one source
/// change at the rejected construct [DIAG-5].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Alternative {
    MoveToJoin,
    /// A step that does not form: the source change that lets it form, by
    /// how its formation fails [REL-5].
    FormStep {
        step: String,
        reason: Refusal,
    },
    DeleteStep {
        step: String,
    },
    /// A multiplicity of no unsigned integer type: bind it to one first.
    BindUnsigned {
        multiplicity: String,
    },
    /// A name neither lookup finds: name a range fact in scope or an
    /// invariant of the first value's type.
    NameFound {
        name: String,
    },
    /// A name both lookups find: rename one of the two facts.
    NameOneFact {
        name: String,
    },
    /// A count of values other than the instance takes.
    WriteValues {
        name: String,
        takes: usize,
    },
    /// A redundant certificate: delete its steps.
    DeleteSteps,
    /// More than 4096 steps: split the target into several invariants.
    SplitTarget,
    /// An unproved step: establish it first, by an earlier invariant or a
    /// requirement.
    ProveStepFirst {
        step: String,
    },
    /// A refuted step: replace it or delete it.
    ReplaceOrDeleteStep {
        step: String,
    },
    /// A step over a ceiling: split it into smaller steps or invariants.
    SplitStepProblem {
        step: String,
    },
    /// A product that folds to no multiplication: bind the product before
    /// the invariant, where its domain is derived.
    BindProduct {
        multiplicity: String,
        term: usize,
        step: String,
    },
    /// The same where the value is one of a separation certificate's two
    /// names: form the product with the binder in the loop's body, its domain
    /// derived where the body begins.
    BindBodyProduct {
        multiplicity: String,
    },
    /// A target not derived with its steps: add the step that derives it.
    AddStep {
        clause: String,
    },
}

impl Alternative {
    /// The alternative's words, the compiler's [DIAG-5].
    pub(crate) fn words(&self) -> String {
        certificate_repair(self)
    }

    /// The kind of an alternative, for the test that every kind is pinned.
    pub(crate) const fn kind(&self) -> &'static str {
        match self {
            Self::MoveToJoin => "move-to-join",
            Self::FormStep { .. } => "form-step",
            Self::DeleteStep { .. } => "delete-step",
            Self::BindUnsigned { .. } => "bind-unsigned",
            Self::NameFound { .. } => "name-found",
            Self::NameOneFact { .. } => "name-one-fact",
            Self::WriteValues { .. } => "write-values",
            Self::DeleteSteps => "delete-steps",
            Self::SplitTarget => "split-target",
            Self::ProveStepFirst { .. } => "prove-step-first",
            Self::ReplaceOrDeleteStep { .. } => "replace-or-delete-step",
            Self::SplitStepProblem { .. } => "split-step-problem",
            Self::BindProduct { .. } => "bind-product",
            Self::BindBodyProduct { .. } => "bind-body-product",
            Self::AddStep { .. } => "add-step",
        }
    }
}
