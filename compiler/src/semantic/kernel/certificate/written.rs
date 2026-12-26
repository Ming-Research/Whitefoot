//! Each certificate as written: the steps after a local invariant, each
//! step's comparison or values formed by the relation formation in the local
//! invariant's environment [PRF-1], the range fact its name's lexical lookup
//! finds, the struct its first value's type instantiates, its multiplicity's
//! resolution, and the name of every type invariant by the struct that
//! declares it, for a named step's type lookup [PRF-2]. The unit's contract
//! table keeps them for the walk (`sources::contracts`).

use super::super::relation::{Arguments, FormationFailure, Formed, PayloadRead, Read, Subscript, WrittenComparison};
use super::{Multiplicity, Named, Premise, Step, TypeInvariant};
use crate::semantic::model::NominalId;
use crate::{DeclarationId, NodePath};

/// One local invariant's certificate, as written.
#[derive(Clone, Debug)]
pub(crate) struct WrittenCertificate {
    /// The local invariant's statement.
    pub(crate) invariant: NodePath,
    /// The local invariant's name.
    pub(crate) name: String,
    /// Whether the function is a concrete instance of its type parameters,
    /// where a step whose form its values' types do not admit is inactive
    /// [REL-3, PRF-1]; at the symbolic instance such a form is refused.
    pub(crate) concrete: bool,
    pub(crate) steps: Vec<WrittenStep>,
}

/// One `proof_use`, as written.
#[derive(Clone, Debug)]
pub(crate) struct WrittenStep {
    pub(crate) node: NodePath,
    pub(crate) spelling: String,
    pub(crate) premise: WrittenPremise,
    /// The multiplicity of a multiplied comparison.
    pub(crate) multiplicity: Option<Multiplicity>,
}

/// What a step's premise is, as written.
#[derive(Clone, Debug)]
pub(crate) enum WrittenPremise {
    Comparison {
        formed: Result<Formed<Read>, FormationFailure>,
        /// The operator as written and, for integer sides, the comparison
        /// as DER-1 writes it.
        shape: Result<WrittenComparison<Read>, FormationFailure>,
        /// Each subscript the comparison reads [REL-4].
        subscripts: Vec<Subscript>,
        /// Each payload selection it writes [REL-4].
        payloads: Vec<PayloadRead>,
    },
    Named {
        name: String,
        arguments: Result<Arguments, FormationFailure>,
        /// The node of the range fact the lexical lookup found.
        lexical: Option<NodePath>,
        /// The first value's struct declaration and its instance [FN-2].
        first_type: Option<(DeclarationId, NominalId)>,
    },
    Retired(Retired),
    /// A step the recorder could not read, and why: the compiler's gap.
    Unread(String),
}

/// A step spelling the active grammar parses and the draft's does not
/// [PRF-1].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Retired {
    /// A decimal multiplicity, `use 2 times (..);`.
    DecimalMultiplicity,
    /// A bare name, `use NAME;`.
    BareName,
    /// A multiplied name, `use m times NAME;`.
    MultipliedName,
}

/// One type invariant's name, by the struct that declares it: every
/// instance of the struct has it [PRF-2].
#[derive(Clone, Debug)]
pub(crate) struct TypeInvariantName {
    pub(crate) declaration: DeclarationId,
    pub(crate) name: String,
    pub(crate) node: NodePath,
}

/// Why a range fact the lexical lookup found has no relation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NoFact {
    /// Its form fails a condition of [REL-5]; at a concrete instance the
    /// fact is inactive [REL-3].
    Refused,
    /// The formation stopped at a limit, or kept nothing: the compiler's
    /// gap.
    Unformed,
}

impl NoFact {
    /// Why the formation gave no relation.
    pub(crate) const fn of(failure: &FormationFailure) -> Self {
        match failure {
            FormationFailure::Refused { .. } => Self::Refused,
            _ => Self::Unformed,
        }
    }
}

/// What a named step's lookups find of its name [PRF-2].
pub(crate) trait Lookups {
    /// The relation formed at `node`, the node of a range fact the lexical
    /// lookup resolves the name to.
    fn range_fact(&self, node: &NodePath) -> Result<Formed<Read>, NoFact>;

    /// The invariant named `name` that the struct `declaration` declares,
    /// formed over its binder as the parameter 0, or why it is not formed;
    /// `None` where it declares none of that name.
    fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>>;

    /// Whether that invariant is inactive at the instance `nominal` [REL-3].
    fn inactive_invariant(&self, name: &str, declaration: DeclarationId, nominal: NominalId) -> bool;
}

impl WrittenCertificate {
    /// The steps of the certificate, with each named step's lookups
    /// [PRF-2] as `lookups` finds them, each step inactive at the instance
    /// kept as [`Premise::Inactive`].
    pub(crate) fn steps(&self, lookups: &dyn Lookups) -> Result<Vec<Step>, NotPosed> {
        self.steps
            .iter()
            .map(|step| {
                let premise = match &step.premise {
                    WrittenPremise::Retired(retired) => return Err(NotPosed::Retired(*retired)),
                    WrittenPremise::Unread(why) => Premise::Unread(why.clone()),
                    premise if (self.concrete && inactive(premise, lookups)) || names_inactive(premise, lookups) => {
                        Premise::Inactive
                    }
                    WrittenPremise::Comparison { formed, shape, subscripts, payloads } => Premise::Comparison {
                        relation: match formed {
                            Ok(Formed::Plain(relation)) => Ok(relation.clone()),
                            Ok(Formed::Forall(_)) => Err(FormationFailure::Malformed {
                                node: step.node.clone(),
                            }),
                            Err(failure) => Err(failure.clone()),
                        },
                        shape: shape.as_ref().ok().cloned(),
                        multiplicity: step.multiplicity.clone(),
                        subscripts: subscripts.clone(),
                        payloads: payloads.clone(),
                    },
                    WrittenPremise::Named {
                        name,
                        arguments,
                        lexical,
                        first_type,
                    } => Premise::Named(Named {
                        name: name.clone(),
                        arguments: arguments.clone(),
                        lexical: lexical.as_ref().map(|node| {
                            lookups
                                .range_fact(node)
                                .ok()
                                .filter(|formed| matches!(formed, Formed::Forall(_)))
                                .map(|formed| (node.clone(), formed))
                                .ok_or_else(|| "the new formation formed no range fact for the name".to_owned())
                        }),
                        by_type: first_type.and_then(|(declaration, nominal)| {
                            lookups.type_invariant(name, declaration, nominal)
                        }),
                    }),
                };
                Ok(Step {
                    node: step.node.clone(),
                    spelling: step.spelling.clone(),
                    premise,
                })
            })
            .collect()
    }
}

/// Whether a step's instance is inactive at a concrete instance, a value's
/// type being one its use does not admit [REL-3]: a comparison or a written
/// value refused there, a named range fact refused there, or a value that is
/// no integer in the place of a range fact's bound variable. The symbolic
/// instance formed the same step, so no other refusal reaches here; a limit
/// or a read a spawn has not delivered is no inactivity.
fn inactive(premise: &WrittenPremise, lookups: &dyn Lookups) -> bool {
    match premise {
        WrittenPremise::Comparison { formed, .. } => matches!(formed, Err(FormationFailure::Refused { .. })),
        WrittenPremise::Named { arguments, lexical, .. } => {
            let unfit = match arguments {
                Ok(arguments) => arguments.non_integer(usize::from(lexical.is_none())).is_some(),
                Err(failure) => matches!(failure, FormationFailure::Refused { .. }),
            };
            unfit
                || lexical
                    .as_ref()
                    .is_some_and(|node| lookups.range_fact(node).err() == Some(NoFact::Refused))
        }
        WrittenPremise::Retired(_) | WrittenPremise::Unread(_) => false,
    }
}

/// Whether a step names a type invariant inactive at the instance its first
/// value has [REL-3], whatever function writes the step. A name the lexical
/// lookup finds is no type's.
fn names_inactive(premise: &WrittenPremise, lookups: &dyn Lookups) -> bool {
    let WrittenPremise::Named { name, lexical: None, first_type: Some((declaration, nominal)), .. } = premise else {
        return false;
    };
    lookups.inactive_invariant(name, *declaration, *nominal)
}

/// Why a certificate is not posed to the new checker.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum NotPosed {
    /// A step in a spelling the draft's grammar does not admit.
    Retired(Retired),
}
