//! Each certificate the active checker meets, as written: the steps after
//! every local invariant, each step's comparison or values formed by the
//! relation formation in the local invariant's environment [PRF-1], the
//! range fact its name's lexical lookup finds, the struct its first value's
//! type instantiates, its multiplicity's resolution, and the name of every
//! type invariant by the struct that declares it, for a named step's type
//! lookup [PRF-2]. The unit's contract table keeps them for the new
//! checker's sources wherever the relation formation runs
//! (`sources::contracts`), and a recording keeps them for the compiler's
//! tests.
//!
//! Recording is off unless a test starts it on its thread; the active
//! checker then records each certificate before it judges the invariant and
//! changes no verdict. A worker that [`crate::in_parallel`] starts records
//! into the recording of the thread that started it. It is deleted with
//! the active checker's certificates when the new checker becomes active.

use std::cell::RefCell;
use std::sync::{Arc, Mutex, PoisonError};

use super::super::relation::recording::{FormationRecord, Site};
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

/// A recording's lookups: the relations the new formation formed, and the
/// type invariants' names.
struct Recorded<'r> {
    records: &'r Records,
    relations: &'r [FormationRecord],
}

impl Lookups for Recorded<'_> {
    fn range_fact(&self, node: &NodePath) -> Result<Formed<Read>, NoFact> {
        formed(self.relations, &[Site::Requires, Site::HeaderInvariant], node)
    }

    fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        _nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>> {
        self.records.type_lookup(name, Some(declaration), self.relations)
    }

    // The active rules, which a recording reads, admit no generic struct's
    // invariant [TYPE-11].
    fn inactive_invariant(&self, _name: &str, _declaration: DeclarationId, _nominal: NominalId) -> bool {
        false
    }
}

/// What one recording holds.
#[derive(Clone, Debug, Default)]
pub(crate) struct Records {
    pub(crate) certificates: Vec<WrittenCertificate>,
    pub(crate) type_invariants: Vec<TypeInvariantName>,
}

/// The records of one recording, shared by the threads that record into it.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Records>>);

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Recording on this thread, and on the workers it starts, from `start`
/// until `finish`.
pub(crate) struct Recording(Sink);

impl Recording {
    pub(crate) fn start() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Records::default())));
        join(Some(sink.clone()));
        Self(sink)
    }

    pub(crate) fn finish(self) -> Records {
        let mut records = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        std::mem::take(&mut *records)
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        join(None);
    }
}

/// The recording of this thread, for a worker it starts.
pub(crate) fn current() -> Option<Sink> {
    SINK.with(|sink| sink.borrow().clone())
}

/// Records on this thread into `sink` from now on.
pub(crate) fn join(sink: Option<Sink>) {
    SINK.with(|current| *current.borrow_mut() = sink);
}

/// Whether a test records on this thread.
#[cfg(test)]
pub(crate) fn active() -> bool {
    SINK.with(|sink| sink.borrow().is_some())
}

/// Never outside the compiler's own tests.
#[cfg(not(test))]
pub(crate) const fn active() -> bool {
    false
}

fn with_sink(write: impl FnOnce(&mut Records)) {
    if let Some(Sink(records)) = current() {
        write(&mut records.lock().unwrap_or_else(PoisonError::into_inner));
    }
}

pub(crate) fn record_certificate(certificate: WrittenCertificate) {
    with_sink(|records| records.certificates.push(certificate));
}

pub(crate) fn record_type_invariant(name: TypeInvariantName) {
    with_sink(|records| records.type_invariants.push(name));
}

/// Why a certificate is not posed to the new checker.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum NotPosed {
    /// A step in a spelling the draft's grammar does not admit.
    Retired(Retired),
}

impl Records {
    /// The certificate recorded for the local invariant at `invariant`.
    pub(crate) fn certificate(&self, invariant: &NodePath) -> Option<&WrittenCertificate> {
        self.certificates
            .iter()
            .rev()
            .find(|certificate| certificate.invariant == *invariant)
    }

    /// The steps of the certificate of the local invariant at `invariant`,
    /// with each named step's lookups [PRF-2]; none where it has no step.
    pub(crate) fn steps(&self, invariant: &NodePath, relations: &[FormationRecord]) -> Result<Vec<Step>, NotPosed> {
        let Some(certificate) = self.certificate(invariant) else {
            return Ok(Vec::new());
        };
        certificate.steps(&Recorded {
            records: self,
            relations,
        })
    }

    /// The invariant named `name` that the type of the first written value
    /// declares, `first_type` being the struct that type instantiates
    /// [PRF-2]; `None` where it declares none of that name. Every instance
    /// of a struct declares its invariants, substituted [FN-2].
    pub(crate) fn type_lookup(
        &self,
        name: &str,
        first_type: Option<DeclarationId>,
        relations: &[FormationRecord],
    ) -> Option<Result<TypeInvariant, String>> {
        let first_type = first_type?;
        let declared = self
            .type_invariants
            .iter()
            .find(|declared| declared.declaration == first_type && declared.name == name)?;
        Some(
            relations
                .iter()
                .rev()
                .find(|record| record.site == Site::TypeInvariant && record.node.as_ref() == Some(&declared.node))
                .and_then(|record| record.new.clone().ok().map(|formed| TypeInvariant {
                    formed: Box::new(formed),
                    bound: record.type_bound.clone(),
                }))
                .ok_or_else(|| "the new formation formed no invariant for the name".to_owned()),
        )
    }
}

/// What the new formation formed at one of `sites` at `node`.
fn formed(relations: &[FormationRecord], sites: &[Site], node: &NodePath) -> Result<Formed<Read>, NoFact> {
    relations
        .iter()
        .rev()
        .find(|record| sites.contains(&record.site) && record.node.as_ref() == Some(node))
        .map_or(Err(NoFact::Unformed), |record| record.new.clone().map_err(|failure| NoFact::of(&failure)))
}
