//! A recorder of each certificate the checker meets [`super::written`] and
//! of each type invariant's name, for the compiler's tests, with their
//! lookups over the relations a recording of the formation kept.
//!
//! Recording is off unless a test starts it on its thread and changes no
//! verdict. A worker that [`crate::in_parallel`] starts records into the
//! recording of the thread that started it.

use std::cell::RefCell;
use std::sync::{Arc, Mutex, PoisonError};

use super::super::relation::recording::FormationRecord;
use super::super::relation::{Formed, Read, Site};
use super::written::{Lookups, NoFact, TypeInvariantName, WrittenCertificate};
use super::{Step, TypeInvariant};
use crate::semantic::model::NominalId;
use crate::{DeclarationId, NodePath};

/// A recording's lookups: the relations the formation formed, and the
/// type invariants' names.
struct Recorded<'r> {
    records: &'r Records,
    relations: &'r [FormationRecord],
}

impl Lookups for Recorded<'_> {
    fn range_fact(&self, node: &NodePath) -> Result<Formed<Read>, NoFact> {
        formed(
            self.relations,
            &[Site::Requires, Site::HeaderInvariant],
            node,
        )
    }

    fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        _nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>> {
        self.records
            .type_lookup(name, Some(declaration), self.relations)
    }

    // The recorded programs declare no generic struct with an invariant.
    fn inactive_invariant(
        &self,
        _name: &str,
        _declaration: DeclarationId,
        _nominal: NominalId,
    ) -> bool {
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
    pub(crate) fn steps(&self, invariant: &NodePath, relations: &[FormationRecord]) -> Vec<Step> {
        let Some(certificate) = self.certificate(invariant) else {
            return Vec::new();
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
                .find(|record| {
                    record.site == Site::TypeInvariant
                        && record.node.as_ref() == Some(&declared.node)
                })
                .and_then(|record| {
                    record.new.clone().ok().map(|formed| TypeInvariant {
                        formed: Box::new(formed),
                        bound: record.type_bound.clone(),
                    })
                })
                .ok_or_else(|| "the formation formed no invariant for the name".to_owned()),
        )
    }
}

/// What the formation formed at one of `sites` at `node`.
fn formed(
    relations: &[FormationRecord],
    sites: &[Site],
    node: &NodePath,
) -> Result<Formed<Read>, NoFact> {
    relations
        .iter()
        .rev()
        .find(|record| sites.contains(&record.site) && record.node.as_ref() == Some(node))
        .map_or(Err(NoFact::Unformed), |record| {
            record.new.clone().map_err(|failure| NoFact::of(&failure))
        })
}
