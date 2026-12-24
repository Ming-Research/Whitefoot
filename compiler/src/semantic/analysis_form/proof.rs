//! Where each obligation record of the checked function is owed.
//!
//! A record becomes one [`IrProof::Obligation`] placed where the build first
//! reaches the record's site: before the instruction whose node is that site,
//! after the operands it is judged over. A postcondition record is owed at
//! every return instead, as [`IrProof::Postcondition`]. A record of a
//! requirement's read is owed at the entry before that requirement, in the
//! state its earlier ones give [REL-3]. Any other record whose site the body
//! never reaches is placed at the entry, after the requirements: the record of
//! a postcondition's read is one, and the new checker answers it at each exit
//! that owes it and reads nothing from this placement.

use std::collections::HashMap;

use super::super::SemanticCompilerFailure;
use super::super::model::CheckedFunction;
use super::super::RelationPlace;
use super::super::obligations::{ObligationSubject, OwedIn};
use super::Builder;
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrOrigin, IrProof, IrRegionId};

/// The records by site, and the postcondition records apart; a
/// requirement's own, which [`Builder::requirement_records`] places, in
/// neither.
pub(super) fn record_sites(function: &CheckedFunction) -> (HashMap<&NodePath, Vec<u32>>, Vec<u32>) {
    let mut sites: HashMap<&NodePath, Vec<u32>> = HashMap::new();
    let mut postconditions = Vec::new();
    for (index, record) in function.obligations.iter().enumerate() {
        let Ok(index) = u32::try_from(index) else {
            break;
        };
        if matches!(record.owed_in, OwedIn::Relation { place: RelationPlace::Requirement, .. }) {
            continue;
        }
        match record.subject {
            ObligationSubject::Postcondition { .. } => postconditions.push(index),
            ObligationSubject::Condition
            | ObligationSubject::Source { .. }
            | ObligationSubject::CallRequirement { .. }
            | ObligationSubject::AtomicExit { .. }
            | ObligationSubject::LoopInvariant { .. }
            | ObligationSubject::SourceProof => sites.entry(&record.site).or_default().push(index),
        }
    }
    (sites, postconditions)
}

impl Builder<'_> {
    /// Owes here every record of a read of the requirement `clause` writes.
    pub(super) fn requirement_records(&mut self, clause: &NodePath) -> Result<(), SemanticCompilerFailure> {
        let function = self.function;
        for (index, record) in function.obligations.iter().enumerate() {
            if matches!(
                &record.owed_in,
                OwedIn::Relation { place: RelationPlace::Requirement, clause: owner } if owner == clause
            ) {
                let node = self.node(&record.site)?;
                let record = u32::try_from(index).map_err(|_| self.failure)?;
                self.emit(node, IrAnalysisInstruction::Proof(IrProof::Obligation { record }));
            }
        }
        Ok(())
    }

    /// Owes here every record whose site is `site` and is not yet placed.
    pub(super) fn offer(&mut self, site: &NodePath) -> Result<(), SemanticCompilerFailure> {
        if self.current.is_none() {
            return Ok(());
        }
        if let Some(records) = self.sites.remove(site) {
            let node = self.node(site)?;
            for record in records {
                self.emit(node, IrAnalysisInstruction::Proof(IrProof::Obligation { record }));
            }
        }
        Ok(())
    }

    /// Places every record the body did not reach at the entry, in record
    /// order.
    pub(super) fn place_remaining_records(&mut self) -> Result<(), SemanticCompilerFailure> {
        let function = self.function;
        let mut remaining = self.sites.drain().flat_map(|(_, records)| records).collect::<Vec<_>>();
        remaining.sort_unstable();
        let mut instructions = Vec::with_capacity(remaining.len());
        let mut origins = Vec::with_capacity(remaining.len());
        for record in remaining {
            let site = &function
                .obligations
                .get(record as usize)
                .ok_or(self.failure)?
                .site;
            origins.push(IrOrigin {
                node: self.node(site)?,
                statement: IrRegionId(0),
            });
            instructions.push(IrInstruction::Analysis(IrAnalysisInstruction::Proof(
                IrProof::Obligation { record },
            )));
        }
        let entry = self.blocks.first_mut().ok_or(self.failure)?;
        let at = self.entry_records;
        entry.instructions.splice(at..at, instructions);
        entry.origins.splice(at..at, origins);
        Ok(())
    }
}
