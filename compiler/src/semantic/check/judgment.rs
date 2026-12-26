//! The judgment of a completed inventory, where every function's records,
//! callee rows and contracts are formed: which functions are accepted, and
//! for the concrete program which statements may overlap and what its report
//! says. Each rule set has one implementation, chosen here once.

mod active;
mod draft;

use super::{CheckStop, CheckedFunctionInventory, Checker};
use crate::DeclarationId;
use crate::semantic::active_rules::ActiveRules;
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::entailment::PostconditionSchedule;
use crate::semantic::model::{CheckedFunction, FunctionId};
use crate::semantic::overlap::ProgramOverlap;
use crate::semantic::overlap::storage::CalleeBoundary;
use crate::semantic::permission_ledger::LedgerLine;

/// What the judgment of the concrete program reads beside its inventory.
pub(super) struct Concrete<'s> {
    pub(super) callees: &'s [EntailmentCallee],
    /// Whether each function of the inventory is of the program, by its id,
    /// and not only of the symbolic view.
    pub(super) ordinary: &'s [bool],
    pub(super) boundaries: &'s [CalleeBoundary],
    /// The functions the program is lowered from.
    pub(super) executable: &'s [FunctionId],
    /// The stop the symbolic view's judgment leaves to report after every
    /// rejection of the concrete functions.
    pub(super) deferred: Option<CheckStop>,
}

/// An accepted concrete program.
pub(super) struct Judged {
    pub(super) functions: Vec<CheckedFunction>,
    pub(super) postcondition_schedule: PostconditionSchedule,
    #[cfg(test)]
    pub(super) permission: crate::semantic::overlap::table::PermissionTable,
    pub(super) overlap: ProgramOverlap,
    pub(super) permission_ledger: Vec<LedgerLine>,
}

impl Checker<'_, '_> {
    /// Judges every function of the program and what of it may overlap.
    pub(super) fn judge_concrete(
        &mut self,
        functions: Vec<CheckedFunctionInventory>,
        scope: Concrete<'_>,
    ) -> Result<Judged, CheckStop> {
        match ActiveRules::of(self.types.declarations.rule_set()) {
            Some(active) => self.judge_concrete_active(active, functions, scope),
            None => self.judge_concrete_draft(functions, scope),
        }
    }

    /// Judges the `canonical` instance of each generic declaration, and gives
    /// the stop to report after every rejection of the concrete functions.
    pub(super) fn judge_symbolic(
        &mut self,
        functions: &mut [CheckedFunctionInventory],
        canonical: &[(usize, DeclarationId)],
        callees: &[EntailmentCallee],
    ) -> Result<Option<CheckStop>, CheckStop> {
        match ActiveRules::of(self.types.declarations.rule_set()) {
            Some(active) => self.judge_symbolic_active(active, functions, canonical, callees),
            None => self.judge_symbolic_draft(functions, canonical, callees),
        }
    }
}
