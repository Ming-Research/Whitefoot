//! Acceptance of one analyzed function (`design/compiler/acceptance-records.md`):
//! every obligation record answered and discharged.
//!
//! The rule of an undischarged record was fixed where the checker formed it,
//! so the report is a table from that rule to its issue, filled in from the
//! record and the judgment that answered it. [DIAG-1] admits one rule and one
//! location, selected by the order in which obligations are decided.

use crate::diagnostic_repairs::described;
use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::TypeContext;
use crate::syntax::NodeId;
use crate::{
    NodePath, Production, SemanticCompilerFailure, SemanticIssue, SemanticIssueKind,
    SemanticLocation, SemanticRule, StaticObligationDisposition, UnsupportedSemanticFeature,
};

use super::super::model::{
    CheckedFunction, CheckedNumericType, CheckedReferencePreservationUse, FunctionId,
};
use super::{CheckStop, repairs};

impl<'unit> DeclarationInventory<'unit> {
    pub(super) fn source_location(&self, path: &NodePath) -> Result<SemanticLocation, CheckStop> {
        let node = self
            .tree
            .node_with_path(path)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok(SemanticLocation::SourceNode(
            path.clone(),
            self.tree.coordinate(node)?,
        ))
    }
}

impl<'unit> TypeContext<'unit> {
    /// [DIAG-1] the calls among the writes that removed a failed bound's
    /// facts, each with its callee, line and written place; none when any of
    /// the writes is not a call, whose length change no row can deny.
    pub(super) fn killing_calls(
        &self,
        function: &CheckedFunction,
        notes: &[crate::semantic::explanations::MeasureKillNote],
    ) -> Result<Vec<repairs::KillingCall>, CheckStop> {
        // [DIAG-1] a repair names a call only where the writer can change
        // what it names: a prelude function's row and contract are not the
        // writer's, so a write by one leaves the ordinary repair.
        let editable = self.editable_functions()?;
        let mut callees = std::collections::HashMap::new();
        crate::semantic::calls::for_each_call(
            function.body.as_deref().unwrap_or_default(),
            &mut |callee, call, _| {
                callees.insert(call.clone(), callee);
            },
        );
        let mut calls = Vec::new();
        for note in notes {
            let node = self
                .declarations
                .tree
                .node_with_path(&note.source)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let Some(callee_id) = callees
                .get(&note.source)
                .copied()
                .filter(|callee| editable.contains(callee))
            else {
                return Ok(Vec::new());
            };
            if self.declarations.tree.production(node)? != Production::Call {
                return Ok(Vec::new());
            }
            let spelling = self.declarations.tree.source_spelling(node)?;
            let callee = spelling
                .split('(')
                .next()
                .unwrap_or_default()
                .split("::<")
                .next()
                .unwrap_or_default()
                .to_owned();
            let (_, line) = self.declarations.tree.source_line(&note.source)?;
            calls.push(repairs::KillingCall {
                callee,
                line,
                written: note.written.clone(),
                exhibited_row: note
                    .narrowable
                    .then(|| self.exhibited_row(callee_id))
                    .flatten(),
            });
        }
        Ok(calls)
    }

    /// Name the failed incoming relation and the callee contract which can
    /// preserve it, when its measure maps to a simple reference argument.
    pub(super) fn lost_header_repair(
        &self,
        function: &CheckedFunction,
        note: &crate::semantic::explanations::LostHeaderRelationNote,
    ) -> Result<String, CheckStop> {
        let (_, line) = self.declarations.tree.source_line(&note.incoming)?;
        let calls = self.killing_calls(function, &note.calls)?;
        let mut clauses = Vec::new();
        for note in &note.calls {
            let node = self
                .declarations
                .tree
                .node_with_path(&note.source)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let mut clause = None;
            if let Some(list) = self
                .declarations
                .tree
                .first_child_with(node, Production::FieldinitList)?
            {
                for field in self
                    .declarations
                    .tree
                    .children_with(list, Production::Fieldinit)?
                {
                    let Some(atom) = self
                        .declarations
                        .tree
                        .first_child_with(field, Production::Atom)?
                    else {
                        continue;
                    };
                    let actual = self.declarations.tree.source_spelling(atom)?;
                    if actual.is_empty()
                        || !actual.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
                    {
                        continue;
                    }
                    let Some(suffix) = note.measure.strip_prefix(&format!("{actual}^")) else {
                        continue;
                    };
                    if !suffix.starts_with('.') || suffix.contains('[') {
                        continue;
                    }
                    let formal = self.declarations.identifier(field)?;
                    clause = Some(format!(
                        "ensures {formal}^{suffix} == entry({formal})^{suffix};"
                    ));
                    break;
                }
            }
            clauses.push(clause);
        }
        Ok(repairs::lost_header_relation(note, line, &calls, &clauses))
    }

    /// The rejection under `rule` of a postcondition no exit selects, at its
    /// `selector`.
    pub(super) fn no_selected_exit(
        &self,
        selector: &NodePath,
    ) -> Result<SemanticIssue, CheckStop> {
        let issue = SemanticIssue {
            rule: SemanticRule::Fn9,
            location: self.declarations.source_location(selector)?,
            kind: SemanticIssueKind::NoSelectedNormalExit {
                residual: "no selected normal exit",
                mechanical_fix: repairs::NO_SELECTED_EXIT,
            },
            request: None,
            further: Vec::new(),
            unformed: None,
        };
        Ok(self.declarations.unformed(issue, 7))
    }

    /// [FN-9] the functions whose `ensures` a writer can add to: every one
    /// but the prelude's.
    fn editable_functions(&self) -> Result<std::collections::HashSet<FunctionId>, CheckStop> {
        let mut editable = std::collections::HashSet::new();
        for signature in &self.signatures {
            if !self.declarations.tree.is_prelude_node(signature.node)? {
                editable.insert(signature.id);
            }
        }
        Ok(editable)
    }
}

/// The rejection of a use an event leaves unproved: of a reference [REF-2],
/// or of a value read where the event may have moved it out [OWN-1].
pub(super) fn unpreserved_use(used: &CheckedReferencePreservationUse, event: &'static str) -> SemanticIssueKind {
    if used.value {
        SemanticIssueKind::UseAfterMove {
            mechanical_fix: used.repair,
        }
    } else {
        SemanticIssueKind::InvalidReferenceUse {
            binder: used.binder.clone(),
            event,
            mechanical_fix: used.repair.to_owned(),
        }
    }
}
