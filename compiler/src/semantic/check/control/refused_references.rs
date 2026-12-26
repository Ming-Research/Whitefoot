//! The draft's judgment of a bare reference variable whose use is refused
//! whatever its position: a consumption `move p` [OWN-1], or a use of an ended
//! reference [REF-2].
//!
//! The position may refuse the same use by another rule, as [TYPE-7] does where
//! a value of the referent type is required, and [DIAG-4] cites the rule
//! defined first. Only the position's own judgment knows its rule, so the use
//! is checked on as the bare `p`, and the enclosing statement chooses. A
//! returned value and a loop's endpoint are judged for [TYPE-7] before their
//! operand is checked, and reject it themselves.

use std::collections::HashMap;

use super::super::repairs::writer_references;
use super::super::{CheckStop, Checker, LocalBinding};
use crate::semantic::check::{CheckContext, FunctionContext};
use crate::semantic::model::CheckedType;
use crate::syntax::NodeId;
use crate::{
    DeclarationId, FixedTerminal, Production, RuleSet, SemanticCompilerFailure, SemanticIssue,
    SemanticIssueKind, SemanticLocation, SemanticRule,
};

/// The first refused use of a bare reference variable a statement met.
pub(in crate::semantic::check) struct RefusedReference {
    use_node: NodeId,
    place: NodeId,
    /// The rejection that stands whatever the position.
    rejection: Box<SemanticIssue>,
    /// For a consumption, what to write where a value is required.
    read_repair: Option<String>,
}

/// Whether a statement is being checked that rejects such a use.
#[derive(Default)]
pub(in crate::semantic::check) enum RefusedReferences {
    #[default]
    NoStatement,
    Statement(Option<Box<RefusedReference>>),
}

impl Checker<'_, '_> {
    /// Leaves the consumption of the reference at `place` to the statement
    /// being checked, or rejects it here where there is none.
    pub(in crate::semantic::check) fn defer_moved_reference(
        &mut self,
        check_context: &CheckContext<'_>,
        use_node: NodeId,
        place: NodeId,
        ty: CheckedType,
        consumption: SemanticIssueKind,
    ) -> Result<(), CheckStop> {
        let read_repair = self.moved_reference_repair(check_context, place, ty)?;
        let rejection = self
            .types
            .declarations
            .issue_value(SemanticRule::Own1, place, consumption);
        self.defer_refused_reference(use_node, place, rejection, Some(read_repair))
    }

    /// Judges the validity of the reference `local` used bare at `use_node`,
    /// and leaves its rejection to the statement being checked.
    pub(in crate::semantic::check) fn check_bare_reference_valid(
        &mut self,
        local: &LocalBinding,
        use_node: NodeId,
        place: NodeId,
    ) -> Result<(), CheckStop> {
        match self.check_reference_valid(local, use_node) {
            Err(rejection) if self.types.declarations.rule_set() == RuleSet::Draft => {
                self.defer_refused_reference(use_node, place, rejection, None)
            }
            judged => judged,
        }
    }

    fn defer_refused_reference(
        &mut self,
        use_node: NodeId,
        place: NodeId,
        rejection: CheckStop,
        read_repair: Option<String>,
    ) -> Result<(), CheckStop> {
        match (&mut self.body.refused_references, rejection) {
            (RefusedReferences::Statement(met), CheckStop::Issue(rejection)) => {
                met.get_or_insert_with(|| {
                    Box::new(RefusedReference {
                        use_node,
                        place,
                        rejection,
                        read_repair,
                    })
                });
                Ok(())
            }
            (_, rejection) => Err(rejection),
        }
    }

    /// What to write for `move p` where a value of type `ty` is required.
    pub(super) fn moved_reference_repair(
        &self,
        check_context: &CheckContext<'_>,
        place: NodeId,
        ty: CheckedType,
    ) -> Result<String, CheckStop> {
        let name = self.types.declarations.tree.source_spelling(place)?;
        Ok(if self.types.is_copy_type(check_context, ty)? {
            writer_references::consumed_copy_reference(&name)
        } else {
            writer_references::consumed_reference(&name, &self.types.checked_type_name(ty)?)
        })
    }

    /// [TYPE-7] Rejects a returned reference where a result of its referent
    /// type `required` is, before the operand's own judgments.
    pub(super) fn check_return_implicit_read(
        &self,
        context: FunctionContext<'_, '_>,
        expression: NodeId,
        required: CheckedType,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let declarations = &self.types.declarations;
        match declarations.return_implicit_read(context, expression, required, bindings)? {
            Some(atom) => {
                self.reject_implicit_read(context.check_context, expression, atom, required)
            }
            None => Ok(()),
        }
    }

    /// Rejects a reference variable written as `atom` where a value of its
    /// referent type `ty` is required, and found before `atom` is checked: at
    /// `node`, or at the variable where the draft's source consumes it.
    pub(super) fn reject_implicit_read<Checked>(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        atom: NodeId,
        ty: CheckedType,
    ) -> Result<Checked, CheckStop> {
        let declarations = &self.types.declarations;
        let tree = &declarations.tree;
        let (at, mechanical_fix) = if declarations.rule_set() == RuleSet::Draft
            && tree.has_fixed(atom, FixedTerminal::Move)?
        {
            let place = tree
                .first_child_with(atom, Production::Place)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            (place, self.moved_reference_repair(check_context, place, ty)?)
        } else {
            (node, "write `holder^`".to_owned())
        };
        declarations.issue_node(
            SemanticRule::Type7,
            at,
            SemanticIssueKind::MissingDereference { mechanical_fix },
        )
    }

    /// Checks one statement by `check` and rejects the refused use of a
    /// reference it met. One met before a nested statement is rejected there.
    pub(super) fn judge_refused_references<Checked>(
        &mut self,
        check: impl FnOnce(&mut Self) -> Result<Checked, CheckStop>,
    ) -> Result<Checked, CheckStop> {
        if self.types.declarations.rule_set() != RuleSet::Draft {
            return check(self);
        }
        let entered = RefusedReferences::Statement(None);
        let outer = std::mem::replace(&mut self.body.refused_references, entered);
        if let RefusedReferences::Statement(Some(met)) = outer {
            return Err(CheckStop::Issue(met.rejection));
        }
        let checked = check(self);
        let met = std::mem::replace(&mut self.body.refused_references, outer);
        let RefusedReferences::Statement(Some(met)) = met else {
            return checked;
        };
        self.cite_refused_reference(*met, checked.err())
    }

    /// [DIAG-4] The one rejection of the use `met`, where checking its
    /// statement on stopped at `stop`: two rules that refuse the same use give
    /// the one defined first, a position's rule or the use's own. The active
    /// ranks order these rules as the draft's text does.
    fn cite_refused_reference<Checked>(
        &self,
        met: RefusedReference,
        stop: Option<CheckStop>,
    ) -> Result<Checked, CheckStop> {
        let tree = &self.types.declarations.tree;
        let mut issue = match stop {
            Some(CheckStop::Issue(issue)) => issue,
            // The walk is repeated or was only asked a question: no verdict.
            Some(
                stop @ (CheckStop::ReferenceSummaryChanged
                | CheckStop::PostconditionPrerequisiteUnavailable),
            ) => return Err(stop),
            // The use is a certain rejection, and no later stop hides it.
            Some(_) | None => return Err(CheckStop::Issue(met.rejection)),
        };
        let SemanticLocation::SourceNode(_, at) = &issue.location;
        if *at != tree.coordinate(met.use_node)? && *at != tree.coordinate(met.place)? {
            // No rule orders distinct nodes. An ended reference is refused
            // where it is met; a consumption yields to its statement's rule,
            // as [ERR-3]'s for a propagated operand.
            return Err(CheckStop::Issue(if met.read_repair.is_some() {
                issue
            } else {
                met.rejection
            }));
        }
        if issue.rule.definition_rank() >= met.rejection.rule.definition_rank() {
            return Err(CheckStop::Issue(met.rejection));
        }
        if let (Some(read_repair), SemanticRule::Type7, SemanticIssueKind::MissingDereference { mechanical_fix }) =
            (met.read_repair, issue.rule, &mut issue.kind)
        {
            *mechanical_fix = read_repair;
            issue.location = SemanticLocation::SourceNode(
                tree.path(met.place)?.clone(),
                tree.coordinate(met.place)?,
            );
        }
        Err(CheckStop::Issue(issue))
    }
}
