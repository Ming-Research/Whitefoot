//! The draft's judgment of a consumption written on a bare reference variable.
//!
//! `move p` is [TYPE-7]'s implicit read where its position requires a value of
//! the referent type, and [OWN-1]'s rejection everywhere else; both name `p`
//! [DIAG-4]. Only the position's own judgment knows which it is, so the use is
//! checked as the bare `p`, and the enclosing statement rejects it.

use super::super::{CheckStop, Checker};
use crate::semantic::check::CheckContext;
use crate::semantic::model::CheckedType;
use crate::syntax::NodeId;
use crate::{RuleSet, SemanticIssueKind, SemanticLocation, SemanticRule};

/// The first consumption of a bare reference variable a statement met.
pub(in crate::semantic::check) struct MovedReference {
    use_node: NodeId,
    place: NodeId,
    consumption: SemanticIssueKind,
    read_repair: String,
}

/// Whether a statement is being checked that rejects such a consumption.
#[derive(Default)]
pub(in crate::semantic::check) enum MovedReferences {
    #[default]
    NoStatement,
    Statement(Option<Box<MovedReference>>),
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
        match &mut self.body.moved_references {
            MovedReferences::NoStatement => {
                self.types
                    .declarations
                    .issue_node(SemanticRule::Own1, place, consumption)
            }
            MovedReferences::Statement(met) => {
                met.get_or_insert_with(|| {
                    Box::new(MovedReference {
                        use_node,
                        place,
                        consumption,
                        read_repair,
                    })
                });
                Ok(())
            }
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
            format!("write `{name}^` in place of `move {name}`")
        } else {
            let ty = self.types.checked_type_name(ty)?;
            format!(
                "`{name}` is a reference and owns nothing to consume; write an owned value of type `{ty}` in place of `move {name}`"
            )
        })
    }

    /// Checks one statement by `check` and rejects the consumption of a
    /// reference it met. One met before a nested statement is rejected there.
    pub(super) fn judge_moved_references<Checked>(
        &mut self,
        check: impl FnOnce(&mut Self) -> Result<Checked, CheckStop>,
    ) -> Result<Checked, CheckStop> {
        if self.types.declarations.rule_set() != RuleSet::Draft {
            return check(self);
        }
        let entered = MovedReferences::Statement(None);
        let outer = std::mem::replace(&mut self.body.moved_references, entered);
        if let MovedReferences::Statement(Some(met)) = outer {
            return self.reject_moved_reference(met);
        }
        let checked = check(self);
        let met = std::mem::replace(&mut self.body.moved_references, outer);
        let MovedReferences::Statement(Some(met)) = met else {
            return checked;
        };
        match checked {
            Ok(_) => self.reject_moved_reference(met),
            // The position required a value: the same rejection, at the place.
            Err(CheckStop::Issue(mut issue)) if issue.rule == SemanticRule::Type7 => {
                let tree = &self.types.declarations.tree;
                let SemanticLocation::SourceNode(_, at) = &issue.location;
                if *at == tree.coordinate(met.use_node)?
                    && let SemanticIssueKind::MissingDereference { mechanical_fix } =
                        &mut issue.kind
                {
                    *mechanical_fix = met.read_repair;
                    issue.location = SemanticLocation::SourceNode(
                        tree.path(met.place)?.clone(),
                        tree.coordinate(met.place)?,
                    );
                }
                Err(CheckStop::Issue(issue))
            }
            Err(stop) => Err(stop),
        }
    }

    fn reject_moved_reference<Checked>(
        &self,
        met: Box<MovedReference>,
    ) -> Result<Checked, CheckStop> {
        self.types
            .declarations
            .issue_node(SemanticRule::Own1, met.place, met.consumption)
    }
}
