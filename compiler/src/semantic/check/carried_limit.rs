//! [INV-2] the rejection of a type that carries a declared invariant on more
//! paths than the limit allows, at a function's position or at a construction
//! a `const` item writes, with the item it names and its repair [DIAG-1,
//! DIAG-5].

use std::sync::PoisonError;

use super::{CheckStop, TypeContext};
use crate::semantic::kernel::invariant::limit::{CarriedSet, Excess};
use crate::semantic::kernel::invariant::positions::{LimitSite, OverLimit};
use crate::semantic::kernel::relation::Step;
use crate::semantic::kernel::state::Types;
use crate::semantic::model::{CheckedNominalKind, CheckedType};
use crate::semantic::{SemanticCompilerFailure, SemanticIssue, SemanticIssueKind, SemanticRule};
use crate::syntax::NodeId;
use crate::{Production, RuleSet};

impl TypeContext<'_> {
    /// [INV-2, REL-3] a construction a `const` initializer writes at `node`
    /// forms a value of `carrying` with no function around it, so the limit is
    /// judged here under the draft's rules. A function's positions are
    /// `over_limit`'s.
    pub(super) fn judge_constant_limit(&self, node: NodeId, carrying: CheckedType) -> Result<(), CheckStop> {
        if self.declarations.rule_set() != RuleSet::Draft {
            return Ok(());
        }
        let types = Types {
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            constants: &self.checked_constants,
        };
        let set = self
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .carried(carrying, types);
        if matches!(*set, CarriedSet::Within(_)) {
            return Ok(());
        }
        let site = LimitSite::Construct(self.declarations.tree.path(node)?.clone());
        Err(CheckStop::source_issue(self.over_limit_issue(&OverLimit { site, carrying, set })?))
    }

    pub(super) fn over_limit_issue(&self, over: &OverLimit) -> Result<SemanticIssue, CheckStop> {
        let excess = over.excess().ok_or(SemanticCompilerFailure::ObligationContract)?;
        let site = match &over.site {
            LimitSite::Parameter(parameter) => {
                let tree = &self.declarations.tree;
                let node = tree
                    .node_with_path(parameter)
                    .ok_or(SemanticCompilerFailure::ObligationContract)?;
                match tree.first_child_with(node, Production::Type)? {
                    Some(written) => tree.path(written)?,
                    None => parameter,
                }
            }
            LimitSite::Result(node) | LimitSite::Construct(node) => node,
        };
        let count = |count: usize| u64::try_from(count).map_err(|_| SemanticCompilerFailure::CounterOverflow);
        let declaring = self.checked_type_name(CheckedType::Nominal(excess.item.declaring))?;
        let carrying = self.checked_type_name(over.carrying)?;
        Ok(SemanticIssue {
            rule: SemanticRule::Inv2,
            location: self.declarations.node_location(site)?,
            kind: SemanticIssueKind::CarriedInvariantOverLimit {
                mechanical_fix: repairs(excess, &carrying, &declaring),
                carrying,
                declaring,
                type_invariant: self.declarations.node_location(&excess.item.invariant.node)?,
                path: self.path_spelling(over.carrying, &excess.item.path)?,
                steps: count(excess.ways)?,
                allowed_paths: count(excess.allowance())?,
            },
            request: None,
        })
    }

    /// `path` below a value of `ty`, by the names its steps are declared
    /// under: a field's, a payload field's after its variant's, a box's
    /// `inner`, and `[_]` for each subscript.
    fn path_spelling(&self, mut ty: CheckedType, path: &[Step]) -> Result<String, CheckStop> {
        let missing = || CheckStop::from(SemanticCompilerFailure::ObligationContract);
        let mut spelled = String::new();
        // A subscript of a `Segments` selects a segment, and the next an
        // element of it [TYPE-12].
        let mut segment = false;
        for step in path {
            let name = match (step, ty) {
                (Step::Index(_), _) => {
                    spelled.push_str("[_]");
                    segment = matches!(ty, CheckedType::Segments { .. }) && !segment;
                    if !segment {
                        let element = ty.storage_element().ok_or_else(missing)?;
                        ty = self.element_type(element)?;
                    }
                    continue;
                }
                (Step::Field(field), CheckedType::Nominal(nominal)) => match &self.nominal(nominal)?.kind {
                    CheckedNominalKind::Struct { fields } => {
                        let field = fields.get(*field as usize).ok_or_else(missing)?;
                        ty = field.ty;
                        field.name.clone()
                    }
                    CheckedNominalKind::Box { content, .. } => {
                        ty = content.read();
                        "inner".to_owned()
                    }
                    _ => return Err(missing()),
                },
                (Step::Payload { variant, field }, CheckedType::Nominal(nominal)) => {
                    let CheckedNominalKind::Enum { variants } = &self.nominal(nominal)?.kind else {
                        return Err(missing());
                    };
                    let variant = variants
                        .iter()
                        .find(|candidate| candidate.tag == *variant)
                        .ok_or_else(missing)?;
                    let field = variant.fields.get(*field as usize).ok_or_else(missing)?;
                    ty = field.ty;
                    format!("{}.{}", variant.name, field.name)
                }
                _ => return Err(missing()),
            };
            if !spelled.is_empty() {
                spelled.push('.');
            }
            spelled.push_str(&name);
        }
        Ok(spelled)
    }
}

/// The repairs of a type over the limit. An array holds its elements on one
/// path but adds a subscript to it, so it is offered only where the invariant
/// is still carried past that subscript; past two bound variables it would be
/// carried nowhere, with no rejection.
fn repairs(excess: &Excess, carrying: &str, declaring: &str) -> String {
    let mut repairs = vec![format!(
        "pass and return the parts of `{carrying}` as values of their own and form no `{carrying}`, so that no one type holds so many of `{declaring}`"
    )];
    if excess.item.admits_subscript() {
        repairs.push(format!(
            "hold the values of `{declaring}`, or of a type that holds them, in one array in place of repeated fields, since an array's elements are on one path"
        ));
    }
    repairs.push(format!(
        "remove the invariant from `{declaring}` and state its relation in the `requires` and `ensures` clauses of the functions that rely on it"
    ));
    repairs.join("; or ")
}
