//! [INV-2] the rejection of a type that carries a declared invariant on more
//! paths than the limit allows, at a function's position or at a construction
//! a `const` item writes, with the item it names and its repair [DIAG-1,
//! DIAG-5].

use std::sync::PoisonError;

use super::{CheckStop, TypeContext};
use crate::Production;
use crate::semantic::analysis_form::FormStop;
use crate::semantic::kernel::invariant::limit::{CarriedSet, Excess, Owner};
use crate::semantic::kernel::invariant::positions::{LimitSite, OverLimit};
use crate::semantic::kernel::relation::Step;
use crate::semantic::kernel::state::Types;
use crate::semantic::model::{CheckedMode, CheckedNominalKind, CheckedType, FunctionId};
use crate::semantic::{SemanticCompilerFailure, SemanticIssue, SemanticIssueKind, SemanticRule};
use crate::syntax::NodeId;

impl TypeContext<'_> {
    /// [INV-2, REL-3] a construction a `const` initializer writes at `node`
    /// forms a value of `carrying` with no function around it, so the limit is
    /// judged here. A function's positions are
    /// `over_limit`'s.
    pub(super) fn judge_constant_limit(
        &self,
        node: NodeId,
        carrying: CheckedType,
    ) -> Result<(), CheckStop> {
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
        Err(CheckStop::source_issue(self.over_limit_issue(
            &OverLimit {
                site,
                carrying: carrying.into(),
                mode: CheckedMode::Own,
                set,
            },
        )?))
    }

    /// The verdict of a judgment the checker stopped for `stop`: the rejection of a type over the
    /// limit, at the instance of a callee the call that requested it is named with, or the
    /// compiler's failure.
    pub(super) fn form_stop(&self, stop: &FormStop) -> CheckStop {
        let over = match stop {
            FormStop::State(failure) => return (*failure).into(),
            FormStop::OverLimit(over) => over,
        };
        let stop = self
            .over_limit_issue(over)
            .map_or_else(|stop| stop, CheckStop::source_issue);
        match over.site {
            LimitSite::CalleeParameter { callee, .. } | LimitSite::CalleeResult { callee, .. } => {
                self.attribute_to_request(callee, stop)
            }
            LimitSite::Parameter(_) | LimitSite::Result(_) | LimitSite::Construct(_) => stop,
        }
    }

    pub(super) fn over_limit_issue(&self, over: &OverLimit) -> Result<SemanticIssue, CheckStop> {
        let excess = over
            .excess()
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        let missing = SemanticCompilerFailure::ObligationContract;
        let signature = |callee: FunctionId| self.signatures.get(callee.0 as usize).ok_or(missing);
        let tree = &self.declarations.tree;
        let parameter = match &over.site {
            LimitSite::Parameter(parameter) => Some(parameter),
            LimitSite::CalleeParameter { callee, ordinal } => Some(
                &signature(*callee)?
                    .parameters
                    .get(*ordinal as usize)
                    .ok_or(missing)?
                    .node_path,
            ),
            _ => None,
        };
        let site = match (&over.site, parameter) {
            (_, Some(parameter)) => {
                let node = tree
                    .node_with_path(parameter)
                    .ok_or(SemanticCompilerFailure::ObligationContract)?;
                match tree.first_child_with(node, Production::Type)? {
                    Some(written) => tree.path(written)?,
                    None => parameter,
                }
            }
            (LimitSite::CalleeResult { callee, ordinal }, _) => tree.path(
                signature(*callee)?
                    .results
                    .get(*ordinal as usize)
                    .ok_or(missing)?
                    .rtype,
            )?,
            (LimitSite::Result(node) | LimitSite::Construct(node), _) => node,
            (LimitSite::Parameter(_) | LimitSite::CalleeParameter { .. }, None) => {
                return Err(missing.into());
            }
        };
        let count = |count: usize| {
            u64::try_from(count).map_err(|_| SemanticCompilerFailure::CounterOverflow)
        };
        let declaring = self.checked_type_name(CheckedType::Nominal(excess.item.declaring))?;
        let carrying = match over.carrying {
            Owner::Value(ty) => self.checked_type_name(ty)?,
            Owner::Run(element) => {
                let element = self.checked_type_name(element)?;
                match over.mode {
                    CheckedMode::Run => format!("&Run<{element}>"),
                    CheckedMode::Own | CheckedMode::Reference | CheckedMode::Range => {
                        format!("&[{element}]")
                    }
                }
            }
        };
        Ok(SemanticIssue {
            rule: SemanticRule::Inv2,
            location: self.declarations.node_location(site)?,
            kind: SemanticIssueKind::CarriedInvariantOverLimit {
                mechanical_fix: repairs(excess, over.carrying, &carrying, &declaring),
                carrying,
                declaring,
                type_invariant: self
                    .declarations
                    .node_location(&excess.item.invariant.node)?,
                path: self.path_spelling(over.carrying, &excess.item.path)?,
                steps: count(excess.ways)?,
                allowed_paths: count(excess.allowance())?,
            },
            request: None,
            further: Vec::new(),
            unformed: None,
        })
    }

    /// `path` below a value of `owner`, by the names its steps are declared
    /// under: a field's, a payload field's after its variant's, a box's
    /// `inner`, and `[_]` for each subscript.
    fn path_spelling(&self, owner: Owner, path: &[Step]) -> Result<String, CheckStop> {
        let missing = || CheckStop::from(SemanticCompilerFailure::ObligationContract);
        let mut spelled = String::new();
        // A subscript of a `Segments` selects a segment, a run whose subscript
        // selects an element of it [TYPE-12].
        let (mut ty, mut run) = match owner {
            Owner::Value(ty) => (ty, false),
            Owner::Run(element) => (element, true),
        };
        for step in path {
            let name = match (step, ty) {
                (Step::Index(_), _) => {
                    spelled.push_str("[_]");
                    if run {
                        run = false;
                    } else {
                        run = matches!(ty, CheckedType::Segments { .. });
                        let element = ty.storage_element().ok_or_else(missing)?;
                        ty = self.element_type(element)?;
                    }
                    continue;
                }
                (Step::Field(field), CheckedType::Nominal(nominal)) => {
                    match &self.nominal(nominal)?.kind {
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
                    }
                }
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
fn repairs(excess: &Excess, owner: Owner, carrying: &str, declaring: &str) -> String {
    let mut repairs = vec![match owner {
        Owner::Value(_) => format!(
            "pass and return the parts of `{carrying}` as values of their own and form no `{carrying}`, so that no one type holds so many of `{declaring}`"
        ),
        Owner::Run(_) => format!(
            "pass the parts of an element as values of their own in place of `{carrying}`, so that no one parameter holds so many of `{declaring}`"
        ),
    }];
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
