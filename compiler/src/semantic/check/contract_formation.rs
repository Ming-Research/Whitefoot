//! Forms the clauses a function's contract block writes [REL-3, REL-5].

use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::{DeclarationId, Production, SemanticCompilerFailure};

use super::super::goal::CheckedRequirement;
use super::super::kernel::relation::Site;
use super::super::postcondition::CheckedPostconditionSelector;
use super::relation_formation::{Relation, RelationSite};
use super::{CheckContext, CheckStop, Checker, FunctionContext, LocalBinding};

impl Checker<'_, '_> {
    /// Judges each definition of the contract block `block` and forms each of
    /// its requirements, all in source order. The answer is the requirements
    /// whose reads have obligation records.
    pub(super) fn form_requirements(
        &mut self,
        context: FunctionContext<'_, '_>,
        block: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Vec<CheckedRequirement>, CheckStop> {
        for definition in self
            .types
            .declarations
            .tree
            .children_with(block, Production::ContractDefine)?
        {
            let expression = self.types.declarations.tree.definition(definition)?;
            self.judge_definition(context, expression, bindings)?;
        }
        let site = RelationSite {
            site: Site::Requires,
            check_context: context.check_context,
            function: Some(context.function),
            bindings: Some(bindings),
            iterations: None,
            binder: None,
        };
        let mut requirements = Vec::new();
        for clause in self
            .types
            .declarations
            .tree
            .children_with(block, Production::RequiresClause)?
        {
            let relation = self.written_relation(clause)?;
            if self.form_relation(site, relation, None)? == (Relation::Stated { recorded: true }) {
                let clause = self.types.declarations.tree.path(clause)?.clone();
                requirements.push(CheckedRequirement {
                    clause,
                    subject: None,
                });
            }
        }
        Ok(requirements)
    }

    /// Forms the postcondition of each selector, in the context its route
    /// gives its result names. The answer is the selectors of those whose
    /// reads have obligation records.
    pub(super) fn form_postconditions(
        &mut self,
        context: FunctionContext<'_, '_>,
        selectors: Vec<CheckedPostconditionSelector>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Vec<CheckedPostconditionSelector>, CheckStop> {
        let mut recorded = Vec::with_capacity(selectors.len());
        for selector in selectors {
            let records = self.types.declarations.resolved.postconditions();
            let index = records
                .iter()
                .position(|record| record.block == selector.block)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let datums = self.types.postcondition_result_datums(
                &records[index],
                context.function,
                &selector,
            )?;
            let check_context = CheckContext {
                active_postcondition: Some(index),
                active_result_datums: &datums,
                ..*context.check_context
            };
            let clause = self
                .types
                .declarations
                .tree
                .node_with_path(&selector.block)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let site = RelationSite {
                site: Site::Ensures,
                check_context: &check_context,
                function: Some(context.function),
                bindings: Some(bindings),
                iterations: None,
                binder: None,
            };
            let relation = self.written_relation(clause)?;
            if self.form_relation(site, relation, Some(&selector))?
                == (Relation::Stated { recorded: true })
            {
                recorded.push(selector);
            }
        }
        Ok(recorded)
    }

    /// The node of the range clause or the relation `clause` writes.
    fn written_relation(&self, clause: NodeId) -> Result<NodeId, CheckStop> {
        let tree = &self.types.declarations.tree;
        match tree.first_child_with(clause, Production::RangeClause)? {
            Some(range) => Ok(range),
            None => Ok(tree
                .relation(clause)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?),
        }
    }
}
