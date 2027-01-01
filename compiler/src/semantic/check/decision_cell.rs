//! Signature-owned reachability of one-shot decision cells [SHARE-3].

use std::collections::HashSet;

use super::super::model::{FunctionId, NominalId};
use super::{CheckStop, TypeContext};

impl TypeContext<'_> {
    pub(super) fn is_decision_cell(&self, id: NominalId) -> Result<bool, CheckStop> {
        let Some((template, _)) = self
            .source_nominal_instances
            .get(id.0 as usize)
            .and_then(Option::as_ref)
        else {
            return Ok(false);
        };
        let template = &self.nominal_templates[*template];
        Ok(template.name == "DecisionCell"
            && self
                .declarations
                .is_prelude_opaque_declaration(template.node)?)
    }

    /// [PAR-1] whether the declared boundary of `root`, its function-kind arguments' boundaries
    /// included, reaches a type whose shared-access cell is a one-word cell, each type answered by
    /// the type property table [TYPE-12] and visited once, a type it cannot answer counted as
    /// reaching one: the exclusion the checker's permission reads.
    pub(super) fn one_word_boundary(&self, root: FunctionId) -> Result<bool, CheckStop> {
        let view = super::property_view::PropertyView(self);
        let resolver = super::super::kernel::property::Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        };
        let mut functions = vec![root];
        let mut seen_functions = HashSet::new();
        let mut seen_types = HashSet::new();
        while let Some(function) = functions.pop() {
            if !seen_functions.insert(function) {
                continue;
            }
            let signature = &self.signatures[function.0 as usize];
            for argument in signature.substitution.function_arguments() {
                functions.push(self.function_argument_instance(argument)?);
            }
            let boundary = signature
                .parameters
                .iter()
                .map(|parameter| parameter.ty)
                .chain(signature.results.iter().map(|result| result.ty));
            for ty in boundary {
                // A type the table cannot answer reaches one: an unresolved
                // boundary excludes the member, never grants it by omission.
                if seen_types.insert(ty) && resolver.reaches_one_word_cell(ty) != Some(false) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}
