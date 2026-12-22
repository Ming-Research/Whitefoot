//! Signature-owned reachability of one-shot decision cells [SHARE-3].

use std::collections::HashSet;

use super::super::model::{CheckedNominalKind, CheckedType, FunctionId, NominalId};
use super::super::kernel::property::recording::{self, Question};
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

    /// Reads only the callable boundary, including concrete function-kind
    /// arguments. A nominal/function cycle is visited once; no callee body
    /// supplies authority to wait, overlap, or stabilize a cell observation.
    pub(super) fn decision_cell_boundary(&self, root: FunctionId) -> Result<bool, CheckStop> {
        let mut functions = vec![root];
        let mut seen_functions = HashSet::new();
        let mut seen_types = HashSet::new();
        while let Some(function) = functions.pop() {
            if !seen_functions.insert(function) {
                continue;
            }
            let signature = &self.signatures[function.0 as usize];
            let mut boundary = signature
                .parameters
                .iter()
                .map(|parameter| parameter.ty)
                .collect::<Vec<_>>();
            boundary.extend(signature.results.iter().map(|result| result.ty));
            for argument in signature.substitution.function_arguments() {
                functions.push(self.function_argument_instance(argument)?);
            }
            if recording::active() {
                for &ty in &boundary {
                    let old = self.reaches_decision_cell(ty, &mut HashSet::new())?;
                    self.record_property(Question::OneWordCell, ty, None, old, |r| {
                        r.reaches_one_word_cell(ty)
                    });
                }
            }
            for ty in boundary {
                if self.reaches_decision_cell(ty, &mut seen_types)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// [PAR-1] whether the declared boundary of `root`, its function-kind
    /// arguments' boundaries included, reaches a type whose shared-access
    /// cell is a one-word cell, each type answered by the type property table
    /// [TYPE-12] and visited once, a type it cannot answer counted as reaching
    /// one: the new checker's exclusion, which its permission reads beside
    /// the active one.
    #[cfg(test)]
    pub(super) fn one_word_boundary(&self, root: FunctionId) -> Result<bool, CheckStop> {
        let view = super::property_shadow::PropertyView(self);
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

    /// Whether `ty` reaches a decision cell through fields, payloads, cell
    /// content, object states and elements, each type visited once across
    /// the calls that share `seen`.
    fn reaches_decision_cell(
        &self,
        ty: CheckedType,
        seen: &mut HashSet<CheckedType>,
    ) -> Result<bool, CheckStop> {
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            match ty {
                CheckedType::Nominal(id) => {
                    if self.is_decision_cell(id)? {
                        return Ok(true);
                    }
                    match &self.nominal(id)?.kind {
                        CheckedNominalKind::Struct { fields } => {
                            pending.extend(fields.iter().map(|f| f.ty));
                        }
                        CheckedNominalKind::Enum { variants } => {
                            pending.extend(variants.iter().flat_map(|v| &v.fields).map(|f| f.ty));
                        }
                        CheckedNominalKind::Box { content, .. } => pending.push(content.read()),
                        CheckedNominalKind::Shared { state, .. } => pending.push(*state),
                        CheckedNominalKind::Opaque => {}
                    }
                }
                CheckedType::Array { element, .. }
                | CheckedType::Window { element, .. }
                | CheckedType::Buffer { element }
                | CheckedType::Segments { element }
                | CheckedType::Entries { element } => pending.push(self.element_type(element)?),
                // Symbolic source validation is repeated with concrete types
                // before it publishes an executable call or permission.
                _ => {}
            }
        }
        Ok(false)
    }
}
