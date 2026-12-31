//! [CALL-6] the contract of an interface member, and of a formal at the
//! function supplied for it.

use crate::semantic::check::CheckContext;
use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::FunctionContext;
use std::collections::HashMap;

use crate::Production;
use crate::syntax::NodeId;

use super::super::super::goal::CheckedRequirement;
use super::super::super::kernel::sources::contracts::DeclaredContract;
use super::super::super::model::{BindingId, CheckedCallContract, CheckedFunction, FunctionId};
use super::super::{CheckStop, Checker, FunctionSignature};
use super::supplied::Bound;

/// The id a formal's contract at one actual is formed under, which no
/// function of a unit has.
pub(in crate::semantic::check) const FORMED_APART: FunctionId = FunctionId(u32::MAX);

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn check_formal_contract_formation(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        // A contract an earlier member's formation stopped in is not this one's.
        self.types.take_member_contract(signature);
        let requirements = self.behavior_contracts(check_context, signature)?;
        self.types.keep_member_contract(signature, requirements);
        Ok(())
    }

    pub(super) fn check_behavior_contracts(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
    ) -> Result<CheckedCallContract, CheckStop> {
        // Retain formal source identities for resolution, with the exact
        // implementation types.
        let mut normalized = formal.clone();
        for (left, right) in normalized.parameters.iter_mut().zip(&actual.parameters) {
            left.mode = right.mode;
            left.ty = right.ty;
        }
        for (left, right) in normalized.results.iter_mut().zip(&actual.results) {
            left.mode = right.mode;
            left.ty = right.ty;
        }
        normalized.result = actual.result;
        normalized.result_mode = actual.result_mode;
        normalized.result_list = actual.result_list;
        let (requirements, formed) = self.formed_apart(&normalized, |checker, formal| {
            checker.behavior_contracts(check_context, formal)
        })?;
        let bound = Bound::of(formal, actual)?;
        let kept = match self
            .types
            .bound_contracts
            .get(&bound)
            .and_then(|kept| kept.formal)
        {
            Some(kept) => kept,
            None => self
                .types
                .bound_contract(&normalized, actual, node, formed)?,
        };
        Ok(CheckedCallContract {
            formal: Some(kept),
            requirements,
        })
    }

    /// Runs `form`, which forms clauses of the contract of `signature`, a
    /// formal at one actual, under an id no function of the unit has, and
    /// gives with its result the clauses the relation formation kept: the
    /// table keeps an actual's own clauses alone under the actual's id.
    pub(in crate::semantic::check) fn formed_apart<T>(
        &mut self,
        signature: &FunctionSignature,
        form: impl FnOnce(&mut Self, &FunctionSignature) -> Result<T, CheckStop>,
    ) -> Result<(T, DeclaredContract), CheckStop> {
        let apart = FunctionSignature {
            id: FORMED_APART,
            ..signature.clone()
        };
        // A formation that stopped may have left its clauses.
        self.types.take_member_contract(&apart);
        let formed = form(self, &apart)?;
        Ok((formed, self.types.take_member_contract(&apart)))
    }

    /// Forms the contract block of `signature`, a member of an interface or a
    /// formal at one actual, in the unit's contract table. The answer is the
    /// requirements a bound call records, the written ones and then those of
    /// its parameters' type invariants, as its declaration has them.
    fn behavior_contracts(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<Vec<CheckedRequirement>, CheckStop> {
        let mut check_context = *check_context;
        // [MOD-5] a contract's reads are its declaring module's, wherever it
        // is bound.
        check_context.writing_module = self
            .types
            .declarations
            .resolved
            .declaration(signature.declaration)
            .and_then(crate::DeclarationRecord::module);
        let block = self
            .types
            .declarations
            .tree
            .first_child_with(signature.node, Production::ContractBlock)?;
        let mut requirements = Vec::new();
        if let Some(block) = block {
            let mut bindings = HashMap::new();
            for (ordinal, parameter) in (0..).zip(&signature.parameters) {
                bindings.insert(
                    parameter.declaration,
                    self.types.parameter_local(parameter, BindingId(ordinal))?,
                );
            }
            let context = FunctionContext {
                check_context: &check_context,
                function: signature,
            };
            requirements = self.form_requirements(context, block, &bindings)?;
            let selectors = self.types.postcondition_selectors_from_source(signature)?;
            self.form_postconditions(context, selectors, &bindings)?;
        }
        requirements.extend(self.implicit_type_invariant_requirements(signature)?);
        Ok(requirements)
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// `signature`'s declaration with no parameter, clause or body.
    pub(in crate::semantic::check) fn declared(
        &self,
        signature: &FunctionSignature,
    ) -> Result<CheckedFunction, CheckStop> {
        let module = self
            .resolved
            .declaration(signature.declaration)
            .and_then(crate::DeclarationRecord::module)
            .unwrap_or(crate::ModuleId::BUNDLE_ROOT);
        Ok(CheckedFunction {
            result_nodes: signature
                .results
                .iter()
                .map(|result| Ok(self.tree.path(result.rtype)?.clone()))
                .collect::<Result<_, CheckStop>>()?,
            ..CheckedFunction::declared(
                signature.id,
                signature.declaration,
                module,
                &signature.name,
                signature.result,
            )
        })
    }
}
