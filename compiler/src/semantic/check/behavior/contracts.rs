//! [CALL-6] the contract of an interface member, and of a formal at the
//! function supplied for it.

use crate::semantic::check::CheckContext;
use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::FunctionContext;
use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::{NodePath, Production, SemanticCompilerFailure};

use super::super::super::goal::{CheckedRequirement, GoalTemplate};
use super::super::super::model::{BindingId, CheckedCallContract, CheckedFunction, FunctionId};
use super::super::super::kernel::sources::contracts::DeclaredContract;
use super::supplied::Bound;
use super::super::{CheckStop, Checker, ControlCounters, FunctionSignature};

#[derive(Eq, PartialEq)]
pub(super) struct InterfaceContracts {
    /// The requirements and postconditions the active formation formed.
    pub(super) requires: Vec<InterfaceRequirement>,
    pub(super) ensures: Vec<InterfaceEnsures>,
}

#[derive(Eq, PartialEq)]
pub(super) struct InterfaceRequirement {
    pub(super) clause: NodePath,
    template: GoalTemplate,
    /// The parameter ordinal a [TYPE-11] requirement is taken over.
    pub(super) subject: Option<u32>,
}

#[derive(Clone, Eq, PartialEq)]
pub(super) struct InterfaceEnsures {
    pub(super) clause: NodePath,
    pub(super) selector: super::super::super::postcondition::CheckedPostconditionSelector,
}

/// The id a formal's contract at one actual is formed under, which no
/// function of a unit has.
pub(in crate::semantic::check) const FORMED_APART: FunctionId = FunctionId(u32::MAX);

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn check_formal_contract_formation(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        self.types.declarations.check_entry_formers(signature)?;
        // A contract an earlier member's formation stopped in is not this one's.
        self.types.take_member_contract(signature);
        let contracts = self.behavior_contracts(check_context, signature)?;
        let requirements = contracts
            .requires
            .iter()
            .map(|requirement| CheckedRequirement {
                template: requirement.template.clone(),
                clause: requirement.clause.clone(),
                subject: requirement.subject,
            })
            .collect();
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
        let (formal_contracts, formed) =
            self.formed_apart(&normalized, |checker, formal| checker.behavior_contracts(check_context, formal))?;
        let kept = if self.keeps_contracts() {
            let bound = Bound::of(formal, actual)?;
            Some(match self.types.bound_contracts.get(&bound).and_then(|kept| kept.formal) {
                Some(kept) => kept,
                None => self.types.bound_contract(&normalized, actual, node, formed, &formal_contracts)?,
            })
        } else {
            None
        };
        Ok(CheckedCallContract {
            formal: kept,
            requirements: formal_contracts
                .requires
                .into_iter()
                .map(|requirement| CheckedRequirement {
                    template: requirement.template,
                    clause: requirement.clause,
                    subject: requirement.subject,
                })
                .collect(),
        })
    }

    /// Runs `form`, which forms clauses of the contract of `signature`, a
    /// formal at one actual, under an id no function of the unit has, and
    /// gives with its result the clauses the relation formation kept: the
    /// table keeps an actual's own clauses alone under the actual's id.
    /// Where the formation keeps no clause, `form` reads `signature` itself,
    /// so what it forms names the formal's own id.
    pub(in crate::semantic::check) fn formed_apart<T>(
        &mut self,
        signature: &FunctionSignature,
        form: impl FnOnce(&mut Self, &FunctionSignature) -> Result<T, CheckStop>,
    ) -> Result<(T, DeclaredContract), CheckStop> {
        if !self.keeps_contracts() {
            return Ok((form(self, signature)?, DeclaredContract::default()));
        }
        let apart = FunctionSignature {
            id: FORMED_APART,
            ..signature.clone()
        };
        // A formation that stopped may have left its clauses.
        self.types.take_member_contract(&apart);
        let formed = form(self, &apart)?;
        Ok((formed, self.types.take_member_contract(&apart)))
    }

    fn behavior_contracts(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<InterfaceContracts, CheckStop> {
        let mut check_context = *check_context;
        // [MOD-5] a contract's reads are its declaring module's, wherever it
        // is bound.
        check_context.writing_module = self
            .types
            .declarations
            .resolved
            .declaration(signature.declaration)
            .and_then(crate::DeclarationRecord::module);
        let check_context = &check_context;
        let Some(block) = self
            .types
            .declarations
            .tree
            .first_child_with(signature.node, Production::ContractBlock)?
        else {
            let mut contracts = InterfaceContracts {
                requires: Vec::new(),
                ensures: Vec::new(),
            };
            self.append_type_invariant_contracts(signature, &mut contracts)?;
            return Ok(contracts);
        };
        let mut bindings = HashMap::new();
        for (ordinal, parameter) in signature.parameters.iter().enumerate() {
            let binding = BindingId(
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            );
            bindings.insert(
                parameter.declaration,
                self.types.parameter_local(parameter, binding)?,
            );
        }
        let mut next_binding =
            u32::try_from(bindings.len()).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
        let mut next_loop = 0;
        let mut names = signature
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect();
        let mut counters = ControlCounters {
            next_binding: &mut next_binding,
            next_loop: &mut next_loop,
            binding_names: &mut names,
        };
        let context = FunctionContext {
            check_context,
            function: signature,
        };
        // The table keeps the contract of a clause only the new formation has.
        let mut moved = Vec::new();
        let checked = self.check_requires(context, block, &mut bindings.clone(), &mut counters, &mut moved)?;
        let requires = checked
            .requirements
            .into_iter()
            .map(|requirement| InterfaceRequirement {
                clause: requirement.clause,
                template: requirement.template,
                subject: requirement.subject,
            })
            .collect();
        let mut ensures = Vec::new();
        let mut ranged = Vec::new();
        let mut selectors = Vec::new();
        for selector in self.types.postcondition_selectors_from_source(signature)? {
            match self.types.declarations.is_range_postcondition(&selector.block)? {
                true => ranged.push(selector),
                false => selectors.push(selector),
            }
        }
        self.check_range_postconditions(context, &ranged, &bindings, &mut moved)?;
        for selector in &selectors {
            let formed =
                self.check_postcondition_clause(context, selector, &mut bindings.clone(), &mut counters, &mut moved)?;
            if formed.is_some() {
                ensures.push(InterfaceEnsures { clause: selector.block.clone(), selector: selector.clone() });
            }
        }
        let mut contracts = InterfaceContracts { requires, ensures };
        self.append_type_invariant_contracts(signature, &mut contracts)?;
        Ok(contracts)
    }

    /// [TYPE-11] a boundary's type invariants after its written clauses: a
    /// `fn_sig` or `fn_decl` requires and promises them exactly as its
    /// declaration does, so a bound call owes and receives them and FN-4
    /// compares them like written clauses.
    fn append_type_invariant_contracts(
        &mut self,
        signature: &FunctionSignature,
        contracts: &mut InterfaceContracts,
    ) -> Result<(), CheckStop> {
        for requirement in self.implicit_type_invariant_requirements(signature)? {
            contracts.requires.push(InterfaceRequirement {
                clause: requirement.clause,
                template: requirement.template,
                places: Vec::new(),
                subject: requirement.subject,
            });
        }
        for (invariant, _, selector) in self.type_invariant_postcondition_selectors(signature)? {
            contracts.ensures.push(InterfaceEnsures { clause: invariant.clause.clone(), selector });
        }
        Ok(())
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// `signature`'s declaration with no parameter, clause or body.
    pub(in crate::semantic::check) fn declared(&self, signature: &FunctionSignature) -> Result<CheckedFunction, CheckStop> {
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
            ..CheckedFunction::declared(signature.id, signature.declaration, module, &signature.name, signature.result)
        })
    }
}

