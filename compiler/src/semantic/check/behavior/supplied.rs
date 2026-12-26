//! [FN-4, REL-6] A function supplied for a formal meets the formal's contract
//! where one call of it does: the new checker judges the body that takes the
//! formal's parameters, calls the supplied function on them and returns its
//! result ([`crate::semantic::analysis_form::self_call::judge_supplied`]).
//! The formal's requirements hold where that body is entered, each
//! requirement of the supplied function is owed at the call, and each
//! postcondition of the formal is owed at the exit, where the supplied
//! function's postconditions hold and every place its row does not write has
//! its entry value.
//!
//! No pair of the call's effects is compared here: each call through the
//! formal compares every path the formal names [EFF-5], which cover those the
//! supplied function's contract reads [FN-4]. What the formal's own clauses
//! read is judged at the formal's declaration.
//!
//! The active rules judge the binding by [`super::contracts`] instead.

use std::sync::PoisonError;

use super::contracts::InterfaceContracts;
use crate::RuleSet;
use crate::semantic::analysis_form::self_call::judge_supplied;
use crate::semantic::analysis_form::{AnalysisInputs, SourceNames, Taken};
use crate::semantic::check::contradictory_contracts::declared_parameters;
use crate::semantic::check::generics::{GenericParameterKey, GenericSubstitution};
use crate::semantic::check::schedule::CheckerNames;
use crate::semantic::check::{CheckStop, FunctionSignature, TypeContext, repairs};
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::sources::Sources;
use crate::semantic::kernel::sources::contracts::{ContractTable, DeclaredContract, FormalContractId};
use crate::semantic::kernel::sources::obligations::DraftKind;
use crate::semantic::model::{CheckedFunction, FunctionId};
use crate::semantic::{
    RelationPlace, SemanticCompilerFailure, SemanticIssueKind, SemanticRule, UnsupportedSemanticFeature,
};
use crate::syntax::NodeId;

/// The id the supplied function has in the table and the callee rows of its
/// judgment, which hold it and the formal alone.
const SUPPLIED: FunctionId = FunctionId(0);

/// The formal's id there.
const DECLARED: FunctionId = FunctionId(1);

/// A formal's instance and the function supplied for it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(in crate::semantic::check) struct Bound {
    formal: GenericParameterKey,
    substitution: GenericSubstitution,
    supplied: FunctionId,
}

impl TypeContext<'_> {
    /// The contract of `formal` at the function `actual` supplied for it in
    /// the unit's table, whose clauses are `formed`. Under the draft's rules `actual` is judged to meet it
    /// first, and a failure is rejected at `node`, the binding entry or the
    /// written argument. `written` are the formal's clauses as the active
    /// formation has them.
    pub(super) fn bound_contract(
        &mut self,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
        node: NodeId,
        formed: DeclaredContract,
        written: &InterfaceContracts,
    ) -> Result<FormalContractId, CheckStop> {
        let bound = Bound {
            formal: formal.formal_parameter.ok_or(SemanticCompilerFailure::InvalidResolution)?,
            substitution: formal.substitution.clone(),
            supplied: actual.id,
        };
        if let Some(id) = self.bound_contracts.get(&bound) {
            return Ok(*id);
        }
        if self.declarations.rule_set() == RuleSet::Draft {
            if !holds(&formed, written) {
                return self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedBinding, node);
            }
            self.judge_binding(formal, actual, node, formed.clone())?;
        }
        let id = self
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .add_formal(formed)
            .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        self.bound_contracts.insert(bound, id);
        Ok(id)
    }

    fn judge_binding(
        &self,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
        node: NodeId,
        contract: DeclaredContract,
    ) -> Result<(), CheckStop> {
        let contracts = {
            let unit = self.contracts.lock().unwrap_or_else(PoisonError::into_inner);
            ContractTable::of_declarations([
                (SUPPLIED, unrecorded(unit.declared(actual.id))),
                (DECLARED, unrecorded(contract)),
            ])
            .beside_invariants_of(&unit)
        };
        let callees = [self.callee_of(actual)?, self.callee_of(formal)?];
        let declared = CheckedFunction {
            id: DECLARED,
            parameters: declared_parameters(formal),
            result_mode: formal.result_mode,
            ..self.declarations.declared(formal)
        };
        let names = CheckerNames::new(self, &[], &[]);
        // An argument of the call is the parameter it passes on.
        let node_text = |path: &crate::NodePath| {
            declared
                .parameters
                .iter()
                .find(|parameter| parameter.node_path == *path)
                .map(|parameter| parameter.name.clone())
                .or_else(|| names.node(path))
        };
        #[cfg(test)]
        let location = |path: &crate::NodePath| self.declarations.tree.source_line(path).ok();
        let function = |id: FunctionId| Some(if id == SUPPLIED { actual.name.clone() } else { formal.name.clone() });
        let module = |id: crate::ModuleId| names.module(id);
        let const_generics = self.const_generic_names();
        let inputs = AnalysisInputs {
            callees: &callees,
            contracts: &contracts,
            rule_set: RuleSet::Draft,
            constants: &self.checked_constants,
            #[cfg(test)]
            cancel_state: None,
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            names: SourceNames {
                node: &node_text,
                #[cfg(test)]
                location: &location,
                taken: &|_: FunctionId| Taken::default(),
                function: &function,
                module: &module,
                supplied: &|_: FunctionId| false,
                judged_at_template: &|_: FunctionId| false,
                const_generics: &const_generics,
            },
        };
        let sources = judge_supplied(&declared, SUPPLIED, self.declarations.tree.path(node)?, &inputs)?;
        #[cfg(test)]
        judged::note(&formal.name, &actual.name);
        match sources {
            Some(sources) => self.binding_verdict(node, formal, actual, &sources),
            None => self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedBinding, node),
        }
    }

    fn callee_of(&self, signature: &FunctionSignature) -> Result<EntailmentCallee, CheckStop> {
        Ok(EntailmentCallee::of_signature(
            signature
                .parameters
                .iter()
                .map(|parameter| (parameter.declaration, parameter.mode, parameter.ty)),
            &signature.declared_effects.writes,
            None,
            &signature.name,
            || self.declarations.tree.is_prelude_node(signature.node),
        )?
        .with_reads(&signature.declared_effects.reads))
    }

    /// The first goal the walk did not prove, a requirement of `actual`
    /// before a postcondition of `formal`, is rejected; one it could not form,
    /// or a fact it could not, leaves no verdict to give.
    fn binding_verdict(
        &self,
        node: NodeId,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
        sources: &Sources,
    ) -> Result<(), CheckStop> {
        let failed = sources
            .draft_only
            .iter()
            .chain(&sources.unrecorded)
            .filter(|drafted| drafted.answer.outcome != Outcome::Proved)
            // The formal's own reads are judged at its declaration, and the
            // supplied function's at its own, where its requirements written
            // before hold, each of which is owed here.
            .filter(|drafted| {
                !matches!(
                    drafted.kind,
                    DraftKind::MovedRequirementReads | DraftKind::RangeEndpoints | DraftKind::RequirementReads
                )
            })
            .min_by_key(|drafted| drafted.answer.order);
        let unjudged = || self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedBinding, node);
        if !sources.unformed.is_empty() {
            return unjudged();
        }
        let Some(failed) = failed else {
            return Ok(());
        };
        let place = match failed.kind {
            DraftKind::MovedRequirement | DraftKind::RangeRequirement => RelationPlace::Requirement,
            DraftKind::MovedPostcondition | DraftKind::MovedPostconditionReads | DraftKind::RangePostcondition => {
                RelationPlace::Postcondition
            }
            _ => return unjudged(),
        };
        let missing = SemanticCompilerFailure::ObligationContract;
        let by = failed.owed.as_ref().ok_or(missing)?;
        let payload = failed.answer.payload.as_ref().ok_or(missing)?;
        let clause = match place {
            RelationPlace::Requirement => self.requires_clause(&by.clause)?,
            _ => by.clause.clone(),
        };
        let written = self.declarations.quoted(&clause);
        let instance = payload.obligation.clone();
        let mechanical_fix = match failed.kind {
            DraftKind::MovedPostconditionReads => repairs::unbounded_bound_read(&instance, &formal.name, &written),
            _ if place == RelationPlace::Requirement => {
                repairs::unmet_supplied_requirement(&instance, &formal.name, &actual.name, &written)
            }
            _ => repairs::unmet_formal_promise(&instance, &formal.name, &actual.name, &written),
        };
        self.declarations.issue_node(
            SemanticRule::Rel6,
            node,
            SemanticIssueKind::UndischargedRelation {
                place,
                clause: self.declarations.node_location(&clause)?,
                atom: payload.first_not_derived.clone().unwrap_or_else(|| instance.clone()),
                instance,
                disposition: crate::semantic::check::draft_acceptance::derived(payload),
                mechanical_fix,
            },
        )
    }
}

/// `contract` with each clause as one without a record: the judged body has
/// none, so the walk owes and gives every clause itself.
fn unrecorded(mut contract: DeclaredContract) -> DeclaredContract {
    for clause in contract.requires.iter_mut().chain(&mut contract.ensures) {
        clause.moved = !clause.range;
    }
    contract
}

/// Whether `formed` has each clause of `written` but those a type gives, which
/// the walk reads from the types: one missing would be compared by nothing.
fn holds(formed: &DeclaredContract, written: &InterfaceContracts) -> bool {
    written.requires.iter().filter(|requirement| requirement.subject.is_none()).all(|requirement| {
        formed
            .requires
            .iter()
            .any(|contract| contract.node.components().starts_with(requirement.clause.components()))
    }) && written
        .ensures
        .iter()
        .filter(|ensures| !ensures.selector.generated)
        .all(|ensures| formed.ensures.iter().any(|contract| contract.node == ensures.clause))
}

/// The bindings judged, kept for a test that counts them.
#[cfg(test)]
pub(crate) mod judged {
    use std::cell::RefCell;

    thread_local! {
        static JUDGED: RefCell<Option<Vec<(String, String)>>> = const { RefCell::new(None) };
    }

    /// `run`'s result, with the formal's and the supplied function's name of
    /// each binding judged on this thread while it ran.
    pub(crate) fn bindings<T>(run: impl FnOnce() -> T) -> (T, Vec<(String, String)>) {
        JUDGED.with(|judged| *judged.borrow_mut() = Some(Vec::new()));
        let result = run();
        (result, JUDGED.with(|judged| judged.borrow_mut().take()).unwrap_or_default())
    }

    pub(super) fn note(formal: &str, supplied: &str) {
        JUDGED.with(|judged| {
            if let Some(judged) = judged.borrow_mut().as_mut() {
                judged.push((formal.to_owned(), supplied.to_owned()));
            }
        });
    }
}
