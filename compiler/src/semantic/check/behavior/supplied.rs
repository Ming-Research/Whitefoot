//! [FN-4, REL-6] A function supplied for a formal meets the formal's contract
//! where one call of it does: the new checker judges the body that takes the
//! formal's parameters, calls the supplied function on them and returns its
//! result ([`crate::semantic::analysis_form::self_call::judge_supplied`]).
//! The formal's requirements hold where that body is entered, each
//! requirement of the supplied function is owed at the call, and each
//! postcondition of the formal is owed at the exit, where the supplied
//! function's postconditions hold and every place its row does not write has
//! its entry value, each after the bounds of the subscripts it reads.
//!
//! No pair of the call's effects is compared here: each call through the
//! formal compares every path the formal names [EFF-5], which cover those the
//! supplied function's contract reads [FN-4]. What the formal's requirements
//! read is judged at the formal's declaration, which has their entry state and
//! no exit.
//!
//! The active rules judge the binding by [`super::contracts`] instead.

use std::sync::PoisonError;

use super::contracts::InterfaceContracts;
use crate::diagnostic_repairs::DESCRIBED_OPEN;
use crate::{NodePath, RuleSet};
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

impl Bound {
    pub(super) fn of(formal: &FunctionSignature, supplied: &FunctionSignature) -> Result<Self, CheckStop> {
        Ok(Self {
            formal: formal.formal_parameter.ok_or(SemanticCompilerFailure::InvalidResolution)?,
            substitution: formal.substitution.clone(),
            supplied: supplied.id,
        })
    }
}

impl TypeContext<'_> {
    /// Keeps `formed`, the contract of `formal` at the function `actual`
    /// supplied for it, in the unit's table. Under the draft's rules `actual`
    /// is judged to meet it first, and a failure is rejected at `node`, the
    /// binding entry or the written argument. `written` are the formal's
    /// clauses as the active formation has them.
    pub(super) fn bound_contract(
        &self,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
        node: NodeId,
        formed: DeclaredContract,
        written: &InterfaceContracts,
    ) -> Result<FormalContractId, CheckStop> {
        // A symbolic template's own parameter stands for whatever is supplied
        // for it, and each binding judges that.
        let itself = actual.formal_parameter == formal.formal_parameter && actual.substitution == formal.substitution;
        if self.declarations.rule_set() == RuleSet::Draft && !itself {
            if !holds(&formed, written, self.declarations.tree.path(formal.node)?) {
                return self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedBinding, node);
            }
            self.judge_binding(formal, actual, node, formed.clone())?;
        }
        self.contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .add_formal(formed)
            .ok_or_else(|| SemanticCompilerFailure::CounterOverflow.into())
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
        let supplied = self.supplied_definition(actual)?;
        let declared = CheckedFunction {
            id: DECLARED,
            parameters: declared_parameters(formal),
            result_mode: formal.result_mode,
            ..self.declarations.declared(formal)?
        };
        let names = CheckerNames::new(self, &[], &[]);
        // An argument of the call is the parameter it passes on.
        let node_text = |path: &NodePath| {
            declared
                .parameters
                .iter()
                .find(|parameter| parameter.node_path == *path)
                .map(|parameter| parameter.name.clone())
                .or_else(|| names.node(path))
        };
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
                location: &|_: &NodePath| None,
                taken: &|_: FunctionId| Taken::default(),
                function: &function,
                module: &module,
                supplied: &|id: FunctionId| supplied && id == SUPPLIED,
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
            // What a requirement reads is judged at its declaration, the
            // formal's or the supplied function's, where the requirements
            // written before it hold, each of which is owed here.
            .filter(|drafted| !matches!(drafted.kind, DraftKind::MovedRequirementReads | DraftKind::RangeEndpoints))
            .min_by_key(|drafted| drafted.answer.order);
        let unjudged = || self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedBinding, node);
        if !sources.unformed.is_empty() {
            return unjudged();
        }
        let Some(failed) = failed else {
            return Ok(());
        };
        let missing = SemanticCompilerFailure::ObligationContract;
        let by = failed.owed.as_ref().ok_or(missing)?;
        let payload = failed.answer.payload.as_ref().ok_or(missing)?;
        // The relation as the clause writes it, where the judged body's own
        // words for a value would name what neither contract does.
        let named = |text: &str, clause: &NodePath| {
            if text.contains(DESCRIBED_OPEN) {
                self.stated(clause)
            } else {
                text.to_owned()
            }
        };
        let (place, clause, instance, mechanical_fix) = match failed.kind {
            DraftKind::MovedRequirement | DraftKind::RangeRequirement => {
                let clause = self.requires_clause(&by.clause)?;
                let instance = named(&payload.obligation, &clause);
                let repair = repairs::unmet_supplied_requirement(
                    (instance == payload.obligation).then_some(instance.as_str()),
                    &formal.name,
                    &actual.name,
                    &self.declarations.quoted(&clause),
                );
                (RelationPlace::Requirement, clause, instance, repair)
            }
            // A read in the clause's ranges is owed before what it concludes.
            DraftKind::RangePostcondition if let Some(read) = &payload.range_read => (
                RelationPlace::Postcondition,
                by.clause.clone(),
                read.bound.clone(),
                if read.of_binder {
                    repairs::unbounded_range_read(&read.bound, &formal.name, &actual.name, &self.declarations.quoted(&by.clause))
                } else {
                    repairs::unbounded_bound_read(&read.bound, &formal.name, &actual.name, &self.declarations.quoted(&by.clause))
                },
            ),
            DraftKind::MovedPostcondition | DraftKind::RangePostcondition => (
                RelationPlace::Postcondition,
                by.clause.clone(),
                self.stated(&by.clause),
                repairs::unmet_formal_promise(&formal.name, &actual.name, &self.declarations.quoted(&by.clause)),
            ),
            DraftKind::MovedPostconditionReads => (
                RelationPlace::Postcondition,
                by.clause.clone(),
                payload.obligation.clone(),
                repairs::unbounded_bound_read(
                    &payload.obligation,
                    &formal.name,
                    &actual.name,
                    &self.declarations.quoted(&by.clause),
                ),
            ),
            // The body owes a carried invariant as any call and exit do; each
            // function gives those of what it hands back and writes [CALL-6].
            _ => return unjudged(),
        };
        let atom = match &payload.first_not_derived {
            Some(atom) if !atom.contains(DESCRIBED_OPEN) => atom.clone(),
            _ => instance.clone(),
        };
        self.declarations.issue_node(
            SemanticRule::Rel6,
            node,
            SemanticIssueKind::UndischargedRelation {
                place,
                clause: self.declarations.node_location(&clause)?,
                atom,
                instance,
                disposition: crate::semantic::check::draft_acceptance::derived(payload),
                mechanical_fix,
            },
        )
    }

    /// The relation the `requires` or `ensures` clause at `clause` states, as
    /// written, without its keyword and its route.
    fn stated(&self, clause: &NodePath) -> String {
        let text = self.declarations.tree.path_spelling(clause).unwrap_or_default();
        let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let text = text.strip_prefix("requires ").or_else(|| text.strip_prefix("ensures ")).unwrap_or(&text);
        let text = text.strip_suffix(';').unwrap_or(text);
        // A route ends at the first `:` outside its pattern's parentheses.
        let route = text.strip_prefix("when ").and_then(|routed| {
            let mut depth = 0_u32;
            routed.char_indices().find_map(|(at, character)| match character {
                '(' => {
                    depth += 1;
                    None
                }
                ')' => {
                    depth = depth.saturating_sub(1);
                    None
                }
                ':' if depth == 0 => Some(&routed[at + 1..]),
                _ => None,
            })
        });
        route.unwrap_or(text).trim().to_owned()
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

/// Whether `formed` has each clause of `written` the contract below `formal`
/// writes: one missing would be compared by nothing. A clause only the new
/// formation has is taken from there. The walk reads those a
/// type gives from the types.
fn holds(formed: &DeclaredContract, written: &InterfaceContracts, formal: &NodePath) -> bool {
    let states = |clause: &NodePath| clause.components().starts_with(formal.components());
    written.requires.iter().filter(|requirement| states(&requirement.clause)).all(|requirement| {
        formed
            .requires
            .iter()
            .any(|contract| contract.node.components().starts_with(requirement.clause.components()))
    }) && written
        .ensures
        .iter()
        .filter(|ensures| states(&ensures.clause))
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
