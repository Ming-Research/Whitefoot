//! [CALL-6] A contract whose postconditions of one route and requirements are contradictory while
//! the requirements alone are not rejects at its declaration. The checker judges each contract once
//! ([`judge_contract`]): a function's with or without a body, and an interface member's, which is
//! formed before any type's invariants and waits for them. The reads of a member's requirements are
//! judged here too, those of the requirements of a function with no body, and those of a type's
//! invariants, which are owed in the state of a function whose one parameter is their binder
//! [REL-3].

use std::collections::HashMap;
use std::sync::PoisonError;

use super::analysis_inputs::CheckerNames;
use super::{CheckStop, CheckedFunctionInventory, FunctionSignature, TypeContext};
use crate::DeclarationRole;
use crate::semantic::analysis_form::self_call::{ContractInputs, judge_contract, judge_entry};
use crate::semantic::analysis_form::{AnalysisInputs, FormStop, GenericNames, SourceNames};
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::goal::CheckedRequirement;
use crate::semantic::kernel::invariant::positions::LimitSite;
use crate::semantic::kernel::sources::contracts::{ContractTable, DeclaredContract};
use crate::semantic::kernel::sources::contradiction::{
    Contradicted, DeclaredInvariant, Judged, Missing, Route, Unjudged,
};
use crate::semantic::model::{
    BindingId, CheckedFunction, CheckedMode, CheckedNominalKind, CheckedParameter, CheckedType,
    FunctionId, NominalId,
};
use crate::semantic::{
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule, UnsupportedSemanticFeature,
};
use crate::syntax::NodeId;

/// The repair of a contract the checker finds contradictory [DIAG-5].
const REPAIR: &str = "weaken or remove a postcondition, so that the listed ones can hold together where every requirement does; a type's invariant holds of every value of the type";

/// The id an interface member has in the table and the callee rows of its
/// own judgment, which hold nothing else.
const MEMBER: FunctionId = FunctionId(0);

/// The contract of an interface member, until every type's invariants are
/// formed.
pub(super) struct MemberContract {
    signature: FunctionSignature,
    requirements: Vec<CheckedRequirement>,
    /// The formation's clauses.
    contract: DeclaredContract,
}

impl TypeContext<'_> {
    /// Judges the contract of each of `functions` that `judged` marks.
    pub(super) fn judge_contracts(
        &mut self,
        functions: &[CheckedFunctionInventory],
        callees: &[EntailmentCallee],
        contracts: &ContractTable,
        supplied: &[bool],
        judged: impl Fn(usize) -> bool,
    ) -> Result<(), CheckStop> {
        self.contract_runs.clear();
        let mut declared = Vec::new();
        for (index, checked) in functions.iter().enumerate() {
            if judged(index) && !contracts.postconditions(checked.function.id).is_empty() {
                let signature = self
                    .signatures
                    .get(checked.function.id.0 as usize)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                declared.push((index, self.declarations.tree.path(signature.node)?.clone()));
            }
        }
        let supplied =
            |function: FunctionId| supplied.get(function.0 as usize).copied().unwrap_or(false);
        let inputs = ContractInputs {
            callees,
            contracts,
            constants: &self.checked_constants,
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            supplied: &supplied,
        };
        let runs = crate::in_parallel(&declared, |(index, declaration)| {
            judge_contract(&functions[*index].function, declaration, &inputs)
        });
        let mut found = HashMap::with_capacity(declared.len());
        for ((index, _), run) in declared.iter().zip(runs) {
            #[cfg(test)]
            if let Ok(run) = &run {
                questions::note(&functions[*index].function.name, run);
            }
            if let Err(FormStop::State(failure)) = run {
                return Err(failure.into());
            }
            found.insert(functions[*index].function.id, run);
        }
        self.contract_runs = found;
        Ok(())
    }

    /// The rejection the judgment of `function`'s contract gives.
    pub(super) fn contract_rejection(&self, function: &CheckedFunction) -> Result<(), CheckStop> {
        self.of_contract(function, Self::rejection_of)
    }

    /// The stop of `function`'s contract, which is not rejected, where its
    /// judgment is without something.
    pub(super) fn contract_stop(&self, function: &CheckedFunction) -> Result<(), CheckStop> {
        self.of_contract(function, Self::stop_of)
    }

    /// What `read` gives of the judgment of `function`'s contract.
    fn of_contract(
        &self,
        function: &CheckedFunction,
        read: impl Fn(&Self, &FunctionSignature, &Judged) -> Result<(), CheckStop>,
    ) -> Result<(), CheckStop> {
        let Some(run) = self.contract_runs.get(&function.id) else {
            return Ok(());
        };
        let signature = self
            .signatures
            .get(function.id.0 as usize)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        match run {
            Ok(run) => read(self, signature, run),
            // [INV-2] a call of a function whose definition the build
            // supplies is refused where it is written.
            Err(FormStop::OverLimit(over)) if matches!(over.site, LimitSite::Construct(_)) => {
                Ok(())
            }
            Err(stop) => Err(self.form_stop(stop)),
        }
    }

    /// Takes the contract of the interface member `signature`, which the formation kept under the
    /// member's id, out of the unit's table and keeps it for [`Self::judge_member_contracts`].
    pub(super) fn keep_member_contract(
        &mut self,
        signature: &FunctionSignature,
        requirements: Vec<CheckedRequirement>,
    ) {
        let taken = self.take_member_contract(signature);
        if !taken.ensures.is_empty() || !taken.requires.is_empty() {
            self.member_contracts.push(MemberContract {
                signature: signature.clone(),
                requirements,
                contract: taken,
            });
        }
    }

    /// Judges the contract of each interface member, once every type's
    /// invariants are formed.
    pub(super) fn judge_member_contracts(&mut self) -> Result<(), CheckStop> {
        for member in std::mem::take(&mut self.member_contracts) {
            self.judge_member_contract(member)?;
        }
        Ok(())
    }

    fn judge_member_contract(&self, member: MemberContract) -> Result<(), CheckStop> {
        let MemberContract {
            signature,
            requirements,
            contract,
        } = member;
        let signature = &signature;
        let mut contracts = ContractTable::of_declarations([(MEMBER, contract)])
            .beside_invariants_of(
                &self
                    .contracts
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner),
            );
        let member = CheckedFunction {
            id: MEMBER,
            parameters: declared_parameters(signature),
            result_mode: signature.result_mode,
            requirements,
            ..self.declarations.declared(signature)?
        };
        let rows = [row_of(signature)];
        if judged_at_entry(&contracts, MEMBER) {
            contracts.unrecord_requirements(MEMBER);
            self.judge_entry_reads(signature.node, &member, &contracts, &rows)?;
        }
        if contracts.postconditions(MEMBER).is_empty() {
            return Ok(());
        }
        let run = judge_contract(
            &member,
            self.declarations.tree.path(signature.node)?,
            &ContractInputs {
                callees: &rows,
                contracts: &contracts,
                constants: &self.checked_constants,
                nominals: &self.nominals,
                elements: &self.elements,
                derived_consts: &self.derived_consts,
                supplied: &|_: FunctionId| false,
            },
        )
        .map_err(|stop| self.form_stop(&stop))?;
        #[cfg(test)]
        questions::note(&signature.name, &run);
        self.rejection_of(signature, &run)?;
        self.stop_of(signature, &run)
    }

    /// [REL-3, REL-4] Judges, what each requirement of `function`, which has no body, reads, where
    /// the ones written before it hold.
    pub(super) fn judge_declared_reads(&self, function: &CheckedFunction) -> Result<(), CheckStop> {
        let contracts = {
            let unit = self
                .contracts
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if !judged_at_entry(&unit, function.id) {
                return Ok(());
            }
            let mut contracts =
                ContractTable::of_declarations([(MEMBER, unit.declared(function.id))])
                    .beside_invariants_of(&unit);
            contracts.unrecord_requirements(MEMBER);
            contracts
        };
        let signature = self
            .signatures
            .get(function.id.0 as usize)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let member = CheckedFunction {
            id: MEMBER,
            parameters: declared_parameters(signature),
            result_mode: signature.result_mode,
            requirements: function.requirements.clone(),
            ..self.declarations.declared(signature)?
        };
        self.judge_entry_reads(signature.node, &member, &contracts, &[row_of(signature)])
    }

    /// [REL-3, REL-4] Judges, what each active invariant that `nominal`, an instance of the struct
    /// at `declaration`, declares reads, where the ones written before it hold. `invariants` are
    /// their nodes.
    pub(super) fn judge_invariant_reads(
        &self,
        declaration: NodeId,
        invariants: &[NodeId],
        nominal: NominalId,
    ) -> Result<(), CheckStop> {
        let contracts = self
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .invariants_as_requirements(nominal, MEMBER);
        let (Some(contracts), Some(first)) = (contracts, invariants.first()) else {
            return Ok(());
        };
        // Without its fact, a later read could fail for this limit alone.
        if let Some(limited) = contracts
            .requirements(MEMBER)
            .iter()
            .find(|contract| contract.formed.is_err())
        {
            let node = self
                .declarations
                .tree
                .node_with_path(&limited.node)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            return self
                .declarations
                .unsupported(UnsupportedSemanticFeature::UnjudgedClause, node);
        }
        let binder = self
            .declarations
            .declaration_at(*first, DeclarationRole::InvariantBinder)?;
        let ty = CheckedType::Nominal(nominal);
        let holder = CheckedFunction {
            parameters: vec![CheckedParameter {
                name: binder.spelling().to_owned(),
                declaration: binder.id(),
                node_path: self.declarations.tree.path(*first)?.clone(),
                binding: BindingId(0),
                mode: CheckedMode::Own,
                ty,
                range_element: None,
            }],
            ..CheckedFunction::declared(
                MEMBER,
                binder.id(),
                binder.module().unwrap_or(crate::ModuleId::BUNDLE_ROOT),
                &self.checked_type_name(ty)?,
                CheckedType::Unit,
            )
        };
        let row = EntailmentCallee::from_signature(
            std::iter::once((binder.id(), CheckedMode::Own, ty)),
            &[],
            None,
        );
        self.judge_entry_reads(declaration, &holder, &contracts, &[row])
    }

    /// [REL-3, REL-4] Judges what each requirement `contracts` gives `member`,
    /// declared at `declaration`, reads, where the ones written before it
    /// hold.
    fn judge_entry_reads(
        &self,
        declaration: NodeId,
        member: &CheckedFunction,
        contracts: &ContractTable,
        callees: &[EntailmentCallee],
    ) -> Result<(), CheckStop> {
        let names = CheckerNames::new(self, &[], &[]);
        let node = |path: &crate::NodePath| names.node(path);
        #[cfg(test)]
        let location = |path: &crate::NodePath| names.tree.source_line(path).ok();
        let taken = |_: FunctionId| names.taken_by(member);
        let function = |_: FunctionId| Some(member.name.clone());
        let module = |id: crate::ModuleId| names.module(id);
        let generics: GenericNames = self.generic_names();
        let inputs = AnalysisInputs {
            callees,
            contracts,
            constants: &self.checked_constants,
            #[cfg(test)]
            cancel_state: None,
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            names: SourceNames {
                node: &node,
                #[cfg(test)]
                location: &location,
                taken: &taken,
                function: &function,
                module: &module,
                supplied: &|_: FunctionId| false,
                judged_at_template: &|_: FunctionId| false,
                generics: &generics,
            },
        };
        let entry = judge_entry(member, self.declarations.tree.path(declaration)?, &inputs)
            .map_err(|stop| self.form_stop(&stop))?;
        self.entry_verdict(declaration, member, contracts.entry_place(), &entry)
    }

    /// Takes the contract kept under the interface member `signature`'s id out
    /// of the unit's table: every member has the same id.
    pub(super) fn take_member_contract(&self, signature: &FunctionSignature) -> DeclaredContract {
        self.contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take_declaration(signature.id)
    }

    /// [CALL-6] The stop of a contract whose judgment is without a clause, or
    /// without a fact the derivation does not express: a contradiction may
    /// stand on it, or the requirements alone may be contradictory with it.
    fn stop_of(&self, signature: &FunctionSignature, judged: &Judged) -> Result<(), CheckStop> {
        let missing = judged
            .contradicted
            .as_ref()
            .and_then(|contradicted| contradicted.missing.as_ref());
        let clause = match (missing, &judged.unjudged) {
            (Some(Missing::Written(clause)), _) | (None, Some(Unjudged::Clause(clause))) => {
                Some(clause)
            }
            (Some(Missing::OfType), _) | (None, Some(Unjudged::State)) => None,
            (None, None) => return Ok(()),
        };
        let node = match clause {
            Some(clause) => self
                .declarations
                .tree
                .node_with_path(clause)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?,
            None => signature.node,
        };
        self.declarations
            .unsupported(UnsupportedSemanticFeature::ContractConsistency, node)
    }

    /// [CALL-6] The rejection of a contract found contradictory whatever its
    /// judgment is without.
    fn rejection_of(
        &self,
        signature: &FunctionSignature,
        judged: &Judged,
    ) -> Result<(), CheckStop> {
        let Some(contradicted) = judged
            .contradicted
            .as_ref()
            .filter(|contradicted| contradicted.missing.is_none())
        else {
            return Ok(());
        };
        self.declarations.issue_node(
            SemanticRule::Call6,
            signature.node,
            SemanticIssueKind::ContradictoryPublishedRelations {
                relations: self.contradicted_clauses(contradicted)?,
                route: contradicted
                    .route
                    .map(|route| self.route_text(signature, route))
                    .transpose()?,
                mechanical_fix: REPAIR,
            },
        )
    }

    /// The route's postconditions: the written ones as written, then each
    /// type invariant by its type and name.
    fn contradicted_clauses(&self, contradicted: &Contradicted) -> Result<Vec<String>, CheckStop> {
        let mut clauses = contradicted
            .clauses
            .iter()
            .map(|clause| self.declarations.postcondition_clause_text(clause))
            .collect::<Result<Vec<_>, _>>()?;
        let contracts = self
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        for DeclaredInvariant {
            nominal,
            node,
            spelling,
        } in &contradicted.invariants
        {
            let named = contracts
                .declared_name(node)
                .ok_or(SemanticCompilerFailure::ObligationContract)?;
            let declaring = self.checked_type_name(CheckedType::Nominal(*nominal))?;
            clauses.push(format!(
                "invariant {} of {declaring}: {spelling}",
                named.name
            ));
        }
        Ok(clauses)
    }

    /// The variant a route selects, with the result's position where the
    /// declaration has several.
    fn route_text(&self, signature: &FunctionSignature, route: Route) -> Result<String, CheckStop> {
        let invalid = SemanticCompilerFailure::InvalidResolution;
        let result = signature
            .results
            .get(route.ordinal as usize)
            .ok_or(invalid)?;
        let CheckedType::Nominal(nominal) = result.ty else {
            return Err(invalid.into());
        };
        let variant = match self
            .nominals
            .get(nominal.0 as usize)
            .map(|nominal| &nominal.kind)
        {
            Some(CheckedNominalKind::Enum { variants }) => variants
                .iter()
                .find(|variant| variant.tag == route.tag)
                .ok_or(invalid)?,
            _ => return Err(invalid.into()),
        };
        Ok(if signature.results.len() == 1 {
            variant.name.clone()
        } else {
            format!("{} of result {}", variant.name, route.ordinal + 1)
        })
    }
}

/// Whether a requirement of `function` reads what is owed where it starts to
/// hold, or has no relation, so that a later one's reads have no judgment.
fn judged_at_entry(contracts: &ContractTable, function: FunctionId) -> bool {
    contracts
        .requirements(function)
        .iter()
        .any(|contract| contract.owes_reads() || contract.formed.is_err())
}

/// The callee row of `signature` in the judgment of its declaration alone.
fn row_of(signature: &FunctionSignature) -> EntailmentCallee {
    EntailmentCallee::from_signature(
        signature
            .parameters
            .iter()
            .map(|parameter| (parameter.declaration, parameter.mode, parameter.ty)),
        &signature.declared_effects.writes,
        None,
    )
    .with_reads(&signature.declared_effects.reads)
}

/// The parameters of `signature`, a declaration judged with no body of its
/// own, bound in order.
pub(super) fn declared_parameters(signature: &FunctionSignature) -> Vec<CheckedParameter> {
    signature
        .parameters
        .iter()
        .zip(0..)
        .map(|(parameter, ordinal)| CheckedParameter {
            name: parameter.name.clone(),
            declaration: parameter.declaration,
            node_path: parameter.node_path.clone(),
            binding: BindingId(ordinal),
            mode: parameter.mode,
            ty: parameter.ty,
            range_element: None,
        })
        .collect()
}

/// How often the judgment of each contract asked whether a state is
/// contradictory, kept for a test.
#[cfg(test)]
pub(crate) mod questions {
    use std::cell::RefCell;

    use crate::semantic::kernel::sources::contradiction::Judged;

    thread_local! {
        static ASKED: RefCell<Option<Vec<(String, usize)>>> = const { RefCell::new(None) };
    }

    /// `run`'s result, with the count of each contract judged on this thread
    /// while it ran, by the declaration's name.
    pub(crate) fn asked<T>(run: impl FnOnce() -> T) -> (T, Vec<(String, usize)>) {
        ASKED.with(|asked| *asked.borrow_mut() = Some(Vec::new()));
        let result = run();
        (
            result,
            ASKED
                .with(|asked| asked.borrow_mut().take())
                .unwrap_or_default(),
        )
    }

    pub(super) fn note(name: &str, run: &Judged) {
        let count = run.asked;
        ASKED.with(|asked| {
            if let Some(asked) = asked.borrow_mut().as_mut() {
                asked.push((name.to_owned(), count));
            }
        });
    }
}
