//! The body by which the checker judges a declaration's contract, whether or not the declaration
//! has one of its own: one call on its own parameters, whose result it returns. The call is of the
//! declaration itself where the question is whether its contract is contradictory [CALL-6], and of
//! the supplied function where a function parameter's contract is judged at a binding [REL-6]. And
//! the empty body by which it judges a goal over a constant's value. A type over the limit on
//! carried invariants at a position of that body stops the judgment, as it does a function's
//! [INV-2].

use std::sync::Arc;

use super::super::SemanticCompilerFailure;
use super::super::calls::EntailmentCallee;
use super::super::kernel::derive::Shortcuts;
use super::super::kernel::sources::contracts::ContractTable;
use super::super::kernel::sources::contradiction::{self, Judged};
use super::super::kernel::sources::{self, Sources};
use super::super::model::{
    CheckedConstant, CheckedExpression, CheckedFunction, CheckedNominal, CheckedStatement,
    CheckedType, CheckedValue, DerivedConst, FunctionId,
};
use super::super::places::{PlaceSets, Places, ResolvedPlace};
use super::{
    AnalysisInputs, FormStop, GenericNames, SourceNames, Taken, build, validated, within_limit,
};
use crate::ir::IrFunction;
use crate::{DeclarationId, NodePath};

/// What the judgment of a contract reads beside its declaration, as
/// [`AnalysisInputs`] has it.
pub(crate) struct ContractInputs<'a> {
    pub(crate) callees: &'a [EntailmentCallee],
    pub(crate) contracts: &'a ContractTable,
    pub(crate) constants: &'a [CheckedConstant],
    pub(crate) nominals: &'a [CheckedNominal],
    pub(crate) elements: &'a [CheckedType],
    pub(crate) derived_consts: &'a [DerivedConst],
    /// Whether the build supplies a function's definition [SCOPE-3].
    pub(crate) supplied: &'a (dyn Fn(FunctionId) -> bool + Sync),
}

/// Judges the contract the table of `inputs` holds for `function`, declared
/// at `declaration`. Of `function` it reads the identity, the parameters, the
/// results and the requirements.
pub(crate) fn judge_contract(
    function: &CheckedFunction,
    declaration: &NodePath,
    inputs: &ContractInputs<'_>,
) -> Result<Judged, FormStop> {
    unnamed(inputs, |inputs| {
        let calling = calling(function, function.id, declaration);
        let form = build(&calling, inputs)?;
        validated(&calling, &form)?;
        within_limit(&calling, &form, inputs)?;
        contradiction::judge(&calling, &form, inputs)
            .map_err(|why| FormStop::State(SemanticCompilerFailure::state(function.id, why)))
    })
}

/// The analysis phase of a body that only returns, for the item `declaration`
/// at `node`, which has none: the state of its entry holds no fact, so a goal
/// judged there follows from its own values alone. It is of the function
/// [`ALONE`], whose row is [`alone`]'s.
pub(crate) fn empty_form(
    declaration: DeclarationId,
    node: &NodePath,
    inputs: &ContractInputs<'_>,
) -> Result<IrFunction, SemanticCompilerFailure> {
    let function = CheckedFunction {
        body: Some(vec![CheckedStatement::Return {
            node_path: node.clone(),
            value: CheckedExpression::Constant(CheckedValue::Unit),
            drops: Vec::new(),
        }]),
        ..CheckedFunction::declared(
            ALONE,
            declaration,
            crate::ModuleId::BUNDLE_ROOT,
            "",
            CheckedType::Unit,
        )
    };
    unnamed(inputs, |inputs| {
        let form = build(&function, inputs)?;
        validated(&function, &form)?;
        Ok(form)
    })
}

/// The function of an [`empty_form`], which no function of the unit calls.
pub(crate) const ALONE: FunctionId = FunctionId(0);

/// The callee rows an [`empty_form`] is built with: its own.
pub(crate) fn alone() -> [EntailmentCallee; 1] {
    [EntailmentCallee::from_signature(
        std::iter::empty(),
        &[],
        None,
    )]
}

/// `judge` with `inputs` and no names: a judgment that spells nothing and
/// answers no record reads none.
fn unnamed<T>(inputs: &ContractInputs<'_>, judge: impl FnOnce(&AnalysisInputs<'_>) -> T) -> T {
    judge(&AnalysisInputs {
        callees: inputs.callees,
        contracts: inputs.contracts,
        constants: inputs.constants,
        #[cfg(test)]
        cancel_state: None,
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        names: SourceNames {
            node: &|_: &NodePath| -> Option<String> { None },
            #[cfg(test)]
            location: &|_: &NodePath| None,
            taken: &|_: FunctionId| Taken::default(),
            function: &|_: FunctionId| -> Option<String> { None },
            module: &|_: crate::ModuleId| -> Option<String> { None },
            supplied: inputs.supplied,
            judged_at_template: &|_: FunctionId| false,
            generics: &GenericNames::default(),
        },
    })
}

/// The fact sources of `function`, declared at `declaration`, over that body:
/// where the table of `inputs` holds a requirement as one without a record,
/// they judge what it reads at the entry [REL-3, REL-4].
pub(crate) fn judge_entry(
    function: &CheckedFunction,
    declaration: &NodePath,
    inputs: &AnalysisInputs<'_>,
) -> Result<Sources, FormStop> {
    let mut calling = calling(function, function.id, declaration);
    calling
        .requirements
        .retain(|requirement| requirement.subject.is_some());
    let form = build(&calling, inputs)?;
    validated(&calling, &form)?;
    within_limit(&calling, &form, inputs)?;
    let judged = sources::judged(&calling, &form, inputs, Shortcuts::On, super::VACUITY);
    judged
        .map(|(sources, _)| sources)
        .map_err(|why| FormStop::State(SemanticCompilerFailure::state(calling.id, why)))
}

/// The fact sources of `formal`, a function parameter's declaration, over the
/// body that calls `supplied` at `binding`: what the supplied function
/// requires is owed at the call, and what the formal ensures at the exit
/// [REL-6].
pub(crate) fn judge_supplied(
    formal: &CheckedFunction,
    supplied: FunctionId,
    binding: &NodePath,
    inputs: &AnalysisInputs<'_>,
) -> Result<Sources, FormStop> {
    let calling = calling(formal, supplied, binding);
    let form = build(&calling, inputs)?;
    validated(&calling, &form)?;
    within_limit(&calling, &form, inputs)?;
    let judged = sources::judged(&calling, &form, inputs, Shortcuts::On, super::VACUITY);
    judged
        .map(|(sources, _)| sources)
        .map_err(|why| FormStop::State(SemanticCompilerFailure::state(calling.id, why)))
}

/// `function` with that body, whose call at `site` is of `called`, and no
/// obligation.
fn calling(function: &CheckedFunction, called: FunctionId, site: &NodePath) -> CheckedFunction {
    let sets = Arc::<PlaceSets>::default();
    let mut reference_origins = Vec::new();
    for parameter in &function.parameters {
        let index = parameter.binding.0 as usize;
        if reference_origins.len() <= index {
            reference_origins.resize_with(index + 1, Places::default);
        }
        if parameter.mode.is_reference() {
            reference_origins[index] = sets.one(&ResolvedPlace::binding(parameter.binding));
        }
    }
    let call = CheckedExpression::UserCall {
        function: called,
        tail_transfer: false,
        formal_effects: None,
        formal_contract: None,
        call: site.clone(),
        argument_nodes: function
            .parameters
            .iter()
            .map(|parameter| parameter.node_path.clone())
            .collect(),
        arguments: function
            .parameters
            .iter()
            .map(|parameter| CheckedExpression::Binding {
                carrier: parameter.node_path.clone(),
                binding: parameter.binding,
                ty: parameter.ty,
                consume_root: false,
            })
            .collect(),
        actual_captures: Vec::new(),
        requirements: Vec::new(),
        routed_requirements: Vec::new(),
        result: function.result,
        result_borrow: None,
    };
    CheckedFunction {
        parameters: function.parameters.clone(),
        result_mode: function.result_mode,
        result_nodes: function.result_nodes.clone(),
        requirements: function.requirements.clone(),
        body: Some(vec![CheckedStatement::Return {
            node_path: site.clone(),
            value: call,
            drops: Vec::new(),
        }]),
        reference_origins,
        place_sets: sets,
        ..CheckedFunction::declared(
            function.id,
            function.declaration,
            function.module,
            &function.name,
            function.result,
        )
    }
}
