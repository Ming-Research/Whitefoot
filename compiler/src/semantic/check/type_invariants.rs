//! Struct type invariants [TYPE-11].
//!
//! A struct's type invariant is formed once, as the requirement clause of a
//! function whose one parameter is the invariant's binder, into a predicate
//! over a parameter at ordinal zero [FN-8] and a difference-bound relation
//! over that parameter's exit state [FN-9]. Every use substitutes its own
//! subject for ordinal zero: a callable's parameter or referent, its exit
//! state, a result ordinal, or a construction's field operands.

use std::collections::HashMap;
use std::sync::PoisonError;

use super::super::active_rules::ActiveRules;
use super::super::analysis_form::self_call::{self, ContractInputs};
use super::super::kernel::derive::Outcome;
use super::super::kernel::derive::instances::Ceiling;
use super::super::kernel::invariant::constant::{self, Constructed, Found, Owing, Part};
use super::super::kernel::state::Types;
use super::super::kernel::certificate::recording::{self as certificate_recording, TypeInvariantName};
use super::super::kernel::relation::Selected;
use super::super::kernel::relation::recording::Site;
use super::relation_shadow::{Decided, Judged, RelationSite, Shadow, recorded};
use super::requires::{ClauseKind, ExpandedClauseDatum, ExpandedClauseExpression};
use super::*;
use crate::semantic::goal::{
    CheckedCallRequirement, ConcreteGoal, GoalDatum, GoalExpression, GoalProjection, GoalTemplate,
};
use crate::semantic::postcondition::{
    CheckedPostconditionSelector, CheckedRoutedRequirement, NormalizedRelation, ParameterDenotation,
    PayloadRoute, PostconditionPlace, PostconditionPlaceRoot, RelationDatum, RelationTemplate,
    RelationTerm,
};
use crate::FixedTerminal;

const TYPE11_DROP_THE_GENERICS: &str = "declare the invariant on a struct without generics, or state the relation as a `requires` and `ensures` pair on each function that takes the value";
const TYPE11_DROP_OPAQUE: &str = "declare the invariant on a struct that is not `opaque`";
const TYPE11_RENAME_THE_INVARIANT: &str = "give each type invariant of the struct its own name";
const TYPE11_STATE_ONE_COMPARISON: &str = "state the invariant as one comparison between two sides, such as `table.next < table.slots.len`; write two invariants for a conjunction";
const TYPE11_ONE_DATUM_A_SIDE: &str = "keep one field or measure of the binder on each side, displaced by a constant, such as `table.next + 1_u64 <= table.slots.len`";
const TYPE11_NAME_THE_BINDER: &str =
    "relate at least one field or measure of the binder, such as `table.next`";

/// One formed type invariant, over a parameter at ordinal zero of the
/// struct's type.
#[derive(Clone, Debug)]
pub(super) struct TypeInvariantTemplate {
    /// The `type_invariant` occurrence, the clause identity of every
    /// requirement and postcondition it becomes [TYPE-11].
    pub(super) clause: NodePath,
    /// The predicate, as a requirement of a function whose parameter zero is
    /// a value of the struct [FN-8].
    pub(super) goal: GoalTemplate,
    /// The same relation, as a postcondition over parameter zero's exit
    /// state [FN-9, MSR-3].
    pub(super) relation: RelationTemplate,
    /// The clause as a contract expression over parameter zero's exit
    /// state, the form a callable boundary compares [FN-4].
    pub(super) expanded: ExpandedClauseExpression,
    /// The binder's origin, the source candidate of every selector the
    /// relation's postconditions carry.
    pub(super) binder: crate::SourceOrigin,
}

impl<'unit> Checker<'_, 'unit> {
    /// [TYPE-11] forms every struct's type invariants once, before any
    /// function is checked, so that each callable taking or returning the
    /// struct receives them as implicit clauses.
    pub(super) fn collect_type_invariants(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        for template_index in 0..self.types.nominal_templates.len() {
            let template = self.types.nominal_templates[template_index].clone();
            if template.role != DeclarationRole::Struct {
                continue;
            }
            let tree = &self.types.declarations.tree;
            let invariants = tree.children_with(template.node, Production::TypeInvariant)?;
            let Some(first) = invariants.first().copied() else {
                continue;
            };
            let generic = tree.first_child_with(template.node, Production::Generics)?.is_some();
            if generic && self.types.declarations.rule_set() == crate::RuleSet::Active {
                return self.types.declarations.issue_node(
                    SemanticRule::Type11,
                    first,
                    SemanticIssueKind::InvalidTypeInvariant {
                        reason: "its struct declares generics",
                        mechanical_fix: TYPE11_DROP_THE_GENERICS,
                    },
                );
            }
            if tree.has_fixed(template.node, FixedTerminal::Opaque)? {
                let refused = self.types.declarations.issue_node(
                    SemanticRule::Type11,
                    first,
                    SemanticIssueKind::InvalidTypeInvariant {
                        reason: "its struct is opaque",
                        mechanical_fix: TYPE11_DROP_OPAQUE,
                    },
                );
                return self.types.declarations.formed(refused, 4);
            }
            for field in tree.children_with(template.node, Production::Field)? {
                if tree.has_fixed(field, FixedTerminal::Public)?
                    && !tree.has_fixed(field, FixedTerminal::Readonly)?
                {
                    let name = self
                        .types
                        .declarations
                        .tree
                        .direct_token_with(field, crate::TerminalPredicate::Identifier)?
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    let refused = self.types.declarations.issue_node(
                        SemanticRule::Type11,
                        field,
                        SemanticIssueKind::TypeInvariantWritableField {
                            field: String::from_utf8_lossy(
                                self.types.declarations.tree.token_bytes(name)?,
                            )
                            .into_owned(),
                            mechanical_fix: super::repairs::INVARIANT_FIELD_READONLY,
                        },
                    );
                    return self.types.declarations.formed(refused, 4);
                }
            }
            if generic {
                self.generic_invariant_names(&invariants)?;
                continue;
            }
            let nominal = self
                .types
                .source_nominal_instance(template.declaration, &GenericSubstitution::default())
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let mut names = Vec::with_capacity(invariants.len());
            let mut formed = Vec::with_capacity(invariants.len());
            for &invariant in &invariants {
                let range = self
                    .types
                    .declarations
                    .tree
                    .first_child_with(invariant, Production::RangeClause)?;
                let name = self.type_invariant_name(invariant, range)?;
                if names.contains(&name) {
                    return self.repeated_type_invariant_name(invariant);
                }
                names.push(name.clone());
                if (certificate_recording::active() || self.keeps_contracts())
                    && let Ok(node) = self.types.declarations.tree.path(invariant)
                {
                    let named = TypeInvariantName {
                        declaration: template.declaration,
                        name: name.clone(),
                        node: node.clone(),
                    };
                    if self.keeps_contracts() {
                        self.keep_invariant_name(named.clone());
                    }
                    certificate_recording::record_type_invariant(named);
                }
                let shadow = self.shadow_type_invariant(check_context, invariant, range, nominal);
                // [REL-1, REL-2] the draft's relations are wider than the
                // active ones: one that it forms and the active formation
                // refuses or stops at has no active template, and the new
                // checker alone judges it, from the unit's contract table.
                let judged = Judged { check_context, bindings: None, node: invariant, postcondition: None };
                if let Some(range) = range {
                    let formed = self.form_range_type_invariant(
                        check_context,
                        template.declaration,
                        invariant,
                        range,
                        nominal,
                    );
                    if let Some(clause) = self.invariant_outcome(template.declaration, judged, shadow, formed)? {
                        self.types
                            .range_type_invariants
                            .entry(nominal)
                            .or_default()
                            .push(clause);
                    }
                    continue;
                }
                let template_invariant = self.form_type_invariant(
                    check_context,
                    template.declaration,
                    invariant,
                    name,
                    nominal,
                );
                formed.extend(self.invariant_outcome(template.declaration, judged, shadow, template_invariant)?);
            }
            if !formed.is_empty()
                && let Some(record) = self.types.nominals.get_mut(nominal.0 as usize)
            {
                record.type_invariant = true;
            }
            self.types.type_invariants.insert(nominal, formed);
            self.types.judge_invariant_reads(template.node, &invariants, nominal)?;
        }
        Ok(())
    }

    /// [`Checker::decided`] for an invariant of the struct `declaration`,
    /// each field it selects judged first where the new checker decides it:
    /// `None` there.
    fn invariant_outcome<T>(
        &mut self,
        declaration: DeclarationId,
        judged: Judged<'_>,
        shadow: Option<Shadow>,
        active: Result<T, CheckStop>,
    ) -> Result<Option<T>, CheckStop> {
        let check_context = CheckContext {
            writing_module: self
                .types
                .declarations
                .resolved
                .declaration(declaration)
                .and_then(crate::DeclarationRecord::module),
            ..*judged.check_context
        };
        let judged = Judged { check_context: &check_context, ..judged };
        match self.decided(judged, shadow, active)? {
            Decided::Active(value) => Ok(Some(value)),
            Decided::Moves(_) => Ok(None),
            Decided::Inactive(stop) => Err(stop),
        }
    }

    /// The name `invariant` declares, whose range clause is `range`.
    fn type_invariant_name(&self, invariant: NodeId, range: Option<NodeId>) -> Result<String, CheckStop> {
        let role = if range.is_some() {
            DeclarationRole::RangeFact
        } else {
            DeclarationRole::TypeInvariantName
        };
        let declaration = self.types.declarations.declaration_at(range.unwrap_or(invariant), role)?;
        Ok(declaration.spelling().to_owned())
    }

    /// [TYPE-11] the rejection of `invariant`, whose name an earlier one of
    /// its struct has.
    fn repeated_type_invariant_name<T>(&self, invariant: NodeId) -> Result<T, CheckStop> {
        let refused = self.types.declarations.issue_node(
            SemanticRule::Type11,
            invariant,
            SemanticIssueKind::InvalidTypeInvariant {
                reason: "another type invariant of its struct has its name",
                mechanical_fix: TYPE11_RENAME_THE_INVARIANT,
            },
        );
        self.types.declarations.formed(refused, 4)
    }

    /// The new formation of `invariant` over a value of `nominal` [REL-3],
    /// kept in the unit's contract table.
    fn shadow_type_invariant(
        &self,
        check_context: &CheckContext<'_>,
        invariant: NodeId,
        range: Option<NodeId>,
        nominal: NominalId,
    ) -> Option<Shadow> {
        let binder = self
            .types
            .declarations
            .declaration_at(invariant, DeclarationRole::InvariantBinder)
            .ok()
            .map(|binder| binder.id());
        let ty = CheckedType::Nominal(nominal);
        let selected = if range.is_some() {
            Selected::Holder { ty, range: false }
        } else {
            Selected::Value(ty)
        };
        self.shadow_relation(
            RelationSite {
                site: Site::TypeInvariant,
                check_context,
                function: None,
                bindings: None,
                iterations: None,
                binder: binder.map(|binder| (binder, selected)),
            },
            invariant,
        )
    }

    /// Refuses two of a generic struct's `invariants` with one name.
    fn generic_invariant_names(&self, invariants: &[NodeId]) -> Result<(), CheckStop> {
        let mut names = Vec::with_capacity(invariants.len());
        for &invariant in invariants {
            let range = self.types.declarations.tree.first_child_with(invariant, Production::RangeClause)?;
            let name = self.type_invariant_name(invariant, range)?;
            if names.contains(&name) {
                return self.repeated_type_invariant_name(invariant);
            }
            names.push(name);
        }
        Ok(())
    }

    /// [INV-1, FN-2] under the draft's rules, forms the invariants of each
    /// generic struct at every instance known so far and not formed yet. The
    /// active TYPE-11 refuses them, so the new checker alone judges them, from
    /// the unit's contract table, which is filled before any function's
    /// sources are formed. The struct's own symbolic instance is among them,
    /// so a form refused there is rejected whatever instances the unit has; one
    /// refused at a concrete instance is inactive there [REL-3]. What the
    /// active ones read is judged at each instance.
    pub(super) fn form_generic_invariants(&self, check_context: &CheckContext<'_>) -> Result<(), CheckStop> {
        if self.types.declarations.rule_set() != crate::RuleSet::Draft {
            return Ok(());
        }
        let tree = &self.types.declarations.tree;
        for template in &self.types.nominal_templates {
            if template.role != DeclarationRole::Struct
                || tree.first_child_with(template.node, Production::Generics)?.is_none()
            {
                continue;
            }
            let invariants = tree.children_with(template.node, Production::TypeInvariant)?;
            let instances = self.types.nominals_by_declaration.get(&template.declaration);
            for nominal in instances.into_iter().flatten().map(|instance| instance.id) {
                if self.holds_invariants(nominal, invariants.len()) {
                    continue;
                }
                for &invariant in &invariants {
                    let range = tree.first_child_with(invariant, Production::RangeClause)?;
                    self.keep_invariant_name(TypeInvariantName {
                        declaration: template.declaration,
                        name: self.type_invariant_name(invariant, range)?,
                        node: tree.path(invariant)?.clone(),
                    });
                    let shadow = self.shadow_type_invariant(check_context, invariant, range, nominal);
                    self.judge_invariant_access(check_context, template.declaration, invariant, shadow.as_ref())?;
                    recorded(shadow, Ok(()))?;
                }
                self.types.judge_invariant_reads(template.node, &invariants, nominal)?;
            }
        }
        Ok(())
    }

    /// One invariant, judged as the requirement clause of a function whose
    /// one parameter is its binder [TYPE-11, FN-8].
    fn form_type_invariant(
        &mut self,
        check_context: &CheckContext<'_>,
        declaration: DeclarationId,
        invariant: NodeId,
        name: String,
        nominal: NominalId,
    ) -> Result<TypeInvariantTemplate, CheckStop> {
        let binder = self
            .types
            .declarations
            .declaration_at(invariant, DeclarationRole::InvariantBinder)?;
        let ty = CheckedType::Nominal(nominal);
        let clause = self.types.declarations.tree.path(invariant)?.clone();
        let parameter = ParameterSignature {
            declaration: binder.id(),
            node_path: clause.clone(),
            name: binder.spelling().to_owned(),
            mode: CheckedMode::Own,
            ty,
        };
        let signature = FunctionSignature {
            id: FunctionId(u32::MAX),
            declaration: binder.id(),
            node: invariant,
            name,
            symbol: String::new(),
            region_parameters: Vec::new(),
            parameters: vec![parameter.clone()],
            result_mode: CheckedMode::Own,
            result: CheckedType::Unit,
            results: Vec::new(),
            result_list: None,
            effects_node: invariant,
            declared_effects: EffectRow::default(),
            contract_reads: None,
            waits: false,
            held_parameters: Vec::new(),
            formal_parameter: None,
            substitution: GenericSubstitution::default(),
        };
        let check_context = &CheckContext {
            writing_module: self
                .types
                .declarations
                .resolved
                .declaration(declaration)
                .and_then(crate::DeclarationRecord::module),
            ..*check_context
        };
        let expression = self
            .types
            .declarations
            .tree
            .relation(invariant)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        self.types.declarations.validate_clause_condition(
            ClauseKind::Requires,
            invariant,
            expression,
        )?;
        let binding = BindingId(0);
        let mut bindings =
            HashMap::from([(binder.id(), self.types.parameter_local(&parameter, binding)?)]);
        let mut body = BodyChecker::default();
        let condition = {
            let mut attempt = Checker::new(
                self.types,
                &mut body,
                self.analysis,
                self.reject_entailment,
                self.receipts,
            );
            attempt
                .check_expression(
                    FunctionContext {
                        check_context,
                        function: &signature,
                    },
                    expression,
                    &mut bindings,
                    0,
                )
                .map_err(Checker::clause_conditional_repair)?
        };
        self.types.validate_clause_checked_forms(
            ClauseKind::Requires,
            invariant,
            &condition.expression,
        )?;
        if condition.mode != CheckedMode::Own || condition.expression.ty() != CheckedType::Bool {
            return self.types.declarations.issue_node(
                SemanticRule::Op5,
                expression,
                SemanticIssueKind::InvalidPredicateCondition,
            );
        }
        // The binder denotes its value's exit state, so the relation below
        // is an output of the function whose parameter it is [FN-9]; the
        // predicate ignores the denotation [FN-8].
        let expanded_bindings = HashMap::from([(
            binding,
            ExpandedClauseExpression::Datum(ExpandedClauseDatum::Parameter {
                ordinal: 0,
                projections: Vec::new(),
                ty,
                denotation: ParameterDenotation::ExitState,
            }),
        )]);
        let expanded = self.types.build_clause_expression(
            FunctionContext {
                check_context,
                function: &signature,
            },
            expression,
            &condition.expression,
            &bindings,
            &expanded_bindings,
        )?;
        let goal = GoalTemplate::new(
            expanded
                .clone()
                .into_goal_expression()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?,
        );
        let relation = self
            .types
            .type_invariant_relation(invariant, expanded.clone())?;
        Ok(TypeInvariantTemplate {
            clause,
            goal,
            relation,
            expanded,
            binder: binder.origin().clone(),
        })
    }

    /// [TYPE-11] whether an own or reference parameter's declared type,
    /// after the function instance's substitution [FN-2], is a struct with
    /// type invariants, by value or behind `&`, and which one. A parameter
    /// written as a type parameter takes the invariants of the struct its
    /// instance binds, exactly as one written as that struct does.
    pub(super) fn declared_invariant_struct(
        &self,
        parameter: &ParameterSignature,
    ) -> Option<NominalId> {
        if !matches!(parameter.mode, CheckedMode::Own | CheckedMode::Reference) {
            return None;
        }
        let CheckedType::Nominal(nominal) = parameter.ty else {
            return None;
        };
        self.types
            .type_invariants
            .contains_key(&nominal)
            .then_some(nominal)
    }

    /// [TYPE-11] the requirements a callable's type invariants add after its
    /// written ones: each invariant of each parameter's declared struct, in
    /// parameter order. The prelude's `shared_new` and `frozen_new` take
    /// their argument's this way, as a parameter of type T at the struct
    /// [SHARE-1]; atomic targets establish a shared state's, and no read of
    /// a frozen value establishes them yet (board item
    /// `proof-bl-frozen-invariant-reads`).
    pub(super) fn implicit_type_invariant_requirements(
        &self,
        signature: &FunctionSignature,
    ) -> Result<Vec<CheckedRequirement>, CheckStop> {
        let mut requirements = Vec::new();
        for (ordinal, parameter) in signature.parameters.iter().enumerate() {
            if let Some(nominal) = self.declared_invariant_struct(parameter) {
                let ordinal =
                    u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
                requirements.extend(self.type_invariant_requirements(
                    nominal,
                    ordinal,
                    parameter.mode == CheckedMode::Reference,
                ));
            }
        }
        Ok(requirements)
    }

    /// [FN-8] whether the build supplies a callable's definition, as it does
    /// for a [PRE-1] declaration and a [PRE-2] host function, so that no
    /// Whitefoot body proves a postcondition against it [SCOPE-3].
    pub(super) fn supplied_definition(
        &self,
        signature: &FunctionSignature,
    ) -> Result<bool, CheckStop> {
        self.types.supplied_definition(signature)
    }

    /// [TYPE-11] each type invariant over the parameter at `ordinal`, or over
    /// its referent, as that callable's requirement [FN-8].
    pub(super) fn type_invariant_requirements(
        &self,
        nominal: NominalId,
        ordinal: u32,
        reference: bool,
    ) -> Vec<CheckedRequirement> {
        self.types
            .type_invariants
            .get(&nominal)
            .into_iter()
            .flatten()
            .map(|invariant| CheckedRequirement {
                template: GoalTemplate::new(substitute_goal(
                    &invariant.goal.root,
                    ordinal,
                    reference,
                )),
                clause: invariant.clause.clone(),
                subject: Some(ordinal),
            })
            .collect()
    }

    /// [TYPE-11] each variant field of an own enum type that holds a struct
    /// with type invariants, with that struct, in variant and then field
    /// declaration order. The type is a parameter's or result's after the
    /// function instance's substitution [FN-2], so a payload written as a
    /// type parameter that the instance binds to such a struct is one.
    pub(super) fn invariant_payload_routes(
        &self,
        ty: CheckedType,
    ) -> Result<Vec<(PayloadRoute, NominalId)>, CheckStop> {
        let CheckedType::Nominal(nominal) = ty else {
            return Ok(Vec::new());
        };
        let CheckedNominalKind::Enum { variants } = &self.types.nominal(nominal)?.kind else {
            return Ok(Vec::new());
        };
        let mut routes = Vec::new();
        for (variant_index, variant) in variants.iter().enumerate() {
            for (field_index, field) in variant.fields.iter().enumerate() {
                let CheckedType::Nominal(payload) = field.ty else {
                    continue;
                };
                if self
                    .types
                    .type_invariants
                    .get(&payload)
                    .is_some_and(|invariants| !invariants.is_empty())
                {
                    routes.push((
                        PayloadRoute {
                            variant: u32::try_from(variant_index)
                                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                            field: u32::try_from(field_index)
                                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                            tag: variant.tag,
                        },
                        payload,
                    ));
                }
            }
        }
        Ok(routes)
    }

    /// [TYPE-11] the requirements an own parameter of enum type adds: each
    /// type invariant of each struct one of its variant fields holds,
    /// restricted to a value holding that variant [FN-8], in parameter
    /// order and then route and declaration order.
    pub(super) fn routed_type_invariant_requirements(
        &self,
        signature: &FunctionSignature,
    ) -> Result<Vec<CheckedRoutedRequirement>, CheckStop> {
        let mut requirements = Vec::new();
        for (ordinal, parameter) in signature.parameters.iter().enumerate() {
            if parameter.mode != CheckedMode::Own {
                continue;
            }
            let subject =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            for (route, payload) in self.invariant_payload_routes(parameter.ty)? {
                for invariant in self
                    .types
                    .type_invariants
                    .get(&payload)
                    .into_iter()
                    .flatten()
                {
                    requirements.push(CheckedRoutedRequirement {
                        clause: invariant.clause.clone(),
                        subject,
                        route,
                        payload: CheckedType::Nominal(payload),
                        goal: invariant.goal.clone(),
                        relation: substitute_relation(
                            &invariant.relation,
                            InvariantSubject::Result(0),
                        ),
                    });
                }
            }
        }
        Ok(requirements)
    }

    /// [TYPE-11] each type invariant a callable's boundary promises after its
    /// written postconditions [FN-9]: over the exit state of each reference
    /// parameter whose row writes it, then over each result ordinal, each
    /// with the invariant, its subject and a selector of every explicit
    /// return. Each position's type is the instance's [FN-2]. A callable
    /// whose definition the build supplies promises none, since no body
    /// proves them: `take_back` at a struct with type invariants hands out
    /// a storage element nothing checked.
    pub(super) fn type_invariant_postcondition_selectors(
        &self,
        function: &FunctionSignature,
    ) -> Result<
        Vec<(
            TypeInvariantTemplate,
            InvariantSubject,
            CheckedPostconditionSelector,
        )>,
        CheckStop,
    > {
        if self.supplied_definition(function)? {
            return Ok(Vec::new());
        }
        let mut subjects = Vec::new();
        for (ordinal, parameter) in function.parameters.iter().enumerate() {
            if parameter.mode != CheckedMode::Reference
                || !super::ensures::parameter_has_exit_state(function, parameter)
            {
                continue;
            }
            if let Some(nominal) = self.declared_invariant_struct(parameter) {
                let ordinal =
                    u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
                subjects.push((nominal, InvariantSubject::ExitParameter(ordinal), 0, None));
            }
        }
        for (ordinal, result) in function.results.iter().enumerate() {
            let CheckedType::Nominal(nominal) = result.ty else {
                continue;
            };
            if result.mode != CheckedMode::Own || !self.types.type_invariants.contains_key(&nominal)
            {
                continue;
            }
            let ordinal =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            subjects.push((nominal, InvariantSubject::Result(ordinal), ordinal, None));
        }
        for (ordinal, result) in function.results.iter().enumerate() {
            if result.mode != CheckedMode::Own {
                continue;
            }
            let ordinal =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            for (route, payload) in self.invariant_payload_routes(result.ty)? {
                subjects.push((
                    payload,
                    InvariantSubject::Result(ordinal),
                    ordinal,
                    Some(route),
                ));
            }
        }
        let mut selectors = Vec::new();
        for (nominal, subject, result_ordinal, route) in subjects {
            for invariant in self
                .types
                .type_invariants
                .get(&nominal)
                .into_iter()
                .flatten()
            {
                let selector = CheckedPostconditionSelector {
                    function: function.id,
                    block: invariant.clause.clone(),
                    selector: invariant.clause.clone(),
                    candidate: invariant.binder.clone(),
                    ordinal: result_ordinal,
                    variant: None,
                    field: None,
                    route,
                    generated: true,
                    // A routed ordinal's datum is the routed field's value.
                    result_type: if route.is_some() {
                        CheckedType::Nominal(nominal)
                    } else {
                        function
                            .results
                            .get(result_ordinal as usize)
                            .map_or(function.result, |result| result.ty)
                    },
                };
                selectors.push((invariant.clone(), subject, selector));
            }
        }
        Ok(selectors)
    }

    /// [TYPE-11] each type invariant a construction of `nominal` owes, over
    /// its field operands' pre-construction images, and those images.
    pub(super) fn construction_invariants(
        &mut self,
        context: FunctionContext<'_, '_>,
        carrier: &NodePath,
        nominal: NominalId,
        operands: &[(NodeId, CheckedType, TypedExpression)],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(Vec<CheckedCallRequirement>, Vec<GoalExpression>), CheckStop> {
        if let Some(clauses) = self.types.range_type_invariants.get(&nominal) {
            self.body
                .range_facts
                .constructions
                .insert(carrier.clone(), clauses.clone());
        }
        let Some(templates) = self.types.type_invariants.get(&nominal) else {
            return Ok((Vec::new(), Vec::new()));
        };
        if templates.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let FunctionContext {
            check_context,
            function,
        } = context;
        let mut arguments = Vec::with_capacity(operands.len());
        for (ordinal, (atom, ty, value)) in operands.iter().enumerate() {
            let ordinal =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            arguments.push(self.types.call_goal_argument(
                check_context,
                function.id,
                carrier,
                ordinal,
                *atom,
                CheckedMode::Own,
                *ty,
                value,
                None,
                bindings,
                self.body.exactness(),
            )?);
        }
        let invariants = templates
            .iter()
            .map(|template| {
                Ok(CheckedCallRequirement {
                    requires_clause: template.clause.clone(),
                    subject: None,
                    goal: ConcreteGoal::new(
                        construct_goal(&template.goal.root, &arguments)
                            .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                    ),
                })
            })
            .collect::<Result<Vec<_>, CheckStop>>()?;
        Ok((invariants, arguments))
    }

    /// [TYPE-11] each type invariant of an atomic statement's state over the
    /// binder's referent, which the binder names as a reference parameter
    /// does: at itself, with no leading dereference.
    pub(super) fn atomic_invariants(
        &self,
        state: CheckedType,
        binding: BindingId,
    ) -> Vec<CheckedCallRequirement> {
        let CheckedType::Nominal(nominal) = state else {
            return Vec::new();
        };
        self.types
            .type_invariants
            .get(&nominal)
            .into_iter()
            .flatten()
            .filter_map(|invariant| {
                Some(CheckedCallRequirement {
                    requires_clause: invariant.clause.clone(),
                    subject: None,
                    goal: ConcreteGoal::new(binder_goal(&invariant.goal.root, binding)?),
                })
            })
            .collect()
    }
}

impl Checker<'_, '_> {
    /// [TYPE-11] each struct construction a `const` initializer writes owes
    /// its struct's type invariants over the written field values, which
    /// decide it exactly. Under the draft's rules the new checker judges each
    /// over the constructed value [REL-3], whose type is within the carrying
    /// limit [INV-2]. Judged once the invariants are formed, since an
    /// invariant may name a constant.
    pub(super) fn judge_constant_invariants(&self, items: &[NodeId]) -> Result<(), CheckStop> {
        let active = ActiveRules::of(self.types.declarations.rule_set());
        if self.types.type_invariants.is_empty() && active.is_some() {
            return Ok(());
        }
        for node in self.types.declarations.constant_order(items)? {
            let declaration = self
                .types
                .declarations
                .declaration_at(node, DeclarationRole::NamedConst)?
                .id();
            let Some(constant) = self
                .types
                .constants
                .get(&declaration)
                .and_then(|id| self.types.checked_constants.get(id.0 as usize))
            else {
                continue;
            };
            let value_node = self
                .types
                .declarations
                .tree
                .first_child_with(node, Production::Cvalue)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            match active {
                Some(active) => self.judge_constant_value(active, value_node, &constant.value)?,
                None => self.types.judge_constructions(value_node, constant)?,
            }
        }
        Ok(())
    }

    /// One written `cvalue` and its value: nested constructions first, then
    /// this one's own invariants. A `cvalue` naming another constant writes
    /// no construction here; that constant's declaration judged its own.
    fn judge_constant_value(&self, active: ActiveRules, node: NodeId, value: &CheckedValue) -> Result<(), CheckStop> {
        let (
            nested,
            CheckedValue::Struct {
                fields: nested_values,
                ..
            }
            | CheckedValue::Array {
                elements: nested_values,
                ..
            },
        ) = (
            self.types
                .declarations
                .tree
                .children_with(node, Production::Cvalue)?,
            value,
        )
        else {
            return Ok(());
        };
        if nested.len() != nested_values.len() {
            return Ok(());
        }
        for (child, child_value) in nested.iter().zip(nested_values) {
            self.judge_constant_value(active, *child, child_value)?;
        }
        let CheckedValue::Struct {
            ty: CheckedType::Nominal(nominal),
            ..
        } = value
        else {
            return Ok(());
        };
        for clause in self
            .types
            .range_type_invariants
            .get(nominal)
            .into_iter()
            .flatten()
        {
            if let Some(issue) = crate::semantic::range_judgment::judge_constant_invariant(
                active,
                clause,
                value,
                self.types.declarations.tree.path(node)?,
            ) {
                return Err(self.range_issue(&issue));
            }
        }
        for invariant in self
            .types
            .type_invariants
            .get(nominal)
            .into_iter()
            .flatten()
        {
            let terms = invariant
                .relation
                .operands
                .iter()
                .map(|term| {
                    self.constant_datum(&term.datum, value)
                        .map(|datum| datum + term.displacement)
                })
                .collect::<Option<Vec<_>>>();
            let holds = terms
                .as_deref()
                .is_some_and(|terms| match invariant.relation.normalized {
                    NormalizedRelation::Equal => terms[0] == terms[1],
                    NormalizedRelation::NotEqual => terms[0] != terms[1],
                    NormalizedRelation::UpperBound {
                        left,
                        right,
                        strict,
                    } => {
                        let (left, right) = (terms[usize::from(left)], terms[usize::from(right)]);
                        if strict { left < right } else { left <= right }
                    }
                });
            if holds {
                continue;
            }
            let text = match terms.as_deref() {
                Some([left, right]) => format!(
                    "{left} {} {right}",
                    comparison_spelling(invariant.relation.operation)
                ),
                _ => {
                    let tree = &self.types.declarations.tree;
                    let clause = tree
                        .node_with_path(&invariant.clause)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let expression = tree
                        .relation(clause)?
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    tree.source_spelling(expression)?
                }
            };
            return self.types.declarations.issue_node(
                SemanticRule::Type11,
                node,
                SemanticIssueKind::UndischargedTypeInvariant {
                    type_invariant: self.types.declarations.node_location(&invariant.clause)?,
                    mechanical_fix: super::repairs::constant_construction_invariant(&text),
                    instantiated_goal: text,
                    disposition: if terms.is_some() {
                        crate::CallRequirementDisposition::Refuted
                    } else {
                        crate::CallRequirementDisposition::Unproved
                    },
                },
            );
        }
        Ok(())
    }

    /// One relation datum's mathematical value over a constant struct value
    /// in place of parameter zero.
    fn constant_datum(&self, datum: &RelationDatum, value: &CheckedValue) -> Option<i128> {
        let read = match datum {
            RelationDatum::Parameter {
                ordinal: 0,
                projections,
                ..
            } => constant_projection(value, projections)?,
            RelationDatum::NamedConst {
                declaration,
                projections,
                ..
            } => {
                let id = self.types.constants.get(declaration)?;
                let constant = self.types.checked_constants.get(id.0 as usize)?;
                constant_projection(&constant.value, projections)?
            }
            RelationDatum::Literal { value, .. } => value,
            RelationDatum::Measure(
                crate::semantic::model::CheckedMeasure::Length,
                PostconditionPlace {
                    root: PostconditionPlaceRoot::ExitParameter { ordinal: 0 },
                    projections,
                    ..
                },
            ) => {
                let CheckedValue::Array { elements, .. } = constant_projection(value, projections)?
                else {
                    return None;
                };
                return i128::try_from(elements.len()).ok();
            }
            _ => return None,
        };
        let CheckedValue::Integer { ty, bits } = read else {
            return None;
        };
        Some(crate::semantic::constant_conversion::integer_value(*ty, *bits))
    }
}

impl TypeContext<'_> {
    /// [REL-3, INV-2] what the constructions `constant`'s declaration writes at
    /// `node`, its `cvalue`, owe under the draft's rules, nested ones first. A
    /// `cvalue` that names another constant writes none: that constant's
    /// declaration judged its own.
    fn judge_constructions(&self, node: NodeId, constant: &CheckedConstant) -> Result<(), CheckStop> {
        let mut constructions = Vec::new();
        // A limit is met after what the constructions before it owe.
        let limited = self.constructions(node, &constant.value, &mut Vec::new(), &mut constructions);
        let (nodes, constructed): (Vec<_>, Vec<_>) = constructions.into_iter().unzip();
        if !constructed.is_empty() {
            self.judge_constructed(node, constant.declaration, &nodes, &constructed)?;
        }
        limited
    }

    /// Lists each construction of a struct's value written at or below `node`,
    /// where `path` leads from the constant's value to `value`.
    fn constructions(
        &self,
        node: NodeId,
        value: &CheckedValue,
        path: &mut Vec<Part>,
        listed: &mut Vec<(NodeId, Constructed)>,
    ) -> Result<(), CheckStop> {
        let written = self.declarations.tree.children_with(node, Production::Cvalue)?;
        let (values, selects) = match value {
            CheckedValue::Struct { fields, .. } => (fields, None),
            CheckedValue::Array { elements, .. } => (elements, None),
            CheckedValue::Enum { variant, fields, .. } => (fields, Some(*variant)),
            _ => return Ok(()),
        };
        let part = |ordinal: u32| match (value, selects) {
            (_, Some(variant)) => Part::Payload { variant, field: ordinal },
            (CheckedValue::Array { .. }, None) => Part::Element(u64::from(ordinal)),
            _ => Part::Field(ordinal),
        };
        if written.len() != values.len() {
            return Ok(());
        }
        for (ordinal, (child, value)) in (0..).zip(written.iter().zip(values)) {
            path.push(part(ordinal));
            self.constructions(*child, value, path, listed)?;
            path.pop();
        }
        self.judge_constant_limit(node, value.ty())?;
        if let CheckedValue::Struct { ty: CheckedType::Nominal(nominal), .. } = value {
            let contracts = self.contracts.lock().unwrap_or_else(PoisonError::into_inner);
            if contracts.invariants(*nominal).iter().any(|invariant| !invariant.inactive) {
                listed.push((node, Constructed { path: path.clone(), nominal: *nominal }));
            }
        }
        Ok(())
    }

    /// Judges the invariants `constructed` owe, each written at its node of
    /// `nodes`, by the one derivation [DER-1].
    fn judge_constructed(
        &self,
        node: NodeId,
        declaration: DeclarationId,
        nodes: &[NodeId],
        constructed: &[Constructed],
    ) -> Result<(), CheckStop> {
        let contracts = self.contracts.lock().unwrap_or_else(PoisonError::into_inner);
        let callees = self_call::alone();
        let form = self_call::empty_form(
            declaration,
            self.declarations.tree.path(node)?,
            &ContractInputs {
                callees: &callees,
                contracts: &contracts,
                constants: &self.checked_constants,
                nominals: &self.nominals,
                elements: &self.elements,
                derived_consts: &self.derived_consts,
                supplied: &|_: FunctionId| false,
            },
        )?;
        let types = Types {
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            constants: &self.checked_constants,
        };
        let judged = constant::judge((&form, self_call::ALONE, &callees), &contracts, types, declaration, constructed);
        let Ok(owing) = judged else {
            return self.declarations.unsupported(crate::UnsupportedSemanticFeature::UnjudgedClause, node);
        };
        let Some(Owing { constructed, invariant, found }) = owing else {
            return Ok(());
        };
        let at = *nodes.get(constructed).ok_or(SemanticCompilerFailure::ObligationContract)?;
        let disposition = match found {
            Found::Not(Outcome::Refuted) => crate::DerivedDisposition::Refuted,
            Found::Not(Outcome::OverCeiling(Ceiling::Atoms)) => crate::DerivedDisposition::OverAtoms,
            Found::Not(Outcome::OverCeiling(Ceiling::Instances)) => crate::DerivedDisposition::OverInstances,
            Found::Not(Outcome::Open { .. } | Outcome::Proved) => crate::DerivedDisposition::Unproved,
            Found::Unformed => return self.declarations.unsupported(crate::UnsupportedSemanticFeature::UnjudgedClause, at),
        };
        let instance = constant::instance(&invariant, &self.declarations.tree.source_spelling(at)?);
        self.declarations.issue_node(
            SemanticRule::Rel6,
            at,
            SemanticIssueKind::UndischargedRelation {
                place: crate::RelationPlace::TypeInvariant,
                clause: self.declarations.node_location(&invariant.node)?,
                atom: instance.clone(),
                disposition,
                mechanical_fix: if disposition == crate::DerivedDisposition::Refuted {
                    super::repairs::constant_construction_invariant(&instance)
                } else {
                    super::repairs::unproved_constant_invariant(&instance)
                },
                instance,
            },
        )
    }
}

/// The field a projection of struct-field steps reaches in a constant value.
fn constant_projection<'value>(
    value: &'value CheckedValue,
    projections: &[GoalProjection],
) -> Option<&'value CheckedValue> {
    projections
        .iter()
        .try_fold(value, |value, projection| match (projection, value) {
            (GoalProjection::Field(field), CheckedValue::Struct { fields, .. }) => {
                fields.get(*field as usize)
            }
            _ => None,
        })
}

/// The source spelling of a relation's comparison.
const fn comparison_spelling(
    operation: crate::semantic::model::CheckedIntegerOperation,
) -> &'static str {
    match operation {
        crate::semantic::model::CheckedIntegerOperation::Equal => "==",
        crate::semantic::model::CheckedIntegerOperation::NotEqual => "!=",
        crate::semantic::model::CheckedIntegerOperation::Less => "<",
        crate::semantic::model::CheckedIntegerOperation::LessEqual => "<=",
        crate::semantic::model::CheckedIntegerOperation::Greater => ">",
        _ => ">=",
    }
}

impl TypeContext<'_> {
    /// [TYPE-11] one type invariant's relation: one comparison whose sides
    /// are each one relation term, at least one naming the binder.
    fn type_invariant_relation(
        &self,
        invariant: NodeId,
        expanded: ExpandedClauseExpression,
    ) -> Result<RelationTemplate, CheckStop> {
        let invalid = |condition, reason, mechanical_fix| {
            let refused = self.declarations.issue_node(
                SemanticRule::Type11,
                invariant,
                SemanticIssueKind::InvalidTypeInvariant {
                    reason,
                    mechanical_fix,
                },
            );
            self.declarations.formed(refused, condition)
        };
        let ExpandedClauseExpression::Operation {
            row:
                crate::semantic::goal::GoalOperation::Integer {
                    operation,
                    operand_type,
                },
            arguments,
            ..
        } = expanded
        else {
            return invalid(
                1,
                "its relation is not one comparison between two sides",
                TYPE11_STATE_ONE_COMPARISON,
            );
        };
        let Some(normalized) = super::ensures::normalized_relation(operation) else {
            return invalid(
                1,
                "its relation is not one comparison between two sides",
                TYPE11_STATE_ONE_COMPARISON,
            );
        };
        let [left, right] = arguments.as_slice() else {
            return invalid(
                1,
                "its relation is not one comparison between two sides",
                TYPE11_STATE_ONE_COMPARISON,
            );
        };
        let (Some(left), Some(right)) = (
            Checker::postcondition_relation_term(left, operand_type),
            Checker::postcondition_relation_term(right, operand_type),
        ) else {
            return invalid(
                1,
                "a side is not one datum displaced by a constant",
                TYPE11_ONE_DATUM_A_SIDE,
            );
        };
        if left.parameter.is_some() || right.parameter.is_some() {
            return invalid(
                1,
                "a side is not one datum displaced by a constant",
                TYPE11_ONE_DATUM_A_SIDE,
            );
        }
        if !left.datum.is_exit_state() && !right.datum.is_exit_state() {
            return invalid(
                4,
                "no side names a field or measure of its binder",
                TYPE11_NAME_THE_BINDER,
            );
        }
        Ok(RelationTemplate {
            operation,
            operands: [left, right],
            normalized,
        })
    }
}

/// [TYPE-11] the predicate over the parameter at `ordinal`: its value, or
/// its referent when `reference`, in place of parameter zero.
fn substitute_goal(expression: &GoalExpression, ordinal: u32, reference: bool) -> GoalExpression {
    match expression {
        GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: 0,
            projections,
            ty,
        }) => GoalExpression::Datum(GoalDatum::Parameter {
            ordinal,
            projections: reference
                .then_some(GoalProjection::Deref)
                .into_iter()
                .chain(projections.iter().copied())
                .collect(),
            ty: *ty,
        }),
        GoalExpression::Datum(datum) => GoalExpression::Datum(datum.clone()),
        GoalExpression::Operation {
            row,
            type_arguments,
            const_arguments,
            result,
            arguments,
        } => GoalExpression::Operation {
            row: *row,
            type_arguments: type_arguments.clone(),
            const_arguments: const_arguments.clone(),
            result: *result,
            arguments: arguments
                .iter()
                .map(|argument| substitute_goal(argument, ordinal, reference))
                .collect(),
        },
    }
}

/// [TYPE-11] the predicate over a construction: each field datum of
/// parameter zero read from that field's operand image instead.
fn construct_goal(
    expression: &GoalExpression,
    arguments: &[GoalExpression],
) -> Option<GoalExpression> {
    match expression {
        GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: 0,
            projections,
            ty,
        }) => {
            let (GoalProjection::Field(field), rest) = projections.split_first()? else {
                return None;
            };
            let mut image = arguments.get(*field as usize)?.clone();
            for projection in rest {
                image = image.with_projection(*projection, *ty)?;
            }
            Some(image)
        }
        GoalExpression::Datum(datum) => Some(GoalExpression::Datum(datum.clone())),
        GoalExpression::Operation {
            row,
            type_arguments,
            const_arguments,
            result,
            arguments: operands,
        } => Some(GoalExpression::Operation {
            row: *row,
            type_arguments: type_arguments.clone(),
            const_arguments: const_arguments.clone(),
            result: *result,
            arguments: operands
                .iter()
                .map(|operand| construct_goal(operand, arguments))
                .collect::<Option<Vec<_>>>()?,
        }),
    }
}

/// [TYPE-11] the predicate over an atomic statement's binder: parameter
/// zero's place is the place the binder names.
fn binder_goal(expression: &GoalExpression, binding: BindingId) -> Option<GoalExpression> {
    match expression {
        GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: 0,
            projections,
            ty,
        }) => Some(GoalExpression::Datum(GoalDatum::Place {
            root: binding,
            projections: projections.clone(),
            ty: *ty,
            admission: Default::default(),
        })),
        GoalExpression::Datum(GoalDatum::Parameter { .. }) => None,
        GoalExpression::Datum(datum) => Some(GoalExpression::Datum(datum.clone())),
        GoalExpression::Operation {
            row,
            type_arguments,
            const_arguments,
            result,
            arguments,
        } => Some(GoalExpression::Operation {
            row: *row,
            type_arguments: type_arguments.clone(),
            const_arguments: const_arguments.clone(),
            result: *result,
            arguments: arguments
                .iter()
                .map(|argument| binder_goal(argument, binding))
                .collect::<Option<Vec<_>>>()?,
        }),
    }
}

/// Where a type invariant's relation is a postcondition [TYPE-11, FN-9].
#[derive(Clone, Copy)]
pub(super) enum InvariantSubject {
    /// The exit state of the reference parameter at this ordinal.
    ExitParameter(u32),
    /// The declared result at this ordinal.
    Result(u32),
}

/// [TYPE-11] the relation over `subject` in place of parameter zero's exit
/// state.
pub(super) fn substitute_relation(
    relation: &RelationTemplate,
    subject: InvariantSubject,
) -> RelationTemplate {
    let term = |term: &RelationTerm| RelationTerm {
        datum: substitute_relation_datum(&term.datum, subject),
        displacement: term.displacement,
        parameter: term
            .parameter
            .as_ref()
            .map(|datum| substitute_relation_datum(datum, subject)),
    };
    RelationTemplate {
        operation: relation.operation,
        operands: [term(&relation.operands[0]), term(&relation.operands[1])],
        normalized: relation.normalized,
    }
}

fn substitute_relation_datum(datum: &RelationDatum, subject: InvariantSubject) -> RelationDatum {
    match (datum, subject) {
        (
            RelationDatum::Parameter {
                ordinal: 0,
                projections,
                ty,
                denotation: ParameterDenotation::ExitState,
            },
            InvariantSubject::ExitParameter(ordinal),
        ) => RelationDatum::Parameter {
            ordinal,
            projections: std::iter::once(GoalProjection::Deref)
                .chain(projections.iter().copied())
                .collect(),
            ty: *ty,
            denotation: ParameterDenotation::ExitState,
        },
        (
            RelationDatum::Parameter {
                ordinal: 0,
                projections,
                ty,
                denotation: ParameterDenotation::ExitState,
            },
            InvariantSubject::Result(ordinal),
        ) => RelationDatum::Result {
            ordinal,
            projections: projections.clone(),
            ty: *ty,
        },
        (
            RelationDatum::Measure(
                measure,
                PostconditionPlace {
                    root: PostconditionPlaceRoot::ExitParameter { ordinal: 0 },
                    projections,
                    ty,
                },
            ),
            subject,
        ) => RelationDatum::Measure(
            *measure,
            match subject {
                InvariantSubject::ExitParameter(ordinal) => PostconditionPlace {
                    root: PostconditionPlaceRoot::ExitParameter { ordinal },
                    projections: std::iter::once(GoalProjection::Deref)
                        .chain(projections.iter().copied())
                        .collect(),
                    ty: *ty,
                },
                InvariantSubject::Result(ordinal) => PostconditionPlace {
                    root: PostconditionPlaceRoot::Result { ordinal },
                    projections: projections.clone(),
                    ty: *ty,
                },
            },
        ),
        (datum, _) => datum.clone(),
    }
}

/// [TYPE-11] the clause as a contract expression over `subject` in place of
/// parameter zero's exit state [FN-4].
pub(super) fn substitute_expanded(
    expression: &ExpandedClauseExpression,
    subject: InvariantSubject,
) -> ExpandedClauseExpression {
    match expression {
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::Parameter {
            ordinal: 0,
            projections,
            ty,
            denotation: ParameterDenotation::ExitState,
        }) => ExpandedClauseExpression::Datum(match subject {
            InvariantSubject::ExitParameter(ordinal) => ExpandedClauseDatum::Parameter {
                ordinal,
                projections: std::iter::once(GoalProjection::Deref)
                    .chain(projections.iter().copied())
                    .collect(),
                ty: *ty,
                denotation: ParameterDenotation::ExitState,
            },
            InvariantSubject::Result(ordinal) => ExpandedClauseDatum::Result {
                ordinal,
                projections: projections.clone(),
                ty: *ty,
            },
        }),
        ExpandedClauseExpression::Operation {
            row,
            type_arguments,
            const_arguments,
            result,
            arguments,
        } => ExpandedClauseExpression::Operation {
            row: *row,
            type_arguments: type_arguments.clone(),
            const_arguments: const_arguments.clone(),
            result: *result,
            arguments: arguments
                .iter()
                .map(|argument| substitute_expanded(argument, subject))
                .collect(),
        },
        other => other.clone(),
    }
}

impl TypeContext<'_> {
    /// [FN-8] whether the build supplies a callable's definition, as it does
    /// for a [PRE-1] declaration and a [PRE-2] host function [SCOPE-3].
    pub(super) fn supplied_definition(&self, signature: &FunctionSignature) -> Result<bool, CheckStop> {
        let host = self
            .declarations
            .declaration_home(signature.declaration)
            .is_some_and(|(package, path)| {
                *package == crate::PackageKey::Standard && crate::library::is_host_module(path)
            });
        let prelude = self.declarations.tree.is_prelude_node(signature.node)?;
        Ok(host || prelude)
    }
}
