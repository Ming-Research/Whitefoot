//! Struct type invariants [REL-3, INV-2].
//!
//! A struct's type invariant is formed over a value of each instance of the
//! struct and kept in the unit's contract table. This module says which
//! requirement and postcondition records each one gives a callable's
//! parameters and results, and judges the constructions a constant writes.

use std::sync::PoisonError;

use super::super::analysis_form::self_call::{self, ContractInputs};
use super::super::kernel::certificate::written::TypeInvariantName;
use super::super::kernel::derive::Outcome;
use super::super::kernel::derive::instances::Ceiling;
use super::super::kernel::invariant::constant::{self, Constructed, Found, Owing, Part};
use super::super::kernel::relation::{Selected, Site};
use super::super::kernel::state::Types;
use super::relation_formation::{Relation, RelationSite};
use super::*;
use crate::FixedTerminal;
use crate::semantic::goal::{CheckedCallRequirement, CheckedRequirement};
use crate::semantic::postcondition::{
    CheckedPostcondition, CheckedPostconditionSelector, CheckedRoutedRequirement, PayloadRoute,
};

const DROP_OPAQUE: &str = "declare the invariant on a struct that is not `opaque`";
const RENAME_THE_INVARIANT: &str = "give each type invariant of the struct its own name";

/// One type invariant of a struct whose reads have obligation records.
#[derive(Clone, Debug)]
pub(super) struct TypeInvariantTemplate {
    /// The `type_invariant` occurrence, the clause identity of every
    /// requirement and postcondition it becomes [REL-3].
    pub(super) clause: NodePath,
    /// The binder's origin, the source candidate of every selector the
    /// invariant's postconditions carry.
    pub(super) binder: crate::SourceOrigin,
}

impl<'unit> Checker<'_, 'unit> {
    /// Forms the type invariants of every struct with no parameters, before
    /// any function is checked, so that each callable that takes or returns
    /// the struct has them as implicit clauses, and judges where each struct
    /// may declare its own [REL-5].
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
            let generic = tree
                .first_child_with(template.node, Production::Generics)?
                .is_some();
            if tree.has_fixed(template.node, FixedTerminal::Opaque)? {
                return self.types.declarations.misplaced_invariant(
                    first,
                    SemanticIssueKind::InvalidTypeInvariant {
                        reason: "its struct is opaque",
                        mechanical_fix: DROP_OPAQUE,
                    },
                );
            }
            for field in tree.children_with(template.node, Production::Field)? {
                if tree.has_fixed(field, FixedTerminal::Public)?
                    && !tree.has_fixed(field, FixedTerminal::Readonly)?
                {
                    let name = tree
                        .direct_token_with(field, crate::TerminalPredicate::Identifier)?
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    return self.types.declarations.misplaced_invariant(
                        field,
                        SemanticIssueKind::TypeInvariantWritableField {
                            field: String::from_utf8_lossy(tree.token_bytes(name)?).into_owned(),
                            mechanical_fix: super::repairs::INVARIANT_FIELD_READONLY,
                        },
                    );
                }
            }
            self.distinct_invariant_names(&invariants)?;
            if generic {
                continue;
            }
            let nominal = self
                .types
                .source_nominal_instance(template.declaration, &GenericSubstitution::default())
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let formed = self.form_invariants(check_context, &template, &invariants, nominal)?;
            self.types.type_invariants.insert(nominal, formed);
        }
        Ok(())
    }

    /// Forms `invariants`, those of the struct `template` declares, over a
    /// value of its instance `nominal`, and judges what each reads and whether
    /// one can hold with the others. The answer is those whose reads have
    /// obligation records.
    fn form_invariants(
        &mut self,
        check_context: &CheckContext<'_>,
        template: &NominalTemplate,
        invariants: &[NodeId],
        nominal: NominalId,
    ) -> Result<Vec<TypeInvariantTemplate>, CheckStop> {
        let check_context = CheckContext {
            writing_module: self
                .types
                .declarations
                .resolved
                .declaration(template.declaration)
                .and_then(crate::DeclarationRecord::module),
            ..*check_context
        };
        let ty = CheckedType::Nominal(nominal);
        let mut recorded = Vec::with_capacity(invariants.len());
        for &invariant in invariants {
            let declarations = &self.types.declarations;
            let range = declarations
                .tree
                .first_child_with(invariant, Production::RangeClause)?;
            let clause = declarations.tree.path(invariant)?.clone();
            let binder =
                declarations.declaration_at(invariant, DeclarationRole::InvariantBinder)?;
            let selected = match range {
                Some(_) => Selected::Holder { ty, range: false },
                None => Selected::Value(ty),
            };
            let site = RelationSite {
                site: Site::TypeInvariant,
                check_context: &check_context,
                function: None,
                bindings: None,
                iterations: None,
                binder: Some((binder.id(), selected)),
            };
            let binder = binder.origin().clone();
            self.keep_invariant_name(TypeInvariantName {
                declaration: template.declaration,
                name: self.type_invariant_name(invariant, range)?,
                node: clause.clone(),
            });
            if self.form_relation(site, invariant, None)? == (Relation::Stated { recorded: true }) {
                recorded.push(TypeInvariantTemplate { clause, binder });
            }
        }
        self.types
            .judge_invariant_reads(template.node, invariants, nominal)?;
        Ok(recorded)
    }

    /// The name `invariant` declares, whose range clause is `range`.
    fn type_invariant_name(
        &self,
        invariant: NodeId,
        range: Option<NodeId>,
    ) -> Result<String, CheckStop> {
        let role = if range.is_some() {
            DeclarationRole::RangeFact
        } else {
            DeclarationRole::TypeInvariantName
        };
        let declaration = self
            .types
            .declarations
            .declaration_at(range.unwrap_or(invariant), role)?;
        Ok(declaration.spelling().to_owned())
    }

    /// Refuses two of a struct's `invariants` with one name [REL-5].
    fn distinct_invariant_names(&self, invariants: &[NodeId]) -> Result<(), CheckStop> {
        let mut names = HashSet::with_capacity(invariants.len());
        for &invariant in invariants {
            let range = self
                .types
                .declarations
                .tree
                .first_child_with(invariant, Production::RangeClause)?;
            if !names.insert(self.type_invariant_name(invariant, range)?) {
                return self.types.declarations.misplaced_invariant(
                    invariant,
                    SemanticIssueKind::InvalidTypeInvariant {
                        reason: "another type invariant of its struct has its name",
                        mechanical_fix: RENAME_THE_INVARIANT,
                    },
                );
            }
        }
        Ok(())
    }

    /// [REL-3, FN-2] forms the invariants of each generic struct at every
    /// instance known so far and not formed yet. The table is filled before
    /// any function's sources are formed, and the judgments read them there:
    /// they have no records. The struct's own symbolic instance is among the
    /// instances, so a form refused there is rejected whatever instances the
    /// unit has; one refused at a concrete instance is inactive there [REL-3].
    pub(super) fn form_generic_invariants(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        for template_index in 0..self.types.nominal_templates.len() {
            let template = &self.types.nominal_templates[template_index];
            let tree = &self.types.declarations.tree;
            if template.role != DeclarationRole::Struct
                || tree
                    .first_child_with(template.node, Production::Generics)?
                    .is_none()
            {
                continue;
            }
            let invariants = tree.children_with(template.node, Production::TypeInvariant)?;
            if invariants.is_empty() {
                continue;
            }
            let instances = self
                .types
                .nominals_by_declaration
                .get(&template.declaration);
            let unformed = {
                let contracts = self
                    .types
                    .contracts
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner);
                instances
                    .into_iter()
                    .flatten()
                    .map(|instance| instance.id)
                    .filter(|nominal| contracts.invariants(*nominal).len() != invariants.len())
                    .collect::<Vec<_>>()
            };
            let template = template.clone();
            for nominal in unformed {
                self.form_invariants(check_context, &template, &invariants, nominal)?;
            }
        }
        Ok(())
    }

    /// Whether an own or reference parameter's declared type,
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

    /// [REL-3] the requirements a callable's type invariants add after its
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
                requirements.extend(self.type_invariant_requirements(nominal, ordinal));
            }
        }
        Ok(requirements)
    }

    /// Whether the build supplies a callable's definition, as it does
    /// for a [PRE-1] declaration and a [PRE-2] host function, so that no
    /// Whitefoot body proves a postcondition against it [SCOPE-3].
    pub(super) fn supplied_definition(
        &self,
        signature: &FunctionSignature,
    ) -> Result<bool, CheckStop> {
        self.types.supplied_definition(signature)
    }

    /// Each type invariant of `nominal` over the parameter at `ordinal`, or over
    /// its referent, as a requirement.
    pub(super) fn type_invariant_requirements(
        &self,
        nominal: NominalId,
        ordinal: u32,
    ) -> Vec<CheckedRequirement> {
        self.types
            .type_invariants
            .get(&nominal)
            .into_iter()
            .flatten()
            .map(|invariant| CheckedRequirement {
                clause: invariant.clause.clone(),
                subject: Some(ordinal),
            })
            .collect()
    }

    /// Each variant field of an own enum type that holds a struct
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

    /// [REL-3] the requirements an own parameter of enum type adds: each
    /// type invariant of each struct one of its variant fields holds,
    /// restricted to a value holding that variant, in parameter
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
                    });
                }
            }
        }
        Ok(requirements)
    }

    /// [REL-3] each type invariant a callable's boundary promises after its
    /// written postconditions: over the exit state of each reference
    /// parameter whose row writes it, then over each result ordinal, each
    /// with the invariant, its subject and a selector of every explicit
    /// return. Each position's type is the instance's [FN-2]. A callable
    /// whose definition the build supplies promises none, since no body
    /// proves them: `take_back` at a struct with type invariants hands out
    /// a storage element nothing checked.
    pub(super) fn type_invariant_postconditions(
        &self,
        function: &FunctionSignature,
    ) -> Result<Vec<CheckedPostcondition>, CheckStop> {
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
                subjects.push((nominal, Some(ordinal), 0, None));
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
            subjects.push((nominal, None, ordinal, None));
        }
        for (ordinal, result) in function.results.iter().enumerate() {
            if result.mode != CheckedMode::Own {
                continue;
            }
            let ordinal =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            for (route, payload) in self.invariant_payload_routes(result.ty)? {
                subjects.push((payload, None, ordinal, Some(route)));
            }
        }
        let mut postconditions = Vec::new();
        for (nominal, exit_parameter, result_ordinal, route) in subjects {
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
                postconditions.push(CheckedPostcondition {
                    selector,
                    exit_parameter,
                });
            }
        }
        Ok(postconditions)
    }

    /// The records of the type invariants a value of type `ty` owes at one
    /// place: each its struct declares, where a construction builds the value
    /// or an atomic statement's block leaves it [INV-2].
    pub(super) fn carried_invariants(&self, ty: CheckedType) -> Vec<CheckedCallRequirement> {
        let CheckedType::Nominal(nominal) = ty else {
            return Vec::new();
        };
        self.types
            .type_invariants
            .get(&nominal)
            .into_iter()
            .flatten()
            .map(|invariant| CheckedCallRequirement {
                requires_clause: invariant.clause.clone(),
                subject: None,
            })
            .collect()
    }

    /// Whether the unit's contract table has an invariant that values of `ty`
    /// carry, one without records included.
    pub(super) fn carries_invariants(&self, ty: CheckedType) -> bool {
        let CheckedType::Nominal(nominal) = ty else {
            return false;
        };
        let contracts = self
            .types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        contracts
            .invariants(nominal)
            .iter()
            .any(|invariant| !invariant.inactive)
    }
}

impl Checker<'_, '_> {
    /// [REL-3] each struct construction a `const` initializer writes owes
    /// its struct's type invariants over the written field values, which
    /// decide it exactly. Each is judged
    /// over the constructed value [REL-3], whose type is within the carrying
    /// limit [INV-2]. Judged once the invariants are formed, since an
    /// invariant may name a constant.
    pub(super) fn judge_constant_invariants(&self, items: &[NodeId]) -> Result<(), CheckStop> {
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
            self.types.judge_constructions(value_node, constant)?;
        }
        Ok(())
    }
}

impl TypeContext<'_> {
    /// [REL-3, INV-2] what the constructions `constant`'s declaration writes at
    /// `node`, its `cvalue`, owe, nested ones first. A
    /// `cvalue` that names another constant writes none: that constant's
    /// declaration judged its own.
    fn judge_constructions(
        &self,
        node: NodeId,
        constant: &CheckedConstant,
    ) -> Result<(), CheckStop> {
        let mut constructions = Vec::new();
        // A limit is met after what the constructions before it owe.
        let limited =
            self.constructions(node, &constant.value, &mut Vec::new(), &mut constructions);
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
        let written = self
            .declarations
            .tree
            .children_with(node, Production::Cvalue)?;
        let (values, selects) = match value {
            CheckedValue::Struct { fields, .. } => (fields, None),
            CheckedValue::Array { elements, .. } => (elements, None),
            CheckedValue::Enum {
                variant, fields, ..
            } => (fields, Some(*variant)),
            _ => return Ok(()),
        };
        let part = |ordinal: u32| match (value, selects) {
            (_, Some(variant)) => Part::Payload {
                variant,
                field: ordinal,
            },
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
        if let CheckedValue::Struct {
            ty: CheckedType::Nominal(nominal),
            ..
        } = value
        {
            let contracts = self
                .contracts
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if contracts
                .invariants(*nominal)
                .iter()
                .any(|invariant| !invariant.inactive)
            {
                listed.push((
                    node,
                    Constructed {
                        path: path.clone(),
                        nominal: *nominal,
                    },
                ));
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
        let contracts = self
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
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
        let judged = constant::judge(
            (&form, self_call::ALONE, &callees),
            &contracts,
            types,
            declaration,
            constructed,
        );
        let Ok(owing) = judged else {
            return self
                .declarations
                .unsupported(crate::UnsupportedSemanticFeature::UnjudgedClause, node);
        };
        let Some(Owing {
            constructed,
            invariant,
            found,
        }) = owing
        else {
            return Ok(());
        };
        let at = *nodes
            .get(constructed)
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        let disposition = match found {
            Found::Not(Outcome::Refuted) => crate::DerivedDisposition::Refuted,
            Found::Not(Outcome::OverCeiling(Ceiling::Atoms)) => {
                crate::DerivedDisposition::OverAtoms
            }
            Found::Not(Outcome::OverCeiling(Ceiling::Instances)) => {
                crate::DerivedDisposition::OverInstances
            }
            Found::Not(Outcome::Open { .. } | Outcome::Proved) => {
                crate::DerivedDisposition::Unproved
            }
            Found::Unformed => {
                return self
                    .declarations
                    .unsupported(crate::UnsupportedSemanticFeature::UnjudgedClause, at);
            }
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

impl TypeContext<'_> {
    /// Whether the build supplies a callable's definition, as it does
    /// for a [PRE-1] declaration and a [PRE-2] host function [SCOPE-3].
    pub(super) fn supplied_definition(
        &self,
        signature: &FunctionSignature,
    ) -> Result<bool, CheckStop> {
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
