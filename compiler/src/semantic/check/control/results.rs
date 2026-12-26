use crate::semantic::check::CheckContext;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::collections::{HashMap, HashSet};

use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, FixedTerminal, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::super::model::{
    BindingId, CheckedMode, CheckedNominalKind, CheckedProjectedDrop, CheckedStatement,
    CheckedType, PropagationContext,
};
use super::super::{CheckStop, Checker, LocalBinding, PreludeType, TypedExpression};
use super::{ControlScope, StatementResult};

// [DIAG-1] the return position asks TYPE-7's implicit read before the
// operand's OWN-1 spelling judgments because TYPE-7 is defined first.
const _: () = assert!(
    SemanticRule::Type7.definition_rank() < SemanticRule::Own1.definition_rank(),
    "check_return_implicit_read precedes the operand's OWN-1 judgments"
);

/// The consumed place of a destructuring consume, as its repairs name it.
pub(super) struct ConsumedPlace {
    /// Whether it names owned storage directly, so that its parts can move
    /// out [OWN-1, WIN-3].
    pub(super) owned: bool,
    /// The place as a read of it is written [TYPE-7].
    pub(super) spelling: String,
}

impl<'unit> Checker<'_, 'unit> {
    /// Checks `let (a, b) = f(...);` [GRAM-4, TYPE-5, CALL-4].
    ///
    /// The call is evaluated once; binder i is an ordinary fresh `let`
    /// binding of result ordinal i, at that ordinal's declared type and mode.
    pub(super) fn check_destructuring_let(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        call: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        counters: &mut super::ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let declarations = self
            .types
            .declarations
            .declarations_at(node, crate::DeclarationRole::Let)?
            .iter()
            .map(|declaration| (declaration.id(), declaration.spelling().to_owned()))
            .collect::<Vec<_>>();
        let value = self.check_call(context, call, bindings, scope.loops.len())?;
        let Some(nominal) = self.types.result_list_of(&value) else {
            return self
                .types
                .result_list_shape_rejection(call, declarations.len(), &value);
        };
        let ordinals = self.types.result_list_ordinals(nominal)?;
        if ordinals.len() != declarations.len() {
            return self
                .types
                .result_list_shape_rejection(call, declarations.len(), &value);
        }
        let mut binder_ids = Vec::with_capacity(ordinals.len());
        for ((declaration_id, spelling), ty) in declarations.into_iter().zip(ordinals) {
            let binding = Checker::allocate_binding(counters.next_binding)?;
            counters.binding_names.push(spelling);
            if bindings
                .insert(
                    declaration_id,
                    LocalBinding {
                        binding,
                        declaration: declaration_id,
                        mode: CheckedMode::Own,
                        ty,
                        live: true,
                        loop_depth: scope.loops.len(),
                        compiler_updated: false,
                        read_only_state: false,
                        reference: None,
                        refinement_witnesses: Vec::new(),
                        handle_watch: None,
                        call_value: false,
                    },
                )
                .is_some()
            {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            }
            binder_ids.push((
                binding,
                ty,
                u32::try_from(binder_ids.len())
                    .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            ));
        }
        Ok(Checker::continuing_statement(
            CheckedStatement::DestructuringLet {
                node_path: self.types.declarations.tree.path(node)?.clone(),
                bindings: binder_ids,
                // [CALL-4] a result list binds every ordinal, so there is no
                // covered ordinal and no derived release here.
                covered: Vec::new(),
                nominal,
                value: value.expression,
            },
            value.effects,
        ))
    }

    /// Checks struct destructuring [GRAM-4, PROV-6]. Copy operands stay
    /// live; an explicit move consumes an affine or linear operand whole.
    pub(super) fn check_destructuring_consume(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        place: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        counters: &mut super::ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let usage =
            self.types
                .declarations
                .use_at(check_context, node, LexicalUseRole::Construct)?;
        let written = usage.spelling().to_owned();
        // [TYPE-2] an opaque struct has no usable constructor, and a
        // destructuring `let_stmt` whose TYPEID names one is that rule's hard
        // error at the complete statement. This includes all four storage
        // shapes and the cell [TYPE-9, PRE-1], before any judgment of the
        // attempted consumed place.
        let opaque_repair = match usage.target() {
            ResolvedTarget::Source { declaration, .. } => {
                if self.types.is_opaque_struct_declaration(declaration)? {
                    Some(
                        super::super::repairs::opaque_struct_taken_apart(
                            self.types.opaque_struct_kind(declaration)?,
                            self.types
                                .declarations
                                .consumed_place(check_context, place, bindings)?
                                .owned,
                            self.types.declarations.rule_set(),
                        )
                        .to_owned(),
                    )
                } else {
                    None
                }
            }
            ResolvedTarget::Container(id) => {
                let nominal = crate::container_nominal(id)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                Some(if nominal.shape == crate::ContainerShape::Box {
                    self.types
                        .cell_taken_apart_repair(check_context, node, place, bindings)?
                } else {
                    self.types
                        .storage_taken_apart_repair(check_context, node, place, bindings)?
                })
            }
            _ => None,
        };
        if let Some(mechanical_fix) = opaque_repair {
            return self.types.declarations.issue_node(
                SemanticRule::Type2,
                node,
                SemanticIssueKind::OpaqueDestructuring {
                    nominal: written,
                    mechanical_fix,
                },
            );
        }
        let source_declaration = match usage.target() {
            ResolvedTarget::Source { declaration, .. } => declaration,
            _ => {
                return self
                    .types
                    .declarations
                    .destructuring_shape_rejection(node, &written);
            }
        };
        let explicit_move = self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::Move)?;
        let value = self.check_consumed_place(
            context,
            node,
            place,
            bindings,
            scope.loops.len(),
            explicit_move,
        )?;
        if self.types.declarations.names_run(value.mode) {
            return self
                .types
                .declarations
                .destructuring_shape_rejection(node, &written);
        }
        if value.mode != CheckedMode::Own {
            // The draft's [TYPE-7] condition 1: a bare reference stands where
            // a value of its referent type is required.
            if self.types.declarations.rule_set() == crate::RuleSet::Draft {
                let selected = self
                    .types
                    .declarations
                    .consumed_place(check_context, place, bindings)?
                    .spelling;
                let copy = self.types.is_copy_type(check_context, value.expression.ty())?;
                return self.types.declarations.issue_node(
                    SemanticRule::Type7,
                    place,
                    SemanticIssueKind::MissingDereference {
                        mechanical_fix: if explicit_move {
                            self.moved_reference_repair(
                                check_context,
                                place,
                                value.expression.ty(),
                            )?
                        } else {
                            super::super::repairs::writer_references::destructured_referent(&selected, copy)
                        },
                    },
                );
            }
            return self.types.declarations.issue_node(
                SemanticRule::Own1,
                node,
                self.ownership_issue(
                    context.check_context,
                    place,
                    value.expression.ty(),
                    false,
                    Some(value.mode),
                    Some("destructure an own-mode value; a borrow owns nothing to take apart".to_owned()),
                )?,
            );
        }
        let CheckedType::Nominal(nominal) = value.expression.ty() else {
            return self
                .types
                .declarations
                .destructuring_shape_rejection(node, &written);
        };
        if !self
            .types
            .nominal_instantiates(nominal, source_declaration)?
        {
            return self
                .types
                .declarations
                .destructuring_shape_rejection(node, &written);
        }
        let fields = match &self.types.nominal(nominal)?.kind {
            CheckedNominalKind::Struct { fields } => fields.clone(),
            _ => {
                return self
                    .types
                    .declarations
                    .destructuring_shape_rejection(node, &written);
            }
        };
        let list = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::FieldbindList)?;
        // [GRAM-8] the binder list whose names fail is the rejection's site.
        let site = list.unwrap_or(node);
        let binders = match list {
            Some(list) => self
                .types
                .declarations
                .tree
                .children_with(list, Production::Fieldbind)?,
            None => Vec::new(),
        };
        // [GRAM-4] the rest marker is the statement's own `..` token. The
        // consumed `place` carries none: a range step spells its `..` inside
        // a `psuffix`, which is not a direct token of this statement.
        let rest = self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::DotDot)?;
        if !rest && binders.len() != fields.len() {
            return self
                .types
                .declarations
                .invalid_destructuring_fields(&written, &fields, site);
        }
        let mut binder_ids = Vec::with_capacity(fields.len());
        let mut cursor = 0_usize;
        let mut covered = Vec::new();
        for written_binder in binders {
            let spelling = self
                .types
                .declarations
                .deferred_use_at(written_binder, crate::DeferredUseRole::MatchField)?
                .spelling()
                .to_owned();
            // [GRAM-10] every written field name is written exactly once in
            // declared order, so the next one is found at or after the field
            // the previous binder took. A missing, extra, repeated,
            // misspelled, or out-of-order name leaves no field here.
            let Some(offset) = fields[cursor..]
                .iter()
                .position(|field| field.name == spelling)
            else {
                return self.types.declarations.invalid_destructuring_fields(
                    &written,
                    &fields,
                    site,
                );
            };
            if offset > 0 && !rest {
                return self.types.declarations.invalid_destructuring_fields(
                    &written,
                    &fields,
                    site,
                );
            }
            covered.extend(cursor..cursor.saturating_add(offset));
            let ordinal = cursor
                .checked_add(offset)
                .ok_or(SemanticCompilerFailure::CounterOverflow)?;
            let field = fields
                .get(ordinal)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            // [MOD-5] outside the declaring module a destructuring consume
            // binds only published fields; `..` covers the rest.
            self.types.reject_inaccessible_field(
                check_context,
                nominal,
                None,
                ordinal,
                &field.name,
                written_binder,
            )?;
            let declaration = self
                .types
                .declarations
                .declaration_at(written_binder, crate::DeclarationRole::Let)?;
            let binding = Checker::allocate_binding(counters.next_binding)?;
            counters
                .binding_names
                .push(declaration.spelling().to_owned());
            if bindings
                .insert(
                    declaration.id(),
                    LocalBinding {
                        binding,
                        declaration: declaration.id(),
                        mode: CheckedMode::Own,
                        ty: field.ty,
                        live: true,
                        loop_depth: scope.loops.len(),
                        compiler_updated: false,
                        read_only_state: false,
                        reference: None,
                        refinement_witnesses: Vec::new(),
                        handle_watch: None,
                        call_value: false,
                    },
                )
                .is_some()
            {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            }
            binder_ids.push((
                binding,
                field.ty,
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            ));
            cursor = ordinal
                .checked_add(1)
                .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        }
        if cursor < fields.len() {
            if !rest {
                return self
                    .types
                    .declarations
                    .invalid_destructuring_fields(&written, &fields, site);
            }
            covered.extend(cursor..fields.len());
        }
        let covered = self
            .types
            .covered_field_releases(check_context, (place, node), &fields, &covered)?;
        Ok(Checker::continuing_statement(
            CheckedStatement::DestructuringLet {
                node_path: self.types.declarations.tree.path(node)?.clone(),
                bindings: binder_ids,
                covered,
                nominal,
                value: value.expression,
            },
            value.effects,
        ))
    }

    /// Checks `return e1, ..., en;` in a declaration that writes an ordered
    /// result list [GRAM-2, GRAM-4, FN-1, CALL-4].
    ///
    /// Expression i produces result ordinal i under exactly the ordinary
    /// return judgment for that ordinal's written `rtype`, and the statement
    /// hands back the one result-list value carrying them in written order.
    /// Nothing below this point sees a second return shape.
    pub(super) fn check_result_list_return(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let nominal = function
            .result_list
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let expressions = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Expr)?;
        let mut fields = Vec::with_capacity(expressions.len());
        let mut effects = super::super::EffectSet::NONE;
        for (expression_node, declared) in expressions.iter().zip(&function.results) {
            // The active rules cite FN-1 for a reference written here.
            if self.types.declarations.rule_set() == crate::RuleSet::Draft {
                self.check_return_implicit_read(
                    context,
                    *expression_node,
                    declared.ty,
                    bindings,
                )?;
            }
            let value =
                self.check_expression(context, *expression_node, bindings, scope.loops.len())?;
            // [FN-1] the draft forms no return candidate for a reference.
            if self.types.declarations.rule_set() == crate::RuleSet::Draft {
                self.types
                    .declarations
                    .reject_escaping_reference(&value, *expression_node)?;
            }
            if value.expression.ty() != declared.ty || value.mode != CheckedMode::Own {
                return Err(CheckStop::source_issue(crate::SemanticIssue {
                    rule: SemanticRule::Fn1,
                    location: crate::SemanticLocation::SourceNode(
                        self.types.declarations.tree.path(node)?.clone(),
                        self.types.declarations.tree.coordinate(*expression_node)?,
                    ),
                    kind: SemanticIssueKind::ReturnMismatch,
                    request: None,
                    further: Vec::new(),
                    unformed: None,
                }));
            }
            // [REF-3] a result ordinal is owned, so a reference written at
            // one is the escape violation itself.
            self.types
                .declarations
                .reject_escaping_reference(&value, *expression_node)?;
            effects = effects.union(value.effects);
            fields.push(value.expression);
        }
        let node_path = self.types.declarations.tree.path(node)?.clone();
        Ok(StatementResult {
            statement: CheckedStatement::Return {
                node_path: node_path.clone(),
                // A result list is a compiler-owned nominal, which declares
                // no type invariant [TYPE-11].
                value: super::super::super::model::CheckedExpression::ConstructStruct {
                    carrier: node_path,
                    nominal,
                    fields,
                    invariants: Vec::new(),
                    invariant_arguments: Vec::new(),
                },
                drops: self.types.live_affine_drops(
                    check_context,
                    bindings,
                    &HashSet::new(),
                    node,
                )?,
            },
            can_continue: false,
            effects,
            all_paths_deliver: true,
            direct_give: false,
            give_states: Vec::new(),
            loop_transfers: Vec::new(),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_propagate_let(
        &mut self,
        context: FunctionContext<'_, '_>,
        let_statement: NodeId,
        propagate: NodeId,
        declaration: DeclarationId,
        binding: BindingId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let expression_node = self
            .types
            .declarations
            .tree
            .first_child_with(propagate, Production::Expr)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        // [TYPE-5] a `propagate_let_rhs` binder is derived from the
        // propagated Ok payload [ERR-3], so the operand carries no
        // expectation and the payload is read off its Result type below.
        let value = self.check_expression(context, expression_node, bindings, scope.loops.len())?;
        // [REF-1] a reference variable denotes the reference, and the storage
        // it names is reached only through `^`, so a bare holder written
        // here is that missing step. A `Box` is not one of these at v0.60:
        // its content is the ordinary field `inner` [TYPE-9], so a `Box`
        // operand is [ERR-3]'s own wrong-operand rejection below, and so is a
        // reference that is no implicit read.
        if self.types.declarations.is_no_implicit_read(&value) {
            return self.invalid_propagation(propagate, function.result, &value, false);
        }
        if value.mode != CheckedMode::Own {
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                expression_node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "write `holder^`".to_owned(),
                },
            );
        }
        // [ERR-3] propagation is a consuming context, and [OWN-1] admits a
        // consume only for a place rooted in a live own-mode binding, which a
        // place written under a `^` is not.
        if !self
            .types
            .is_copy_type(check_context, value.expression.ty())?
            && self
                .types
                .declarations
                .operand_is_written_under_deref(expression_node)?
        {
            return self.types.declarations.issue_node(
                SemanticRule::Own1,
                expression_node,
                SemanticIssueKind::MoveThroughReference {
                    mechanical_fix: super::super::references::OWN1_ROOTED_CONSUME,
                },
            );
        }
        let CheckedType::Nominal(result_nominal) = value.expression.ty() else {
            return self.invalid_propagation(
                propagate,
                function.result,
                &value,
                false,
            );
        };
        let Some(PreludeType::Result(ok_type, error_type)) =
            self.types.prelude_type(result_nominal)
        else {
            return self.invalid_propagation(
                propagate,
                function.result,
                &value,
                false,
            );
        };
        let CheckedType::Nominal(return_nominal) = function.result else {
            return self.invalid_propagation(
                propagate,
                function.result,
                &value,
                true,
            );
        };
        let Some(PreludeType::Result(_, return_error_type)) =
            self.types.prelude_type(return_nominal)
        else {
            return self.invalid_propagation(
                propagate,
                function.result,
                &value,
                true,
            );
        };
        if error_type != return_error_type {
            return self.invalid_propagation(
                propagate,
                function.result,
                &value,
                true,
            );
        }
        let error_drops =
            self.types
                .live_affine_drops(check_context, bindings, &HashSet::new(), propagate)?;
        if bindings
            .insert(
                declaration,
                LocalBinding {
                    binding,
                    declaration,
                    mode: CheckedMode::Own,
                    ty: ok_type,
                    live: true,
                    loop_depth: scope.loops.len(),
                    compiler_updated: false,
                    read_only_state: false,
                    reference: None,
                    refinement_witnesses: Vec::new(),
                    handle_watch: None,
                    call_value: false,
                },
            )
            .is_some()
        {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(Checker::continuing_statement(
            CheckedStatement::PropagateLet {
                node_path: self.types.declarations.tree.path(let_statement)?.clone(),
                binding,
                scrutinee: value.expression,
                result_nominal,
                return_nominal,
                ok_type,
                error_type,
                error_drops,
                context: PropagationContext {
                    function: function.name.clone(),
                    node_path: self.types.declarations.tree.path(propagate)?.clone(),
                },
            },
            value.effects,
        ))
    }

    fn invalid_propagation<ResultValue>(
        &self,
        node: NodeId,
        enclosing_return: CheckedType,
        operand: &TypedExpression,
        operand_is_result: bool,
    ) -> Result<ResultValue, CheckStop> {
        let enclosing_return_type = self.types.checked_type_name(enclosing_return)?;
        let operand_type = if self.types.declarations.is_no_implicit_read(operand) {
            self.types
                .checked_value_name(operand.mode, operand.expression.ty())?
        } else {
            self.types.checked_type_name(operand.expression.ty())?
        };
        let mechanical_fix = super::super::repairs::writer_operations::propagation_repair(
            &enclosing_return_type,
            &operand_type,
            operand_is_result,
        );
        self.types.declarations.issue_node(
            SemanticRule::Err3,
            node,
            SemanticIssueKind::InvalidPropagation {
                enclosing_return_type,
                operand_type,
                mechanical_fix,
            },
        )
    }
}

impl<'unit> TypeContext<'unit> {
    /// The result-list nominal a checked value carries, when it is one
    /// [GRAM-2, CALL-4].
    ///
    /// A destructuring binder list and a `set` target list are the two places
    /// that name a callee's result ordinals again, and both ask this one
    /// question of the value in front of them rather than of the callee's
    /// spelling or of the statement's shape.
    pub(super) fn result_list_of(
        &self,
        value: &super::super::TypedExpression,
    ) -> Option<crate::NominalId> {
        let CheckedType::Nominal(nominal) = value.expression.ty() else {
            return None;
        };
        (value.mode == CheckedMode::Own
            && self
                .result_list_nominals
                .values()
                .any(|other| *other == nominal))
        .then_some(nominal)
    }
    /// The declared result ordinals of a result-list nominal, in written
    /// order.
    pub(super) fn result_list_ordinals(
        &self,
        nominal: crate::NominalId,
    ) -> Result<Vec<CheckedType>, CheckStop> {
        match &self.nominal(nominal)?.kind {
            CheckedNominalKind::Struct { fields } => {
                Ok(fields.iter().map(|field| field.ty).collect())
            }
            _ => Err(SemanticCompilerFailure::InvalidResolution.into()),
        }
    }
    /// The [TYPE-5] rejection a binder or target list receives when its
    /// right-hand side does not produce exactly that many result ordinals.
    pub(super) fn result_list_shape_rejection<T>(
        &self,
        call: NodeId,
        written: usize,
        value: &super::super::TypedExpression,
    ) -> Result<T, CheckStop> {
        self.declarations.issue_node(
            SemanticRule::Type5,
            call,
            SemanticIssueKind::type_mismatch(
                format!("an ordered result list of {written} results"),
                self.checked_value_name(value.mode, value.expression.ty())?,
            ),
        )
    }
    /// [WIN-3, STOR-3] the compiler-derived release of every field a final
    /// `..` covers.
    ///
    /// The owner ceases to exist at the statement, so each covered field's
    /// own release action runs there. A covered field that is linear has no
    /// such action: it is a remaining linear part of a consumed owner, which
    /// is [WIN-3]'s hard error at the complete consumed `place`, and under the
    /// draft [PROV-7]'s at the destructuring that covers it.
    fn covered_field_releases(
        &self,
        check_context: &CheckContext<'_>,
        (place, destructuring): (NodeId, NodeId),
        fields: &[super::super::super::model::CheckedField],
        covered: &[usize],
    ) -> Result<Vec<CheckedProjectedDrop>, CheckStop> {
        let mut releases = Vec::new();
        for ordinal in covered {
            let field = fields
                .get(*ordinal)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            if self
                .linear_release_obligation(check_context, field.ty)?
                .is_some()
            {
                return self.declarations.issue_node(
                    self.declarations.cited(SemanticRule::Win3, SemanticRule::Prov7),
                    self.declarations.rule_set().select(place, destructuring),
                    SemanticIssueKind::InvalidElementMove {
                        mechanical_fix:
                            "take it in the same destructuring: let N(f: a, ..) = move v;",
                    },
                );
            }
            let ordinal =
                u32::try_from(*ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            for (path, ty) in self.drop_paths(check_context, field.ty, vec![ordinal])? {
                releases.push(CheckedProjectedDrop { fields: path, ty });
            }
        }
        Ok(releases)
    }
    /// [TYPE-2, TYPE-9] read the storage shape's fields with the names the
    /// rejected statement binds, retaining the consumed place's spelling.
    /// The non-judging type oracle and the measure table select only fields
    /// the actual operand has, so TYPE-2 still precedes the place's judgments.
    fn storage_taken_apart_repair(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        place: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<String, CheckStop> {
        let mut fields = Vec::new();
        if let Some(list) = self
            .declarations
            .tree
            .first_child_with(node, Production::FieldbindList)?
        {
            for binder in self
                .declarations
                .tree
                .children_with(list, Production::Fieldbind)?
            {
                let field = self
                    .declarations
                    .deferred_use_at(binder, crate::DeferredUseRole::MatchField)?
                    .spelling()
                    .to_owned();
                let name = self
                    .declarations
                    .declaration_at(binder, crate::DeclarationRole::Let)?
                    .spelling()
                    .to_owned();
                fields.push((field, name));
            }
        }
        let consumed = self
            .declarations
            .consumed_place(check_context, place, bindings)?;
        let measured = match self.place_selected_kind(check_context, place, bindings) {
            Ok(Some(super::super::types::SelectedPlaceType::Value(ty))) => ty.measured(),
            Ok(_) | Err(CheckStop::Unsupported(_)) => None,
            Err(stop) => return Err(stop),
        };
        let readable = fields.iter().all(|(field, _)| {
            measured.is_some_and(|kind| {
                super::super::types::measure_named(field).is_some_and(|measure| {
                    !matches!(
                        measure.cell(kind),
                        super::super::super::model::MeasureCell::Absent
                    )
                })
            })
        });
        Ok(super::super::repairs::storage_taken_apart(
            &consumed.spelling,
            readable.then_some(fields.as_slice()),
        ))
    }

    /// [TYPE-2, TYPE-9] the repair of a destructuring consume that names
    /// `Box`: how the statement reaches the content instead, which turns on
    /// what the consumed cell holds and on whether the place owns it. The
    /// cell is typed by the oracle that reads declared types without judging
    /// the use, so the refusal still precedes every judgment of the consumed
    /// place.
    fn cell_taken_apart_repair(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        place: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<String, CheckStop> {
        use super::super::repairs::{CellContent, cell_taken_apart, fresh_repair_name};
        let binder = match self
            .declarations
            .tree
            .first_child_with(node, Production::FieldbindList)?
        {
            Some(list) => match self
                .declarations
                .tree
                .children_with(list, Production::Fieldbind)?
                .first()
            {
                Some(&written) => Some(
                    self.declarations
                        .declaration_at(written, crate::DeclarationRole::Let)?
                        .spelling()
                        .to_owned(),
                ),
                None => None,
            },
            None => None,
        };
        // A range reference selects a run, never one cell [REF-4].
        let operand = match self.place_selected_kind(check_context, place, bindings) {
            Ok(Some(super::super::types::SelectedPlaceType::Value(ty))) => Some(ty),
            Ok(_) | Err(CheckStop::Unsupported(_)) => None,
            Err(stop) => return Err(stop),
        };
        let content = match operand {
            Some(ty) => self.box_content(ty)?,
            None => None,
        };
        let consumed = self
            .declarations
            .consumed_place(check_context, place, bindings)?;
        // [OWN-1, WIN-3] nothing moves out of a cell a reference or an element
        // reaches, so there a content that is not read as a copy is used in
        // place. A runtime-capacity content is never a binding's value,
        // whatever its elements [TYPE-9].
        let content = match content {
            Some(CheckedType::Window { capacity: None, .. }) => Some(if consumed.owned {
                CellContent::RuntimeCapacity
            } else {
                CellContent::InPlace
            }),
            Some(CheckedType::Buffer { .. } | CheckedType::Segments { .. }) => {
                Some(if consumed.owned {
                    CellContent::FixedRuntimeCapacity
                } else {
                    CellContent::InPlace
                })
            }
            Some(ty) if self.is_copy_type(check_context, ty)? => Some(CellContent::Copy),
            Some(ty) if consumed.owned => Some(
                if self.linear_release_obligation(check_context, ty)?.is_some() {
                    CellContent::Linear
                } else {
                    CellContent::Owned
                },
            ),
            Some(_) => Some(CellContent::InPlace),
            None => match operand {
                Some(ty)
                    if consumed.owned
                        && self.linear_release_obligation(check_context, ty)?.is_some() =>
                {
                    Some(CellContent::LinearOperand)
                }
                _ => None,
            },
        };
        // Reserve complete inventories rather than ownership-live bindings:
        // moved locals still occupy their names, and a new let must not
        // collide with later locals, aliases or top-level declarations.
        let fresh_binder = if content == Some(CellContent::Linear) && binder.is_none() {
            fresh_repair_name("content", |name| {
                self.declarations
                    .resolved
                    .declarations()
                    .iter()
                    .any(|declaration| declaration.spelling() == name)
                    || self
                        .declarations
                        .resolved
                        .prelude_declarations()
                        .iter()
                        .any(|declaration| declaration.spelling() == name)
            })
        } else {
            String::new()
        };
        Ok(cell_taken_apart(
            content,
            &consumed.spelling,
            binder.as_deref(),
            &fresh_binder,
        ))
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// How the consumed place of a destructuring consume holds its value:
    /// `owned` when it names owned storage directly, with no reference and no
    /// element on its path, so that its parts can move out [OWN-1, WIN-3];
    /// and the spelling that reads it as a place, which steps through a
    /// reference variable followed by `^` [TYPE-7].
    pub(super) fn consumed_place(
        &self,
        check_context: &CheckContext<'_>,
        place: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<ConsumedPlace, CheckStop> {
        let spelling = self.tree.source_spelling(place)?;
        let pbase = self
            .tree
            .first_child_with(place, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let mut element = false;
        for suffix in self.tree.children_with(place, Production::Psuffix)? {
            element |= self.tree.subscript_offset(suffix)?.is_some();
        }
        if self.tree.place_has_dereference(place)? {
            return Ok(ConsumedPlace {
                owned: false,
                spelling,
            });
        }
        let reference = match self
            .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?
            .target()
        {
            ResolvedTarget::Source { declaration, .. } => bindings
                .get(&declaration)
                .is_some_and(|local| local.mode.is_reference()),
            _ => false,
        };
        if !reference {
            return Ok(ConsumedPlace {
                owned: !element,
                spelling,
            });
        }
        let root = self.tree.source_spelling(pbase)?;
        let rest = spelling.strip_prefix(root.as_str()).unwrap_or_default();
        Ok(ConsumedPlace {
            owned: false,
            spelling: format!("{root}^{rest}"),
        })
    }
    /// [TYPE-5] the destructuring consume's operand is not a value of the
    /// nominal struct type it writes.
    fn destructuring_shape_rejection<T>(
        &self,
        node: NodeId,
        written: &str,
    ) -> Result<T, CheckStop> {
        self.issue_node(
            SemanticRule::Type5,
            node,
            SemanticIssueKind::type_mismatch(
                format!("an own value of struct type {written}"),
                "a value of another type".to_owned(),
            ),
        )
    }
    /// [GRAM-10] the destructuring consume writes every declared field of its
    /// nominal exactly once, in declared order.
    fn invalid_destructuring_fields<T>(
        &self,
        written: &str,
        fields: &[super::super::super::model::CheckedField],
        node: NodeId,
    ) -> Result<T, CheckStop> {
        self.issue_node(
            self.cited(SemanticRule::Gram10, SemanticRule::Gram8),
            node,
            SemanticIssueKind::InvalidMatchFields {
                variant: written.to_owned(),
                declared_fields: fields.iter().map(|field| field.name.clone()).collect(),
            },
        )
    }
    /// Whether one written `expr` is a place with a reference suffix,
    /// which [REF-1] makes the storage a reference names rather than a place
    /// this function owns.
    fn operand_is_written_under_deref(&self, expression: NodeId) -> Result<bool, CheckStop> {
        let Some(atom) = self.tree.first_child_with(expression, Production::Atom)? else {
            return Ok(false);
        };
        let Some(place) = self.tree.first_child_with(atom, Production::Place)? else {
            return Ok(false);
        };
        Ok(self.tree.place_has_dereference(place)?)
    }
    /// [TYPE-7]'s implicit read at return position: a live borrow-mode
    /// binding used where the written `rtype` requires its referent
    /// value is rejected citing TYPE-7, and [FN-1] forms no candidate for
    /// that use. TYPE-7's definition precedes OWN-1's spelling judgments,
    /// so this same-node rejection event is cited first
    /// [DIAG-1, `SemanticRule::definition_rank`].
    ///
    /// A `Box` is not a reference [TYPE-7], so a cell returned where its
    /// content type is declared is not an implicit read at all: it is the
    /// ordinary [FN-1] return type mismatch, whose fix names the content's
    /// own field step `move holder.inner` [TYPE-9].
    ///
    /// Gives the returned atom where it is one for a result of type
    /// `required`.
    pub(super) fn return_implicit_read(
        &self,
        context: FunctionContext<'_, '_>,
        expression_node: NodeId,
        required: CheckedType,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Option<NodeId>, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        if function.result_mode != CheckedMode::Own {
            return Ok(None);
        }
        // An infix expression reads its operands as operands, not as the
        // returned value, so it has no implicit read at return position.
        let Some(atom) = self.tree.sole_expression_child(expression_node)? else {
            return Ok(None);
        };
        if self.tree.production(atom)? != Production::Atom {
            return Ok(None);
        }
        let Some(place) = self.tree.first_child_with(atom, Production::Place)? else {
            return Ok(None);
        };
        let Some(pbase) = self.tree.first_child_with(place, Production::Pbase)? else {
            return Ok(None);
        };
        if !self.tree.children(pbase)?.is_empty()
            || !self
                .tree
                .children_with(place, Production::Psuffix)?
                .is_empty()
        {
            return Ok(None);
        }
        let usage = self.use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
        let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::Value,
        } = usage.target()
        else {
            return Ok(None);
        };
        let Some(local) = bindings.get(&declaration) else {
            return Ok(None);
        };
        if !local.live || self.names_run(local.mode) {
            return Ok(None);
        }
        let implicit = local.mode != CheckedMode::Own && local.ty == required;
        Ok(implicit.then_some(atom))
    }
}
