mod conversions;
mod floating;
mod reinterpret;
pub(in crate::semantic::check) mod user;

use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::TypeContext;
use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::syntax::terminal::TerminalPredicate;
use crate::syntax::views::TruthOperation;
use crate::{
    DeclarationClass, DeclarationId, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule, UnsupportedSemanticFeature,
};

use super::super::super::model::{
    CheckedBooleanOperation, CheckedConversionMode, CheckedExpression, CheckedFloatOperation,
    CheckedIntegerArgument, CheckedIntegerArgumentSource, CheckedIntegerErrorClass,
    CheckedIntegerOperation, CheckedMode, CheckedNumericType, CheckedType,
};
use super::super::{
    CheckStop, Checker, EffectSet, FunctionSignature, LocalBinding, PreludeType, TypedExpression,
};

/// [OP-7] the conversion mode a named conversion call spells.
pub(in crate::semantic::check) fn conversion_mode(spelling: &str) -> Option<CheckedConversionMode> {
    Some(match spelling {
        "cvt" => CheckedConversionMode::Exact,
        "cvt.checked" => CheckedConversionMode::Checked,
        "cvt.defined" => CheckedConversionMode::Defined,
        "cvt.wrap" => CheckedConversionMode::Wrap,
        "cvt.nearest" => CheckedConversionMode::Nearest,
        _ => return None,
    })
}

/// [OP-7] the float row a named call spells.
pub(in crate::semantic) fn named_float_operation(spelling: &str) -> Option<CheckedFloatOperation> {
    floating::float_operation(spelling)
}

/// [OP-7] the integer row a named call spells; the infix spellings are
/// `DeclarationInventory::infix_operation`'s.
pub(in crate::semantic::check) fn named_integer_operation(
    spelling: &str,
) -> Option<CheckedIntegerOperation> {
    Some(match spelling {
        "iabs.wrap" => CheckedIntegerOperation::AbsoluteWrap,
        "iabs" => CheckedIntegerOperation::AbsoluteExact,
        "iabs.defined" => CheckedIntegerOperation::AbsoluteDefined,
        "iabs.checked" => CheckedIntegerOperation::AbsoluteChecked,
        "ineg.wrap" => CheckedIntegerOperation::NegateWrap,
        "ineg" => CheckedIntegerOperation::NegateExact,
        "ineg.defined" => CheckedIntegerOperation::NegateDefined,
        "ineg.checked" => CheckedIntegerOperation::NegateChecked,
        "iand" => CheckedIntegerOperation::BitAnd,
        "ior" => CheckedIntegerOperation::BitOr,
        "ixor" => CheckedIntegerOperation::BitXor,
        "inot" => CheckedIntegerOperation::BitNot,
        "ishl.wrap" => CheckedIntegerOperation::ShiftLeftWrap,
        "ishr.wrap" => CheckedIntegerOperation::ShiftRightWrap,
        "ishl" => CheckedIntegerOperation::ShiftLeftExact,
        "ishr" => CheckedIntegerOperation::ShiftRightExact,
        "ishl.defined" => CheckedIntegerOperation::ShiftLeftDefined,
        "ishr.defined" => CheckedIntegerOperation::ShiftRightDefined,
        "irotl" => CheckedIntegerOperation::RotateLeft,
        "irotr" => CheckedIntegerOperation::RotateRight,
        "ipopcount" => CheckedIntegerOperation::PopulationCount,
        "iclz" => CheckedIntegerOperation::LeadingZeros,
        "ictz" => CheckedIntegerOperation::TrailingZeros,
        "ibswap" => CheckedIntegerOperation::ByteSwap,
        "imulhi" => CheckedIntegerOperation::MultiplyHigh,
        "iadd.sat" => CheckedIntegerOperation::AddSaturating,
        "isub.sat" => CheckedIntegerOperation::SubtractSaturating,
        "imul.sat" => CheckedIntegerOperation::MultiplySaturating,
        "imin" => CheckedIntegerOperation::Minimum,
        "imax" => CheckedIntegerOperation::Maximum,
        _ => return None,
    })
}

/// [OP-7] the integer row an infix operator's token spells.
pub(in crate::semantic::check) fn infix_integer_operation(
    token: &[u8],
) -> Option<CheckedIntegerOperation> {
    Some(match token {
        b"+" => CheckedIntegerOperation::AddExact,
        b"+defined" => CheckedIntegerOperation::AddDefined,
        b"+wrap" => CheckedIntegerOperation::AddWrap,
        b"+checked" => CheckedIntegerOperation::AddChecked,
        b"+sat" => CheckedIntegerOperation::AddSaturating,
        b"-" => CheckedIntegerOperation::SubtractExact,
        b"-defined" => CheckedIntegerOperation::SubtractDefined,
        b"-wrap" => CheckedIntegerOperation::SubtractWrap,
        b"-checked" => CheckedIntegerOperation::SubtractChecked,
        b"-sat" => CheckedIntegerOperation::SubtractSaturating,
        b"*" => CheckedIntegerOperation::MultiplyExact,
        b"*defined" => CheckedIntegerOperation::MultiplyDefined,
        b"*wrap" => CheckedIntegerOperation::MultiplyWrap,
        b"*checked" => CheckedIntegerOperation::MultiplyChecked,
        b"*sat" => CheckedIntegerOperation::MultiplySaturating,
        b"/" => CheckedIntegerOperation::DivideExact,
        b"/defined" => CheckedIntegerOperation::DivideDefined,
        b"/checked" => CheckedIntegerOperation::DivideChecked,
        b"%" => CheckedIntegerOperation::RemainderExact,
        b"%defined" => CheckedIntegerOperation::RemainderDefined,
        b"%checked" => CheckedIntegerOperation::RemainderChecked,
        b"==" => CheckedIntegerOperation::Equal,
        b"!=" => CheckedIntegerOperation::NotEqual,
        b"<" => CheckedIntegerOperation::Less,
        b"<=" => CheckedIntegerOperation::LessEqual,
        b">" => CheckedIntegerOperation::Greater,
        b">=" => CheckedIntegerOperation::GreaterEqual,
        _ => return None,
    })
}

impl<'unit> Checker<'_, 'unit> {
    pub(in crate::semantic::check) fn check_call(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        if self.types.declarations.tree.is_constructor_call(node)? {
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                node,
                SemanticIssueKind::type_mismatch(
                    "a function or operation call in this statement position",
                    "a construction",
                ),
            );
        }
        if let Some(key) = self.types.behavior_call_key(check_context, node)? {
            return self.check_behavior_call(context, node, key, bindings, loop_depth);
        }
        let callee = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Callee)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let usage = self.types.declarations.use_at_roles(
            check_context,
            callee,
            &[
                LexicalUseRole::IdentifierCallee,
                LexicalUseRole::OperationCallee,
            ],
        )?;
        match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Function,
            } => self.check_user_call(context, node, declaration, bindings, loop_depth),
            ResolvedTarget::Operation(operation) => {
                self.check_operation(context, node, operation, bindings, loop_depth)
            }
            _ => Err(SemanticCompilerFailure::InvalidResolution.into()),
        }
    }

    fn check_operation(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        operation_id: crate::OperationFamilyId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let spelling = crate::operation_family_spelling(operation_id)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if let Some(operation) = TruthOperation::ALL
            .into_iter()
            .find(|operation| operation.spelling() == spelling)
        {
            self.types
                .declarations
                .reject_named_operation_arguments(node, spelling)?;
            self.types
                .declarations
                .reject_written_operation_type_argument(node)?;
            let atoms = self
                .types
                .declarations
                .operation_atoms(node, operation.operand_count())?;
            return self
                .check_boolean_operation(context, node, operation, &atoms, bindings, loop_depth);
        }
        // [OP-17] v0.60's table carries no reader, view, or acquiring row: a
        // measure is a place form [OP-15], a range reference is a
        // `borrow_expr` [REF-4], and every construction is a [PRE-1] function
        // [OP-13], so those twelve spellings are ordinary identifiers and
        // reach no arm here.
        if floating::is_float_operation(spelling) {
            return self.check_float_operation(context, node, spelling, bindings, loop_depth);
        }
        if let Some(mode) = conversion_mode(spelling) {
            return self.check_conversion(context, node, mode, spelling, bindings, loop_depth);
        }
        if spelling == "reinterpret" {
            return self.check_reinterpret(context, node, bindings, loop_depth);
        }
        let Some(operation) = named_integer_operation(spelling) else {
            return self
                .types
                .declarations
                .unsupported(UnsupportedSemanticFeature::OperationFamily, node);
        };
        if self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::FieldinitList)?
            .is_some()
        {
            return self.types.declarations.issue_node(
                SemanticRule::Gram8,
                node,
                SemanticIssueKind::InvalidNamedArguments {
                    callee: spelling.to_owned(),
                    declared_parameters: Vec::new(),
                },
            );
        }
        self.types
            .declarations
            .reject_written_operation_type_argument(node)?;
        let atoms = self
            .types
            .declarations
            .operation_atoms(node, operation.operand_count())?;
        self.check_integer_operation_row(context, node, operation, &atoms, bindings, loop_depth)
    }

    /// [OP-7] one integer row over its operand atoms, whichever spelling
    /// selected it.
    ///
    /// The named call and the infix form share this judgment exactly, so the
    /// two spellings of one operation cannot drift apart: [OP-17]'s
    /// operand-derived selection, proof obligation identity, and checked-error
    /// result are decided here once.
    pub(in crate::semantic::check) fn check_integer_operation_row(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        operation: CheckedIntegerOperation,
        atoms: &[NodeId],
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let operand_count = operation.operand_count();
        if atoms.len() != operand_count {
            return self.types.declarations.issue_node(
                SemanticRule::Op7,
                node,
                SemanticIssueKind::invalid_operation(),
            );
        }
        self.types
            .preflight_value_equality(context, operation, atoms, bindings)?;
        let mut operands = Vec::with_capacity(operand_count);
        for atom in atoms.iter().copied() {
            // An `infix_tail` operand is always an `atom`; a `clause_expr`
            // operand may also be a `call`, which is how a measure term
            // reaches a contract clause [REL-2].
            let checked = self.check_written_operand(
                context,
                atom,
                bindings,
                loop_depth,
                super::super::expressions::PlaceUseContext::Ordinary,
            )?;
            operands.push((atom, checked));
        }
        self.types.check_integer_operation_operands(
            context.check_context,
            node,
            operation,
            operands,
        )
    }

    /// The written type pair of the conversion and reinterpretation rows.
    ///
    /// [DIAG-1] selects the cited rule by the callee's class rather than by
    /// the kind of argument problem: a table operation cites what [OP-17]
    /// selects and never FN-2, which belongs to a user-generic call. [TYPE-5]
    /// is what mandates these arguments, so their absence is its violation —
    /// the same reading [`Checker::retained_operation_type_argument`] already
    /// applies to `finf` and `fnan`.
    fn numeric_type_arguments(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        allow_symbolic: bool,
    ) -> Result<[CheckedNumericType; 2], CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let targs = self
            .types
            .declarations
            .tree
            .argument_list(node)?
            .ok_or_else(|| {
                self.types.declarations.issue_value(
                    SemanticRule::Op7,
                    node,
                    SemanticIssueKind::invalid_operation(),
                )
            })?;
        let arguments = self
            .types
            .declarations
            .tree
            .children_with(targs, Production::Targ)?;
        let [source, destination] = arguments.as_slice() else {
            return self.types.declarations.issue_node(
                SemanticRule::Op7,
                node,
                SemanticIssueKind::invalid_operation(),
            );
        };
        let mut parsed = Vec::with_capacity(2);
        for argument in [*source, *destination] {
            let type_node = self
                .types
                .declarations
                .tree
                .first_child_with(argument, Production::Type)?
                .ok_or_else(|| {
                    self.types.declarations.issue_value(
                        SemanticRule::Op7,
                        node,
                        SemanticIssueKind::invalid_operation(),
                    )
                })?;
            let ty = self.parse_type_with(check_context, type_node, &function.substitution)?;
            if !allow_symbolic
                && matches!(
                    ty,
                    CheckedType::GenericInt(_) | CheckedType::GenericFloat(_)
                )
            {
                return self
                    .types
                    .declarations
                    .unsupported(UnsupportedSemanticFeature::Generics, type_node);
            }
            let Some(ty) = CheckedNumericType::from_type(ty) else {
                return self.types.declarations.issue_node(
                    SemanticRule::Op7,
                    node,
                    SemanticIssueKind::invalid_operation(),
                );
            };
            parsed.push(ty);
        }
        parsed
            .try_into()
            .map_err(|_| SemanticCompilerFailure::InvalidCanonicalTree.into())
    }

    /// [OP-17] one Boolean row over its operand atoms.
    pub(in crate::semantic::check) fn check_boolean_operation(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        operation: TruthOperation,
        atoms: &[NodeId],
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let mut arguments = Vec::with_capacity(atoms.len());
        for &atom in atoms {
            let argument = self.check_atom(context, atom, bindings, loop_depth)?;
            // The first operand of another type is the rejection, before a
            // later operand is formed.
            self.types.boolean_operand(atom, &argument)?;
            arguments.push((atom, argument));
        }
        self.types.boolean_operation(node, operation, arguments)
    }

    /// Reads the single written type argument of a retained-argument table
    /// operation. [TYPE-5] keeps these exactly where no operand can supply
    /// the type — here, `finf` and `fnan`, whose rows are nullary.
    pub(in crate::semantic::check) fn retained_operation_type_argument(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
    ) -> Result<CheckedType, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let targs = self
            .types
            .declarations
            .tree
            .argument_list(node)?
            .ok_or_else(|| {
                self.types.declarations.issue_value(
                    SemanticRule::Op7,
                    node,
                    SemanticIssueKind::invalid_operation(),
                )
            })?;
        let targs = self
            .types
            .declarations
            .tree
            .children_with(targs, Production::Targ)?;
        if targs.len() != 1 {
            return self.types.declarations.issue_node(
                SemanticRule::Op7,
                node,
                SemanticIssueKind::invalid_operation(),
            );
        }
        let ty = self
            .types
            .declarations
            .tree
            .first_child_with(targs[0], Production::Type)?
            .ok_or_else(|| {
                self.types.declarations.issue_value(
                    SemanticRule::Op7,
                    node,
                    SemanticIssueKind::invalid_operation(),
                )
            })?;
        self.parse_type_with(check_context, ty, &function.substitution)
    }

    fn invalid_named_arguments(
        &self,
        signature: &FunctionSignature,
        node: NodeId,
    ) -> Result<SemanticIssueKind, CheckStop> {
        Ok(SemanticIssueKind::InvalidNamedArguments {
            callee: self.types.render_called_function(signature, node)?,
            declared_parameters: signature
                .parameters
                .iter()
                .map(|parameter| parameter.name.clone())
                .collect(),
        })
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// [TYPE-5] every table operation outside the closed retained-argument
    /// class carries no written type argument, because its operands supply
    /// the selected type. [OP-17] a written one is a hard error citing OP-17.
    pub(in crate::semantic::check) fn reject_written_operation_type_argument(
        &self,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        if self.tree.argument_list(node)?.is_some() {
            return self.issue_node(
                SemanticRule::Op7,
                node,
                SemanticIssueKind::invalid_operation(),
            );
        }
        Ok(())
    }
    /// The [GRAM-8] half of the old type-argument reader: a table operation
    /// takes positional atom operands, never named arguments.
    pub(in crate::semantic::check) fn reject_named_operation_arguments(
        &self,
        node: NodeId,
        spelling: &str,
    ) -> Result<(), CheckStop> {
        if self
            .tree
            .first_child_with(node, Production::FieldinitList)?
            .is_some()
        {
            return self.issue_node(
                SemanticRule::Gram8,
                node,
                SemanticIssueKind::InvalidNamedArguments {
                    callee: spelling.to_owned(),
                    declared_parameters: Vec::new(),
                },
            );
        }
        Ok(())
    }
    pub(in crate::semantic::check) fn operation_atoms(
        &self,
        node: NodeId,
        expected: usize,
    ) -> Result<Vec<NodeId>, CheckStop> {
        let Some(list) = self.tree.first_child_with(node, Production::AtomList)? else {
            if expected == 0 {
                return Ok(Vec::new());
            }
            return self.issue_node(
                SemanticRule::Op7,
                node,
                SemanticIssueKind::invalid_operation(),
            );
        };
        let atoms = self.tree.children_with(list, Production::Atom)?;
        self.operand_count(node, expected, &atoms)?;
        Ok(atoms)
    }

    /// Holds the operands `written` of the truth operation at `node` to its
    /// count, which the grammar leaves open [OP-17].
    pub(in crate::semantic::check) fn truth_operand_count(
        &self,
        node: NodeId,
        operation: TruthOperation,
        written: &[NodeId],
    ) -> Result<(), CheckStop> {
        self.operand_count(node, operation.operand_count(), written)
    }

    /// Holds the operands `written` of the operation at `node` to `expected`:
    /// too few are the operation's fault, too many the first extra one's.
    fn operand_count(
        &self,
        node: NodeId,
        expected: usize,
        written: &[NodeId],
    ) -> Result<(), CheckStop> {
        let at = match written.get(expected) {
            Some(&extra) => extra,
            None if written.len() < expected => node,
            None => return Ok(()),
        };
        self.issue_node(
            SemanticRule::Op7,
            at,
            SemanticIssueKind::invalid_operation(),
        )
    }
}

impl TypeContext<'_> {
    /// The Bool row has no type parameter to select: every operand is
    /// checked against `Bool`, which is the whole derivation.
    fn boolean_operand(&self, node: NodeId, operand: &TypedExpression) -> Result<(), CheckStop> {
        if operand.expression.ty() == CheckedType::Bool && operand.mode == CheckedMode::Own {
            return Ok(());
        }
        self.declarations
            .reject_reference_operand(node, operand, CheckedType::Bool)?;
        self.declarations.issue_node(
            SemanticRule::Type5,
            node,
            SemanticIssueKind::type_mismatch(
                "own Bool",
                self.checked_value_name(operand.mode, operand.expression.ty())?,
            ),
        )
    }

    /// `operation` over the checked `operands`, each with its node.
    pub(in crate::semantic::check) fn boolean_operation(
        &self,
        node: NodeId,
        operation: TruthOperation,
        operands: Vec<(NodeId, TypedExpression)>,
    ) -> Result<TypedExpression, CheckStop> {
        let mut arguments = Vec::with_capacity(operands.len());
        let mut effects = EffectSet::NONE;
        for (operand, checked) in operands {
            self.boolean_operand(operand, &checked)?;
            effects = effects.union(checked.effects);
            arguments.push(checked.expression);
        }
        Ok(TypedExpression::owned(
            CheckedExpression::BooleanOperation {
                carrier: self.declarations.tree.path(node)?.clone(),
                operation: match operation {
                    TruthOperation::And => CheckedBooleanOperation::And,
                    TruthOperation::Or => CheckedBooleanOperation::Or,
                    TruthOperation::ExclusiveOr => CheckedBooleanOperation::ExclusiveOr,
                    TruthOperation::Not => CheckedBooleanOperation::Not,
                },
                arguments,
            },
            effects,
        ))
    }
}

impl<'unit> TypeContext<'unit> {
    /// The same [OP-17] row judgment over operands the caller has already
    /// checked. A `clause_expr` side is an `affine_expr` whose operands are
    /// not all `atom` nodes [REL-2], so the row's typing is stated once here
    /// and reached from both the written-atom and the affine paths.
    pub(in crate::semantic::check) fn check_integer_operation_operands(
        &mut self,
        context: &super::super::CheckContext<'_>,
        node: NodeId,
        operation: CheckedIntegerOperation,
        operands: Vec<(NodeId, TypedExpression)>,
    ) -> Result<TypedExpression, CheckStop> {
        let operand_count = operation.operand_count();
        if operands.len() != operand_count {
            return self.declarations.issue_node(
                SemanticRule::Op7,
                node,
                SemanticIssueKind::invalid_operation(),
            );
        }
        if matches!(
            operation,
            CheckedIntegerOperation::Equal | CheckedIntegerOperation::NotEqual
        ) {
            self.check_equality_operand_types(context, &operands)?;
            let operand_type = operands[0].1.expression.ty();
            if !matches!(
                operand_type,
                CheckedType::Integer(_) | CheckedType::GenericInt(_)
            ) {
                let effects = operands
                    .iter()
                    .fold(EffectSet::NONE, |effects, (_, operand)| {
                        effects.union(operand.effects.clone())
                    });
                return Ok(TypedExpression::owned(
                    CheckedExpression::ValueEquality {
                        carrier: self.declarations.tree.path(node)?.clone(),
                        equal: operation == CheckedIntegerOperation::Equal,
                        operand_type,
                        arguments: operands
                            .into_iter()
                            .map(|(_, operand)| operand.expression)
                            .collect(),
                    },
                    effects,
                ));
            }
        }
        let mut arguments = Vec::with_capacity(operand_count);
        let mut argument_metadata = Vec::with_capacity(operand_count);
        let mut effects = EffectSet::NONE;
        // A repair can reuse the float operands only when both are owned
        // floats of one exact type. Inspect the already-checked right operand
        // without changing the row rejection or its first failing premise.
        let right_float_type = operands
            .get(1)
            .filter(|(_, operand)| {
                operand.mode == CheckedMode::Own
                    && matches!(
                        operand.expression.ty(),
                        CheckedType::Float(_) | CheckedType::GenericFloat(_)
                    )
            })
            .map(|(_, operand)| operand.expression.ty());
        // [OP-17] the selected type is derived from the operands: the first
        // operand's exact type is it, and every later operand must be
        // exactly the row's argument type for that selection — which for the
        // two-operand arithmetic and comparison rows is the selected type
        // itself, so "both operands must have one identical exact type"
        // falls out and cites TYPE-5 at the second operand atom.
        let mut operand_type = None;
        for (index, (atom, argument)) in operands.into_iter().enumerate() {
            if argument.mode != CheckedMode::Own {
                let ty = argument.expression.ty();
                let required = match operand_type {
                    Some(selected) => operation.argument_type(selected, index),
                    None => operation.accepts_operand_type(ty).then_some(ty),
                };
                if let Some(required) = required {
                    self.declarations
                        .reject_reference_operand(atom, &argument, required)?;
                }
                return self.declarations.issue_node(
                    SemanticRule::Type5,
                    atom,
                    SemanticIssueKind::type_mismatch(
                        format!("own {}", self.checked_type_name(argument.expression.ty())?),
                        self.checked_value_name(argument.mode, argument.expression.ty())?,
                    ),
                );
            }
            let selected = match operand_type {
                Some(selected) => selected,
                None => {
                    let selected = argument.expression.ty();
                    if !operation.accepts_operand_type(selected) {
                        let float_operation = match operation {
                            CheckedIntegerOperation::Less => Some("flt"),
                            CheckedIntegerOperation::LessEqual => Some("fle"),
                            CheckedIntegerOperation::Greater => Some("fgt"),
                            CheckedIntegerOperation::GreaterEqual => Some("fge"),
                            _ => None,
                        };
                        // A mixed comparison needs a preceding conversion let.
                        // A contract clause or definition cannot contain it,
                        // and a type invariant's binder is visible only in
                        // its relation, with no preceding statement slot.
                        let mut permits_conversion_binding = true;
                        if float_operation.is_some()
                            && right_float_type.is_some_and(|right| right != selected)
                        {
                            let mut ancestor = Some(node);
                            while let Some(current) = ancestor {
                                if matches!(
                                    self.declarations.tree.production(current)?,
                                    Production::ContractBlock | Production::TypeInvariant
                                ) {
                                    permits_conversion_binding = false;
                                    break;
                                }
                                ancestor = self.declarations.tree.parent(current)?;
                            }
                        }
                        let kind = match (float_operation, right_float_type) {
                            (Some(float_operation), Some(right_type))
                                if matches!(
                                    selected,
                                    CheckedType::Float(_) | CheckedType::GenericFloat(_)
                                ) && permits_conversion_binding =>
                            {
                                let left_name = self.checked_type_name(selected)?;
                                let right_name = self.checked_type_name(right_type)?;
                                let mechanical_fix = if selected == right_type {
                                    super::super::repairs::writer_operations::float_ordering_repair(
                                        operation.spelling(),
                                        float_operation,
                                    )
                                } else {
                                    super::super::repairs::writer_operations::mixed_float_ordering_repair(
                                        operation.spelling(),
                                        float_operation,
                                        &left_name,
                                        &right_name,
                                    )
                                };
                                SemanticIssueKind::InvalidOperation {
                                    operation: Some(operation.spelling().to_owned()),
                                    operand_types: Some(if selected == right_type {
                                        vec![left_name]
                                    } else {
                                        vec![left_name, right_name]
                                    }),
                                    mechanical_fix: Some(mechanical_fix),
                                }
                            }
                            _ => SemanticIssueKind::invalid_operation(),
                        };
                        return self.declarations.issue_node(SemanticRule::Op7, atom, kind);
                    }
                    operand_type = Some(selected);
                    selected
                }
            };
            let expected = operation
                .argument_type(selected, index)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            if argument.expression.ty() != expected {
                return self.declarations.issue_node(
                    SemanticRule::Type5,
                    atom,
                    SemanticIssueKind::type_mismatch(
                        format!("own {}", self.checked_type_name(expected)?),
                        self.checked_value_name(argument.mode, argument.expression.ty())?,
                    ),
                );
            }
            effects = effects.union(argument.effects);
            let source = match &argument.expression {
                CheckedExpression::NamedConstant { declaration, .. } => {
                    CheckedIntegerArgumentSource::NamedConstant {
                        declaration: *declaration,
                    }
                }
                CheckedExpression::Constant(_) => match self
                    .declarations
                    .tree
                    .direct_token_with(atom, TerminalPredicate::Literal)?
                {
                    Some(literal)
                        if crate::syntax::terminal::is_generic_numeric_literal(
                            self.declarations.tree.token_bytes(literal)?,
                        ) =>
                    {
                        CheckedIntegerArgumentSource::GenericNumericIdentity
                    }
                    Some(_) => CheckedIntegerArgumentSource::TypedLiteral,
                    None => CheckedIntegerArgumentSource::Other,
                },
                _ => CheckedIntegerArgumentSource::Other,
            };
            argument_metadata.push(CheckedIntegerArgument {
                node_path: self.declarations.tree.path(atom)?.clone(),
                source,
            });
            arguments.push(argument.expression);
        }
        // `operation_atoms` already rejected a wrong operand count, and no
        // integer row is nullary, so the selection is always made by here.
        let operand_type = operand_type.ok_or(SemanticCompilerFailure::InvalidResolution)?;
        // The row's own `signature` cell decides this, so the mapping lives
        // once on the operation and an extraction lock compares it against the
        // specification's cell.
        let checked_error = operation.checked_error().map(|class| match class {
            CheckedIntegerErrorClass::Overflow => PreludeType::Overflow,
            CheckedIntegerErrorClass::DivError => PreludeType::DivError,
        });
        let result = if let Some(error) = checked_error {
            let error = CheckedType::Nominal(self.prelude_nominal(error)?);
            CheckedType::Nominal(self.prelude_nominal(PreludeType::Result(operand_type, error))?)
        } else {
            operation
                .scalar_result_type(operand_type)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?
        };
        Ok(TypedExpression::owned(
            CheckedExpression::IntegerOperation {
                carrier: self.declarations.tree.path(node)?.clone(),
                operation,
                operand_type,
                argument_metadata,
                arguments,
                result,
            },
            effects,
        ))
    }
}
