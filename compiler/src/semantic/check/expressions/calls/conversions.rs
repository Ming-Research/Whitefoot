use crate::semantic::check::FunctionContext;
use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::{DeclarationId, Production, SemanticCompilerFailure, SemanticIssueKind, SemanticRule};

use super::super::super::super::model::{
    CheckedConversionMode, CheckedExpression, CheckedMode, CheckedType,
};
use super::super::super::{
    CheckStop, Checker, EffectSet, LocalBinding, PreludeType, TypedExpression,
};

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn check_conversion(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        mode: CheckedConversionMode,
        spelling: &str,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        if self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::FieldinitList)?
            .is_some()
        {
            return self.types.declarations.issue_node(
                self.types.declarations.cited(SemanticRule::Gram11, SemanticRule::Gram8),
                node,
                SemanticIssueKind::InvalidNamedArguments {
                    callee: spelling.to_owned(),
                    declared_parameters: Vec::new(),
                },
            );
        }
        let [source, destination] = self.numeric_type_arguments(context, node, true)?;
        if !mode.takes(source, destination) {
            let source_type = self.types.checked_type_name(source.ty())?;
            let destination_type = self.types.checked_type_name(destination.ty())?;
            return self.types.declarations.issue_node(
                self.types.declarations.cited(SemanticRule::Op1, SemanticRule::Op7),
                node,
                SemanticIssueKind::InvalidOperation {
                    operation: Some(spelling.to_owned()),
                    mechanical_fix: Some(
                        super::super::super::repairs::writer_operations::conversion_repair(
                            mode,
                            &source_type,
                            &destination_type,
                        ),
                    ),
                    operand_types: Some(vec![source_type, destination_type]),
                },
            );
        }
        let result = match mode {
            CheckedConversionMode::Exact
            | CheckedConversionMode::Wrap
            | CheckedConversionMode::Nearest => destination.ty(),
            CheckedConversionMode::Defined => CheckedType::Bool,
            CheckedConversionMode::Checked => {
                let error =
                    CheckedType::Nominal(self.types.prelude_nominal(PreludeType::NarrowError)?);
                CheckedType::Nominal(
                    self.types
                        .prelude_nominal(PreludeType::Result(destination.ty(), error))?,
                )
            }
        };
        let atom = self
            .types
            .declarations
            .operation_atoms(node, 1)?
            .into_iter()
            .next()
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let argument = self.check_atom(context, atom, bindings, loop_depth)?;
        if argument.expression.ty() != source.ty() || argument.mode != CheckedMode::Own {
            self.types
                .declarations
                .reject_reference_operand(atom, &argument, source.ty())?;
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                atom,
                SemanticIssueKind::type_mismatch(
                    format!("own {}", self.types.checked_type_name(source.ty())?),
                    self.types
                        .checked_value_name(argument.mode, argument.expression.ty())?,
                ),
            );
        }
        Ok(TypedExpression::owned(
            CheckedExpression::NumericConversion {
                carrier: self.types.declarations.tree.path(node)?.clone(),
                mode,
                source,
                destination,
                value: Box::new(argument.expression),
                result,
            },
            EffectSet::NONE.union(argument.effects),
        ))
    }
}
