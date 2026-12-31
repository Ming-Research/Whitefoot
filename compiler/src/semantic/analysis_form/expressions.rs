//! Expressions: each checked expression becomes the instructions that
//! evaluate it, its subscripts and operands first, in source order.

use std::collections::HashMap;

use super::super::model::{
    CheckedArrayRoot, CheckedBufferRoot, CheckedContainerRoot, CheckedEffectStep,
    CheckedExpression, CheckedMode, CheckedPlaceStep, CheckedRangeElementPlace, CheckedRangeRoot,
    CheckedRangeSource, CheckedSegmentSelect, CheckedSegmentSource, CheckedType, CheckedValue,
};
use super::super::places::{NamingForm, PlaceStep, Places, named_place, substituted_steps};
use super::super::{CheckedPlaceRoot, SemanticCompilerFailure};
use super::Builder;
use super::roots::Parts;
use crate::ir::{
    IrAnalysisArgument, IrAnalysisCall, IrAnalysisInstruction, IrNewContent, IrNodeId, IrReference,
    IrStep, IrType, IrValueId,
};
use crate::{IrConstant, IrOperation};

type Built<T> = Result<T, SemanticCompilerFailure>;

impl Builder<'_> {
    /// The node an expression's instructions come from: its carrier, or the
    /// enclosing node for an expression without one.
    pub(super) fn expression_node(
        &mut self,
        expression: &CheckedExpression,
        at: IrNodeId,
    ) -> Built<IrNodeId> {
        expression
            .carrier()
            .map_or(Ok(at), |carrier| self.node(carrier))
    }

    /// Places the records owed at the expression's carrier, after its
    /// operands and before the instruction that evaluates it.
    fn owe_at_carrier(&mut self, expression: &CheckedExpression) -> Built<()> {
        if let Some(carrier) = expression.carrier() {
            self.offer(carrier)?;
        }
        Ok(())
    }

    pub(super) fn expression(
        &mut self,
        expression: &CheckedExpression,
        at: IrNodeId,
    ) -> Built<IrValueId> {
        let node = self.expression_node(expression, at)?;
        let ty = expression.ty();
        match expression {
            CheckedExpression::Constant(value) => self.constant(value, node),
            CheckedExpression::NamedConstant { constant, .. } => {
                let parts = self.place_root_parts(CheckedPlaceRoot::Constant(*constant), None)?;
                self.read(parts, ty, node, false)
            }
            CheckedExpression::Binding {
                binding,
                consume_root,
                ..
            } => {
                let holder = self.is_holder(*binding);
                let parts = if holder {
                    self.holder_parts(*binding)?
                } else {
                    self.binding_parts(*binding, None)?
                };
                // A reference variable's value is the path it holds here.
                let path = if holder {
                    self.state.get(parts.base.index()).copied().flatten()
                } else {
                    None
                };
                self.owe_at_carrier(expression)?;
                let result = if *consume_root {
                    let emptied = self.reached(CheckedPlaceRoot::Binding(*binding), []);
                    self.take(parts, ty, node, false, Vec::new(), Vec::new(), emptied)?
                } else {
                    self.read(parts, ty, node, false)?
                };
                if let Some(path) = path {
                    self.pass_targets(path, result);
                }
                Ok(result)
            }
            CheckedExpression::UserCall { .. } => self.call(expression, node),
            CheckedExpression::IntegerOperation {
                operation,
                operand_type,
                arguments,
                ..
            } => {
                let arguments = self.operands(arguments, node)?;
                let operand_type = self.ir_type(*operand_type)?;
                self.owe_at_carrier(expression)?;
                self.shared(
                    ty,
                    node,
                    IrOperation::Integer {
                        operation: (*operation).into(),
                        operand_type,
                        arguments,
                    },
                )
            }
            CheckedExpression::FloatOperation {
                operation,
                operand_type,
                arguments,
                ..
            } => {
                let arguments = self.operands(arguments, node)?;
                let operand_type = self.ir_type(*operand_type)?;
                self.owe_at_carrier(expression)?;
                self.shared(
                    ty,
                    node,
                    IrOperation::Float {
                        operation: (*operation).into(),
                        operand_type,
                        arguments,
                    },
                )
            }
            CheckedExpression::NumericConversion {
                mode,
                source,
                destination,
                value,
                ..
            } => {
                let value = self.expression(value, node)?;
                let source_type = self.ir_type(source.checked_type())?;
                let destination_type = self.ir_type(destination.checked_type())?;
                self.owe_at_carrier(expression)?;
                self.shared(
                    ty,
                    node,
                    IrOperation::NumericConversion {
                        mode: (*mode).into(),
                        source_type,
                        destination_type,
                        value,
                    },
                )
            }
            CheckedExpression::Reinterpret {
                source,
                destination,
                value,
                ..
            } => {
                let value = self.expression(value, node)?;
                let source_type = self.ir_type(source.checked_type())?;
                let destination_type = self.ir_type(destination.checked_type())?;
                self.owe_at_carrier(expression)?;
                self.shared(
                    ty,
                    node,
                    IrOperation::Reinterpret {
                        source_type,
                        destination_type,
                        value,
                    },
                )
            }
            CheckedExpression::BooleanOperation {
                operation,
                arguments,
                ..
            } => {
                let arguments = self.operands(arguments, node)?;
                self.owe_at_carrier(expression)?;
                self.shared(
                    ty,
                    node,
                    IrOperation::Boolean {
                        operation: (*operation).into(),
                        arguments,
                    },
                )
            }
            CheckedExpression::ValueEquality {
                equal,
                operand_type,
                arguments,
                ..
            } => {
                let [left, right] = arguments.as_slice() else {
                    return Err(self.failure);
                };
                let arguments = [self.expression(left, node)?, self.expression(right, node)?];
                let operand_type = self.ir_type(*operand_type)?;
                self.owe_at_carrier(expression)?;
                self.shared(
                    ty,
                    node,
                    IrOperation::ValueEquality {
                        equal: *equal,
                        operand_type,
                        arguments,
                    },
                )
            }
            CheckedExpression::ArrayIndex { .. }
            | CheckedExpression::BufferIndex { .. }
            | CheckedExpression::RangeIndex { .. } => {
                let parts = self.element_parts(expression, node)?.ok_or(self.failure)?;
                self.read(parts, ty, node, names_storage(expression))
            }
            CheckedExpression::BoxTake {
                binding,
                path,
                cleanup,
                ..
            } => {
                let mut parts = self.binding_parts(*binding, None)?;
                parts.steps.extend(self.steps(path, node)?);
                self.owe_at_carrier(expression)?;
                let emptied = self.reached(
                    CheckedPlaceRoot::Binding(*binding),
                    path.iter().map(CheckedPlaceStep::place_step),
                );
                self.take(parts, ty, node, true, Vec::new(), cleanup.clone(), emptied)
            }
            CheckedExpression::RangeOf {
                source,
                start,
                end,
                obligation,
                ..
            } => {
                let start = self.expression(start, node)?;
                let end = self.expression(end, node)?;
                let parts = self
                    .range_source_parts(source, node)?
                    .with(IrStep::Range { start, end });
                self.offer(obligation)?;
                self.owe_at_carrier(expression)?;
                let in_place = range_source_in_place(source);
                let reads_place = expression.formation_reads_place();
                self.borrow(
                    parts,
                    ty,
                    node,
                    in_place,
                    CheckedMode::Range,
                    reads_place,
                    None,
                    Places::default(),
                )
            }
            CheckedExpression::RangeMeasure { measure, root } => {
                let parts = self
                    .range_root_parts(root, node)?
                    .with(IrStep::Measure(*measure));
                self.read(parts, ty, node, root.selects_in_storage())
            }
            CheckedExpression::RangeElementMeasure { measure, place, .. } => {
                let parts = self
                    .range_element_parts(place, node)?
                    .with(IrStep::Measure(*measure));
                self.owe_at_carrier(expression)?;
                self.read(parts, ty, node, place.root.selects_in_storage())
            }
            CheckedExpression::BorrowRangeIndex {
                place,
                writable,
                write_places,
                ..
            } => {
                let parts = self.referent_parts(expression, node)?.ok_or(self.failure)?;
                self.owe_at_carrier(expression)?;
                let in_place = place.root.selects_in_storage();
                self.borrow(
                    parts,
                    ty,
                    node,
                    in_place,
                    CheckedMode::Reference,
                    expression.formation_reads_place(),
                    Some(*writable),
                    write_places.clone(),
                )
            }
            CheckedExpression::ContainerMeasure { measure, root } => {
                let parts = self
                    .container_parts(root, node)?
                    .with(IrStep::Measure(*measure));
                // A measure of inline storage is read from the root's value;
                // one through `Box` content follows the pointer in the
                // owner's storage.
                let in_place = root
                    .path
                    .iter()
                    .any(|step| matches!(step, CheckedPlaceStep::BoxReferent(_)));
                self.read(parts, ty, node, in_place)
            }
            CheckedExpression::ReadStorage { root, .. } => {
                let parts = self.container_parts(root, node)?;
                self.owe_at_carrier(expression)?;
                self.read(parts, ty, node, true)
            }
            CheckedExpression::BorrowSegment { root, segment, .. } => {
                let parts = self.segment_parts(root, segment, node)?;
                self.owe_at_carrier(expression)?;
                let in_place = match root {
                    CheckedSegmentSource::Storage(_) => true,
                    CheckedSegmentSource::Element(place) => place.root.selects_in_storage(),
                };
                let reads_place = expression.formation_reads_place();
                self.borrow(
                    parts,
                    ty,
                    node,
                    in_place,
                    CheckedMode::Range,
                    reads_place,
                    None,
                    Places::default(),
                )
            }
            CheckedExpression::BoxDeref { value, .. } => {
                match self.expression_parts(value, node)? {
                    Some(parts) => {
                        self.owe_at_carrier(expression)?;
                        self.read(parts.with(IrStep::Deref), ty, node, names_storage(value))
                    }
                    None => {
                        let value = self.expression(value, node)?;
                        self.owe_at_carrier(expression)?;
                        self.project(value, IrStep::Deref, ty, node)
                    }
                }
            }
            CheckedExpression::BorrowAddressed {
                writable,
                write_places,
                ..
            } => {
                let parts = self.referent_parts(expression, node)?.ok_or(self.failure)?;
                self.owe_at_carrier(expression)?;
                self.borrow(
                    parts,
                    ty,
                    node,
                    true,
                    CheckedMode::Reference,
                    expression.formation_reads_place(),
                    Some(*writable),
                    write_places.clone(),
                )
            }
            CheckedExpression::DerefAddressed { binding, proof, .. } => {
                let parts = self.binding_parts(*binding, proof.as_ref())?;
                self.owe_at_carrier(expression)?;
                self.read(parts, ty, node, false)
            }
            CheckedExpression::ConstructStruct {
                nominal, fields, ..
            } => {
                let fields = self.operands(fields, node)?;
                self.owe_at_carrier(expression)?;
                self.construct(ty, node, *nominal, None, fields)
            }
            CheckedExpression::ConstructEnum {
                nominal,
                variant,
                fields,
                ..
            } => {
                let fields = self.operands(fields, node)?;
                self.owe_at_carrier(expression)?;
                self.construct(ty, node, *nominal, Some(*variant), fields)
            }
            CheckedExpression::Project {
                binding,
                fields,
                consume_root,
                residual_drops,
                ..
            } => {
                let mut parts = self.binding_parts(*binding, None)?;
                parts
                    .steps
                    .extend(fields.iter().map(|field| IrStep::Field(*field)));
                self.owe_at_carrier(expression)?;
                if *consume_root {
                    let emptied = self.reached(
                        CheckedPlaceRoot::Binding(*binding),
                        fields.iter().copied().map(PlaceStep::Field),
                    );
                    self.take(
                        parts,
                        ty,
                        node,
                        false,
                        residual_drops.clone(),
                        Vec::new(),
                        emptied,
                    )
                } else {
                    self.read(parts, ty, node, false)
                }
            }
            CheckedExpression::ProjectValue { value, field, .. } => {
                match self.expression_parts(value, node)? {
                    Some(parts) => {
                        self.owe_at_carrier(expression)?;
                        self.read(
                            parts.with(IrStep::Field(*field)),
                            ty,
                            node,
                            names_storage(value),
                        )
                    }
                    None => {
                        let value = self.expression(value, node)?;
                        self.owe_at_carrier(expression)?;
                        self.project(value, IrStep::Field(*field), ty, node)
                    }
                }
            }
        }
    }

    /// The place a match on the reference `scrutinee` reads the tag of
    /// [OWN-13, GRAM-13]; `None` for a scrutinee that is a value. A
    /// reference whose place is not formed is the builder's failure: the
    /// form would otherwise lose that read.
    pub(super) fn scrutinee_referent(
        &mut self,
        scrutinee: &CheckedExpression,
        at: IrNodeId,
    ) -> Built<Option<Parts>> {
        let reference = match named_place(scrutinee).map(|named| named.form) {
            Some(NamingForm::Borrow | NamingForm::Range) => true,
            Some(NamingForm::Binding(binding)) => self.is_holder(binding),
            Some(NamingForm::Read) | None => false,
        };
        if !reference {
            return Ok(None);
        }
        let node = self.expression_node(scrutinee, at)?;
        let parts = self.referent_parts(scrutinee, node)?.ok_or(self.failure)?;
        self.owe_at_carrier(scrutinee)?;
        Ok(Some(parts))
    }

    /// The place a single reference names, its subscripts evaluated: a
    /// borrow of a storage path or of a range's element, or a reference
    /// variable; `None` for any other expression.
    fn referent_parts(
        &mut self,
        reference: &CheckedExpression,
        node: IrNodeId,
    ) -> Built<Option<Parts>> {
        Ok(Some(match reference {
            CheckedExpression::BorrowAddressed {
                root, write_places, ..
            } => {
                let mut parts = self.container_parts(root, node)?;
                if !write_places.is_empty() {
                    parts.possible = self.set_roots(write_places)?;
                }
                parts
            }
            CheckedExpression::BorrowRangeIndex { place, .. } => {
                self.range_element_parts(place, node)?
            }
            CheckedExpression::Binding { binding, .. } if self.is_holder(*binding) => {
                self.binding_parts(*binding, None)?
            }
            _ => return Ok(None),
        }))
    }

    /// The place a place expression names, its subscripts evaluated; `None`
    /// for an expression that computes a value no place holds.
    pub(super) fn expression_parts(
        &mut self,
        expression: &CheckedExpression,
        at: IrNodeId,
    ) -> Built<Option<Parts>> {
        let node = self.expression_node(expression, at)?;
        Ok(Some(match expression {
            CheckedExpression::Binding {
                binding,
                consume_root: false,
                ..
            } if !self.is_holder(*binding) => self.binding_parts(*binding, None)?,
            CheckedExpression::DerefAddressed { binding, proof, .. } => {
                self.binding_parts(*binding, proof.as_ref())?
            }
            CheckedExpression::Project {
                binding,
                fields,
                consume_root: false,
                ..
            } => {
                let mut parts = self.binding_parts(*binding, None)?;
                parts
                    .steps
                    .extend(fields.iter().map(|field| IrStep::Field(*field)));
                parts
            }
            CheckedExpression::ReadStorage { root, .. } => self.container_parts(root, node)?,
            CheckedExpression::BoxDeref { value, .. } => {
                match self.expression_parts(value, node)? {
                    Some(parts) => parts.with(IrStep::Deref),
                    None => return Ok(None),
                }
            }
            CheckedExpression::ProjectValue { value, field, .. } => {
                match self.expression_parts(value, node)? {
                    Some(parts) => parts.with(IrStep::Field(*field)),
                    None => return Ok(None),
                }
            }
            _ => return self.element_parts(expression, node),
        }))
    }

    /// The place an element read names, its subscripts evaluated and the
    /// records owed at the read placed; `None` for any other expression.
    fn element_parts(
        &mut self,
        expression: &CheckedExpression,
        node: IrNodeId,
    ) -> Built<Option<Parts>> {
        let parts = match expression {
            CheckedExpression::ArrayIndex {
                root,
                offset,
                obligation,
                target_domain,
                ..
            } => {
                let offset = self.expression(offset, node)?;
                self.offer(obligation)?;
                self.array_parts(root)?.with(IrStep::Index {
                    offset,
                    target_domain: Some(*target_domain),
                })
            }
            CheckedExpression::BufferIndex {
                root,
                offset,
                obligation,
                target_domain,
                ..
            } => {
                let parts = self.buffer_parts(root, node)?;
                let offset = self.expression(offset, node)?;
                self.offer(obligation)?;
                parts.with(IrStep::Index {
                    offset,
                    target_domain: Some(*target_domain),
                })
            }
            CheckedExpression::RangeIndex { place, .. } => self.range_element_parts(place, node)?,
            _ => return Ok(None),
        };
        self.owe_at_carrier(expression)?;
        Ok(Some(parts))
    }

    fn operands(
        &mut self,
        expressions: &[CheckedExpression],
        at: IrNodeId,
    ) -> Built<Vec<IrValueId>> {
        expressions
            .iter()
            .map(|expression| self.expression(expression, at))
            .collect()
    }

    fn ir_type(&mut self, ty: CheckedType) -> Built<IrType> {
        Ok(IrType::Checked(self.checked_type(ty)?))
    }

    fn shared(
        &mut self,
        ty: CheckedType,
        node: IrNodeId,
        operation: IrOperation,
    ) -> Built<IrValueId> {
        let result = self.value(ty)?;
        self.define(node, result, operation);
        Ok(result)
    }

    fn constant(&mut self, value: &CheckedValue, node: IrNodeId) -> Built<IrValueId> {
        let constant = match *value {
            CheckedValue::Unit => Some(IrConstant::Unit),
            CheckedValue::Bool(value) => Some(IrConstant::Bool(value)),
            CheckedValue::Integer { ty, bits } => Some(IrConstant::Integer {
                ty: self.ir_type(CheckedType::Integer(ty))?,
                bits,
            }),
            CheckedValue::Float { ty, bits } => Some(IrConstant::Float {
                ty: self.ir_type(CheckedType::Float(ty))?,
                bits,
            }),
            CheckedValue::ConstGeneric { .. }
            | CheckedValue::NumericIdentity { .. }
            | CheckedValue::Array { .. }
            | CheckedValue::Struct { .. }
            | CheckedValue::Enum { .. } => None,
        };
        match constant {
            Some(constant) => self.shared(value.ty(), node, IrOperation::Constant(constant)),
            None => {
                let result = self.value(value.ty())?;
                self.emit(
                    node,
                    IrAnalysisInstruction::Literal {
                        result,
                        value: value.clone(),
                    },
                );
                Ok(result)
            }
        }
    }

    pub(super) fn read(
        &mut self,
        parts: Parts,
        ty: CheckedType,
        node: IrNodeId,
        in_place: bool,
    ) -> Built<IrValueId> {
        let place = self.place(parts)?;
        let result = self.value(ty)?;
        self.emit(
            node,
            IrAnalysisInstruction::Read {
                result,
                place,
                in_place,
            },
        );
        Ok(result)
    }

    #[allow(clippy::too_many_arguments)]
    fn take(
        &mut self,
        parts: Parts,
        ty: CheckedType,
        node: IrNodeId,
        in_place: bool,
        residual_drops: Vec<super::super::model::CheckedProjectedDrop>,
        cleanup: Vec<super::super::model::CheckedOwnedTakeCleanup>,
        written_places: Places,
    ) -> Built<IrValueId> {
        let place = self.place(parts)?;
        let result = self.value(ty)?;
        self.emit(
            node,
            IrAnalysisInstruction::Take {
                result,
                place,
                in_place,
                residual_drops,
                cleanup,
                written_places,
            },
        );
        Ok(result)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn borrow(
        &mut self,
        parts: Parts,
        ty: CheckedType,
        node: IrNodeId,
        in_place: bool,
        mode: CheckedMode,
        reads_place: bool,
        writable: Option<bool>,
        write_places: super::super::places::Places,
    ) -> Built<IrValueId> {
        let named = parts.possible.clone();
        let place = self.place(parts)?;
        let result = self.value(ty)?;
        self.targets.insert(result, named);
        self.emit(
            node,
            IrAnalysisInstruction::Borrow {
                result,
                place,
                in_place,
                mode,
                reads_place,
                writable,
                write_places,
            },
        );
        Ok(result)
    }

    fn project(
        &mut self,
        value: IrValueId,
        step: IrStep,
        ty: CheckedType,
        node: IrNodeId,
    ) -> Built<IrValueId> {
        let result = self.value(ty)?;
        self.emit(
            node,
            IrAnalysisInstruction::Project {
                result,
                value,
                step,
            },
        );
        Ok(result)
    }

    fn construct(
        &mut self,
        ty: CheckedType,
        node: IrNodeId,
        nominal: super::super::model::NominalId,
        variant: Option<u32>,
        fields: Vec<IrValueId>,
    ) -> Built<IrValueId> {
        let result = self.value(ty)?;
        self.emit(
            node,
            IrAnalysisInstruction::Construct {
                result,
                nominal,
                variant,
                fields,
            },
        );
        Ok(result)
    }

    /// The steps of a checked storage path, each subscript's offset
    /// evaluated and its [OP-4] record owed after it.
    pub(super) fn steps(&mut self, path: &[CheckedPlaceStep], at: IrNodeId) -> Built<Vec<IrStep>> {
        let mut steps = Vec::with_capacity(path.len());
        for step in path {
            steps.push(match step {
                CheckedPlaceStep::Field(field) => IrStep::Field(*field),
                CheckedPlaceStep::Payload { variant, field, .. } => IrStep::Payload {
                    variant: *variant,
                    field: *field,
                },
                CheckedPlaceStep::Measure(measure) => IrStep::Measure(*measure),
                CheckedPlaceStep::BoxReferent(_) => IrStep::Deref,
                CheckedPlaceStep::Subscript(subscript) => {
                    let offset = self.expression(&subscript.offset, at)?;
                    self.offer(&subscript.obligation)?;
                    IrStep::Index {
                        offset,
                        target_domain: Some(subscript.target_domain),
                    }
                }
            });
        }
        Ok(steps)
    }

    pub(super) fn container_parts(
        &mut self,
        root: &CheckedContainerRoot,
        at: IrNodeId,
    ) -> Built<Parts> {
        let mut parts = self.place_root_parts(root.root, root.proof_base.as_ref())?;
        parts.steps.extend(self.steps(&root.path, at)?);
        Ok(parts)
    }

    fn array_parts(&mut self, root: &CheckedArrayRoot) -> Built<Parts> {
        match root {
            CheckedArrayRoot::Binding { binding, fields } => {
                let mut parts = self.binding_parts(*binding, None)?;
                parts
                    .steps
                    .extend(fields.iter().map(|field| IrStep::Field(*field)));
                Ok(parts)
            }
            CheckedArrayRoot::Constant(constant) => {
                self.place_root_parts(CheckedPlaceRoot::Constant(*constant), None)
            }
        }
    }

    fn buffer_parts(&mut self, root: &CheckedBufferRoot, at: IrNodeId) -> Built<Parts> {
        let mut parts = self.binding_parts(root.binding, root.proof_base.as_ref())?;
        parts.steps.extend(self.steps(&root.path, at)?);
        Ok(parts)
    }

    /// The run a range reference names: a direct segment selection's storage,
    /// or the storage its holder's path names.
    fn range_root_parts(&mut self, root: &CheckedRangeRoot, at: IrNodeId) -> Built<Parts> {
        match root.formation.as_deref() {
            Some(CheckedExpression::BorrowSegment {
                root: source,
                segment,
                ..
            }) => self.segment_parts(source, segment, at),
            // [REF-4, OP-4] a range step forms its reference first, and the
            // run is reached through the variable that holds it.
            Some(formation) => {
                self.name_binding_type(root.binding, root.element_type);
                let value = self.expression(formation, at)?;
                self.rebind(root.binding, value, at, true)?;
                self.binding_parts(root.binding, None)
            }
            None => self.binding_parts(root.binding, root.proof_base.as_ref()),
        }
    }

    pub(super) fn range_element_parts(
        &mut self,
        place: &CheckedRangeElementPlace,
        at: IrNodeId,
    ) -> Built<Parts> {
        let parts = self.range_root_parts(&place.root, at)?;
        let offset = self.expression(&place.offset, at)?;
        self.offer(&place.obligation)?;
        let mut parts = parts.with(IrStep::Index {
            offset,
            target_domain: Some(place.target_domain),
        });
        parts.steps.extend(self.steps(&place.path, at)?);
        Ok(parts)
    }

    fn segment_source_parts(
        &mut self,
        source: &CheckedSegmentSource,
        at: IrNodeId,
    ) -> Built<Parts> {
        match source {
            CheckedSegmentSource::Storage(root) => self.container_parts(root, at),
            CheckedSegmentSource::Element(place) => self.range_element_parts(place, at),
        }
    }

    fn segment_parts(
        &mut self,
        source: &CheckedSegmentSource,
        segment: &CheckedSegmentSelect,
        at: IrNodeId,
    ) -> Built<Parts> {
        let parts = self.segment_source_parts(source, at)?;
        let step = match segment {
            CheckedSegmentSelect::One(index) => {
                let offset = self.expression(&index.offset, at)?;
                self.offer(&index.obligation)?;
                IrStep::Index {
                    offset,
                    target_domain: None,
                }
            }
            CheckedSegmentSelect::Page(index) => {
                let offset = self.expression(&index.offset, at)?;
                self.offer(&index.obligation)?;
                IrStep::Page(offset)
            }
            CheckedSegmentSelect::All(_) => IrStep::All,
        };
        Ok(parts.with(step))
    }

    fn range_source_parts(&mut self, source: &CheckedRangeSource, at: IrNodeId) -> Built<Parts> {
        match source {
            CheckedRangeSource::Storage(root) => self.container_parts(root, at),
            CheckedRangeSource::Range(root) => self.range_root_parts(root, at),
            CheckedRangeSource::Element(place) => self.range_element_parts(place, at),
        }
    }

    /// Every root a reference actual may name, read from the checked
    /// expression that forms or passes the path. An actual of another form
    /// names no root of this function, such as a named constant passed by
    /// reference, which no call may write; a written one is a build failure,
    /// since its write would reach no root.
    fn reference_roots(
        &mut self,
        argument: &CheckedExpression,
        written: bool,
    ) -> Built<Vec<crate::IrRootId>> {
        match argument {
            CheckedExpression::BorrowAddressed {
                root, write_places, ..
            } => {
                if write_places.is_empty() {
                    self.place_reach(root.root, root.proof_base.as_ref())
                } else {
                    self.set_roots(write_places)
                }
            }
            CheckedExpression::RangeOf { source, .. } => match source {
                CheckedRangeSource::Storage(root) => {
                    self.place_reach(root.root, root.proof_base.as_ref())
                }
                CheckedRangeSource::Range(root) => self.range_reach(root),
                CheckedRangeSource::Element(place) => self.range_reach(&place.root),
            },
            CheckedExpression::BorrowRangeIndex { place, .. } => self.range_reach(&place.root),
            CheckedExpression::BorrowSegment { root, .. } => match root {
                CheckedSegmentSource::Storage(root) => {
                    self.place_reach(root.root, root.proof_base.as_ref())
                }
                CheckedSegmentSource::Element(place) => self.range_reach(&place.root),
            },
            CheckedExpression::Binding { binding, .. } if self.is_holder(*binding) => {
                self.holder_roots(*binding)
            }
            CheckedExpression::UserCall {
                result_borrow: Some(borrow),
                ..
            } => self.place_reach(borrow.root, None),
            _ if written => Err(self.failure),
            _ => Ok(Vec::new()),
        }
    }

    /// The places a call writes through the reference actual `argument`: each
    /// path the callee's row writes, below every place the actual may name
    /// [EFF-5]. The call's row names a position by a parameter, whose value
    /// here stays unknown.
    fn written_through(
        &self,
        argument: &CheckedExpression,
        rows: &[&[CheckedEffectStep]],
    ) -> Places {
        if rows.is_empty() {
            return Places::default();
        }
        let actual = match (named_place(argument), argument) {
            (Some(named), _) => {
                self.reached(named.root, named.steps.into_iter().chain(named.suffix))
            }
            (
                None,
                CheckedExpression::UserCall {
                    result_borrow: Some(borrow),
                    ..
                },
            ) => self.reached(borrow.root, borrow.path.iter().copied()),
            (None, _) => Places::default(),
        };
        let unknown = HashMap::new();
        Places::join(
            rows.iter()
                .map(|steps| actual.below(substituted_steps(steps, &unknown))),
        )
    }

    fn place_reach(
        &mut self,
        root: CheckedPlaceRoot,
        exact: Option<&super::super::CheckedResolvedPlace>,
    ) -> Built<Vec<crate::IrRootId>> {
        Ok(self.place_root_parts(root, exact)?.possible)
    }

    fn range_reach(&mut self, root: &CheckedRangeRoot) -> Built<Vec<crate::IrRootId>> {
        match root.formation.as_deref() {
            Some(CheckedExpression::BorrowSegment { root: source, .. }) => match source {
                CheckedSegmentSource::Storage(root) => {
                    self.place_reach(root.root, root.proof_base.as_ref())
                }
                CheckedSegmentSource::Element(place) => self.range_reach(&place.root),
            },
            _ => self.place_reach(
                CheckedPlaceRoot::Binding(root.binding),
                root.proof_base.as_ref(),
            ),
        }
    }

    /// One call: its actuals in order, then the records owed at the call, then
    /// the call with a new content for every root a written reference actual
    /// may name [EFF-2, EFF-5].
    fn call(&mut self, expression: &CheckedExpression, node: IrNodeId) -> Built<IrValueId> {
        let CheckedExpression::UserCall { call: site, .. } = expression else {
            return Err(self.failure);
        };
        let call = self.call_parts(expression, node)?;
        let result = self.value(expression.ty())?;
        self.emit(node, IrAnalysisInstruction::Call { result, call });
        self.separate_after(site)?;
        Ok(result)
    }

    /// Spawning a call evaluates the same arguments and owes the same
    /// requirements. Only its normal continuation delivers a result.
    pub(super) fn call_parts(
        &mut self,
        expression: &CheckedExpression,
        node: IrNodeId,
    ) -> Built<Box<IrAnalysisCall>> {
        let CheckedExpression::UserCall {
            function,
            tail_transfer,
            formal_effects,
            formal_contract,
            call,
            arguments,
            result_borrow,
            ..
        } = expression
        else {
            return Err(self.failure);
        };
        let callees = self.inputs.callees;
        let callee = callees.get(function.0 as usize).ok_or(self.failure)?;
        let mut actuals = Vec::with_capacity(arguments.len());
        let mut written_roots = Vec::new();
        for (position, argument) in arguments.iter().enumerate() {
            let value = self.expression(argument, node)?;
            let mode = callee
                .parameter_modes
                .get(position)
                .copied()
                .ok_or(self.failure)?;
            let reference = if mode.is_reference() {
                let rows = match formal_effects.as_deref() {
                    Some(effects) => {
                        let declaration = callee
                            .parameter_declarations
                            .get(position)
                            .ok_or(self.failure)?;
                        let writes = effects
                            .writes
                            .iter()
                            .filter(|write| write.root == *declaration);
                        writes
                            .map(|write| write.steps.as_slice())
                            .collect::<Vec<_>>()
                    }
                    None => {
                        let writes = callee.parameter_writes.get(position).into_iter().flatten();
                        writes.map(Vec::as_slice).collect()
                    }
                };
                let written = !rows.is_empty();
                let roots = self.reference_roots(argument, written)?;
                if written {
                    for root in &roots {
                        if !written_roots.contains(root) {
                            written_roots.push(*root);
                        }
                    }
                }
                let written_places = self.written_through(argument, &rows);
                Some(IrReference {
                    roots,
                    written,
                    written_places,
                })
            } else {
                None
            };
            actuals.push(IrAnalysisArgument {
                value,
                source: crate::lowering::lower_source_argument(argument),
                reference,
            });
        }
        self.offer(call)?;
        self.separate_before(call)?;
        let mut new_contents = Vec::with_capacity(written_roots.len());
        for root in written_roots {
            let content = self.content_value(root)?;
            new_contents.push(IrNewContent { root, content });
        }
        let site = self.node(call)?;
        for write in &new_contents {
            self.set_content(write.root, write.content);
        }
        Ok(Box::new(IrAnalysisCall {
            callee: *function,
            site,
            arguments: actuals,
            new_contents,
            tail_transfer: *tail_transfer,
            formal_effects: formal_effects.clone(),
            formal_contract: formal_contract.clone(),
            returned_borrow_argument: result_borrow.as_ref().map(|borrow| borrow.argument),
        }))
    }
}

/// Whether a place expression is a checked storage path, an element of a
/// buffer or of a run a segment selection formed over one, or `Box` content
/// or a field below one, which the place it names is then reached through.
fn names_storage(expression: &CheckedExpression) -> bool {
    match expression {
        CheckedExpression::ReadStorage { .. } | CheckedExpression::BufferIndex { .. } => true,
        CheckedExpression::RangeIndex { place, .. } => place.root.selects_in_storage(),
        CheckedExpression::BoxDeref { value, .. }
        | CheckedExpression::ProjectValue { value, .. } => names_storage(value),
        _ => false,
    }
}

/// Whether a range formation reaches its run in the storage of the root
/// its place starts at: a storage path does, and so does an element of a
/// run a segment selection formed over one; a range a reference holds is
/// reached through the path it holds.
fn range_source_in_place(source: &CheckedRangeSource) -> bool {
    match source {
        CheckedRangeSource::Storage(_) => true,
        CheckedRangeSource::Range(root) => root.selects_in_storage(),
        CheckedRangeSource::Element(place) => place.root.selects_in_storage(),
    }
}
