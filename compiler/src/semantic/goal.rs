use crate::{DeclarationId, NodePath};

use super::model::{
    BindingId, CheckedBooleanOperation, CheckedConst, CheckedConversionMode, CheckedElement,
    CheckedFloatOperation, CheckedIntegerOperation, CheckedMeasure, CheckedNumericType,
    CheckedSetTarget, CheckedType, CheckedValue, FunctionId, MeasuredKind,
};

/// One requirement a function's calls and entry record: a written clause, or a
/// type invariant taken over a parameter. What it states is in the unit's
/// contract table.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedRequirement {
    /// The `requires_clause`'s relation or the `type_invariant` it is.
    pub(crate) clause: NodePath,
    /// [REL-3] the parameter ordinal a type invariant is taken over, which
    /// tells apart the requirements one `type_invariant` gives two
    /// parameters; `None` for a written `requires_clause`.
    pub(crate) subject: Option<u32>,
}

/// One requirement a user call owes. The callee instance is the surrounding
/// `CheckedExpression::UserCall` function id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedCallRequirement {
    pub(crate) requires_clause: NodePath,
    /// The requirement's [`CheckedRequirement::subject`].
    pub(crate) subject: Option<u32>,
}

/// One node of a formed value: a call's argument, or an offset its row takes.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum GoalExpression {
    Datum(GoalDatum),
    Operation {
        row: GoalOperation,
        /// Written operation type arguments after generic substitution.
        type_arguments: Vec<CheckedType>,
        /// Written operation const arguments after generic substitution.
        const_arguments: Vec<CheckedConst>,
        result: CheckedType,
        arguments: Vec<GoalExpression>,
    },
}

impl GoalExpression {
    pub(crate) const fn ty(&self) -> CheckedType {
        match self {
            Self::Datum(datum) => datum.ty(),
            Self::Operation { result, .. } => *result,
        }
    }

    pub(crate) fn with_projection(
        mut self,
        projection: GoalProjection,
        ty: CheckedType,
    ) -> Option<Self> {
        let Self::Datum(datum) = &mut self else {
            return None;
        };
        let projections = datum.projections_mut();
        // [ENT-2] extending a page referent selects storage below it; its
        // page step no longer identifies the borrow's captured extent.
        if let Some(GoalProjection::Page(offset)) = projections.last_mut() {
            *offset = offset.goal_identity();
        }
        projections.push(projection);
        datum.set_ty(ty);
        Some(self)
    }
}

/// One typed leaf of such a value.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum GoalDatum {
    /// A formal is identified by position, not source spelling or declaration.
    Parameter {
        ordinal: u32,
        projections: Vec<GoalProjection>,
        ty: CheckedType,
    },
    /// Named constants retain declaration identity instead of collapsing to
    /// their evaluated value.
    NamedConst {
        declaration: DeclarationId,
        projections: Vec<GoalProjection>,
        ty: CheckedType,
    },
    /// One caller place after lexical resolution. Borrow and reborrow actuals
    /// use their ultimate referent root rather than the temporary holder.
    Place {
        root: BindingId,
        projections: Vec<GoalProjection>,
        ty: CheckedType,
    },
    /// One already-evaluated value that source cannot safely name again.
    ///
    /// The value is scoped to its exact source occurrence and contributes no
    /// place support: it is the immutable mathematical result already
    /// produced at that point, not permission to reread the source expression.
    EvaluatedValue {
        function: FunctionId,
        occurrence: EvaluatedValueOccurrence,
        captured_type: CheckedType,
        projections: Vec<GoalProjection>,
        ty: CheckedType,
    },
    /// Literals retain their exact checked type and mathematical/nominal value.
    Literal(CheckedValue),
}

impl GoalDatum {
    pub(crate) const fn ty(&self) -> CheckedType {
        match self {
            Self::Parameter { ty, .. }
            | Self::NamedConst { ty, .. }
            | Self::Place { ty, .. }
            | Self::EvaluatedValue { ty, .. } => *ty,
            Self::Literal(value) => value.ty(),
        }
    }

    fn projections_mut(&mut self) -> &mut Vec<GoalProjection> {
        match self {
            Self::Parameter { projections, .. }
            | Self::NamedConst { projections, .. }
            | Self::Place { projections, .. }
            | Self::EvaluatedValue { projections, .. } => projections,
            Self::Literal(_) => unreachable!("a literal cannot carry a place projection"),
        }
    }

    fn set_ty(&mut self, new_ty: CheckedType) {
        match self {
            Self::Parameter { ty, .. }
            | Self::NamedConst { ty, .. }
            | Self::Place { ty, .. }
            | Self::EvaluatedValue { ty, .. } => *ty = new_ty,
            Self::Literal(_) => unreachable!("a literal cannot carry a place projection"),
        }
    }
}

/// Structural identity for an already-evaluated, occurrence-local value.
///
/// Call actuals remain distinguishable from proof-obligation operands so
/// FN-8's bind-first diagnostic cannot be selected for an [ENT-6] obligation.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum EvaluatedValueOccurrence {
    CallArgument { call: NodePath, argument: u32 },
}

/// Ordered projection identity within one formal or named-constant datum.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum GoalProjection {
    Deref,
    /// One declared readonly descriptor field [OP-15, MSR-2].
    Measure(CheckedMeasure),
    Field(u32),
    /// One refined enum payload, preserving both the variant and field
    /// identity when a reference actual is substituted [REF-1, ENT-2].
    Payload {
        variant: u32,
        field: u32,
    },
    /// One [OP-4] subscript of the base reached so far, which [MSR-1] admits
    /// in a measure place so that `table[i].len` is a term. The offset is a
    /// logical one, its captured value is immutable once the place is formed
    /// [REF-1], and the obligation it owes is discharged there [MSR-4].
    Subscript(super::places::CapturedValue),
    Page(super::places::CapturedValue),
    /// The entries one `&t^[ks]` formed at a call selects [SHARE-2], by that
    /// formation's own identity.
    Entries(super::places::CapturedValue),
    /// One [REF-4] range step of the base reached so far, both endpoints
    /// captured where the range was formed [REF-1].
    ///
    /// It occurs in exactly one position: the image of a `&[T]` actual that
    /// formed its range at the call and therefore names no binding. A range
    /// reference a binding names carries no step of its own, that binding
    /// being the [ENT-2] measure place `view^`; this projection is what
    /// keeps an anonymous range distinct from the storage it was formed over,
    /// whose `len` is a different quantity [MSR-1].
    Range(super::places::CapturedRange),
    /// One [OP-4] subscript of an [ENT-2] clause (b) place inside a
    /// `contract_block`, whose written offset is a value parameter of the same
    /// callable.
    ///
    /// [ENT-2] admits an offset that is "a written integer literal, a live
    /// `own` fragment-integer tracked place, or an in-scope const generic", and in a
    /// declaration-boundary template a parameter is named by its ordinal and
    /// not by any binding: the caller substitutes its own actual for it, as
    /// [EFF-5] already substitutes a row's index positions. It occurs only
    /// under [`GoalDatum::Parameter`], and both readers -- the caller's
    /// instantiation and the callee body's own reading -- replace it with an
    /// ordinary [`GoalProjection::Subscript`] before any term is interned.
    FormalSubscript {
        ordinal: u32,
    },
    /// A clause (a) offset retaining its parameter ordinal and complete
    /// typed projection until substitution at a call or body entry.
    FormalPlaceSubscript {
        ordinal: u32,
        place: super::places::FormalOffsetId,
        ty: CheckedType,
    },
    FormalPlacePage {
        ordinal: u32,
        place: super::places::FormalOffsetId,
        ty: CheckedType,
    },
}

impl GoalProjection {
    /// The complete storage projection used by ENT-2 terms and ENT-5 kills.
    /// A formal subscript must be instantiated before it can prove separation.
    pub(crate) fn place_step(self) -> super::places::PlaceStep {
        use super::places::{CapturedValue, PlaceStep};
        match self {
            Self::Deref => PlaceStep::Deref,
            Self::Measure(measure) => PlaceStep::Measure(measure),
            Self::Field(field) => PlaceStep::Field(field),
            Self::Payload { variant, field } => PlaceStep::Payload { variant, field },
            Self::Subscript(offset) => PlaceStep::Index(offset),
            Self::Page(offset) => PlaceStep::Page(offset),
            Self::Entries(selection) => PlaceStep::Entries(selection),
            Self::Range(range) => PlaceStep::Range(range),
            Self::FormalSubscript { .. } | Self::FormalPlaceSubscript { .. } => {
                PlaceStep::Index(CapturedValue::unknown())
            }
            Self::FormalPlacePage { .. } => {
                PlaceStep::Page(CapturedValue::unknown())
            }
        }
    }
}

/// [ENT-2, FN-8] the offset one written actual supplies for a formal-valued
/// subscript of a declaration template: a written integer literal, an
/// integer named const, whose value `named` gives, an in-scope const
/// generic, or a clause (a) integer place, each with the identity its body
/// spelling carries. Any other actual names no offset term.
pub(crate) fn actual_offset(
    argument: &GoalExpression,
    places: &super::places::CapturedPlaceTable,
    named: &dyn Fn(DeclarationId) -> Option<u64>,
) -> Option<super::places::CapturedValue> {
    use super::places::{CapturedTerm, CapturedValue};
    let GoalExpression::Datum(datum) = argument else {
        return None;
    };
    let term = match datum {
        GoalDatum::Literal(CheckedValue::Integer { bits, .. }) => CapturedTerm::Literal(*bits),
        GoalDatum::Literal(CheckedValue::ConstGeneric { declaration, .. }) => {
            CapturedTerm::Const(*declaration)
        }
        GoalDatum::Place {
            root, projections, ..
        } if projections.is_empty() => CapturedTerm::Binding(*root),
        GoalDatum::Place {
            root,
            projections,
            ty,
            ..
        } if matches!(ty, CheckedType::Integer(_))
            && projections.iter().all(|projection| {
                matches!(
                    projection,
                    GoalProjection::Deref
                        | GoalProjection::Field(_)
                        | GoalProjection::Payload { .. }
                )
            }) =>
        {
            CapturedTerm::Place(
                places.intern(super::places::ResolvedPlace {
                    atomic_aliases: Vec::new(),
                    root: super::places::PlaceRoot::Binding(*root),
                    path: projections
                        .iter()
                        .map(|projection| projection.place_step())
                        .collect(),
                }),
            )
        }
        GoalDatum::NamedConst {
            declaration,
            projections,
            ..
        } if projections.is_empty() => CapturedTerm::Literal(named(*declaration)?),
        _ => return None,
    };
    Some(CapturedValue::new(CapturedValue::unknown().capture, term).goal_identity())
}

/// Substitute a projected formal offset over the actual's referent identity.
/// The stored suffix excludes the reference formal's leading caret.
pub(crate) fn projected_actual_offset(
    argument: &GoalExpression,
    formal: super::places::FormalOffsetId,
    ty: CheckedType,
    places: &super::places::CapturedPlaceTable,
    named: &dyn Fn(DeclarationId) -> Option<u64>,
) -> Option<super::places::CapturedValue> {
    let mut image = argument.clone();
    for projection in formal_offset_projections(formal, places)? {
        image = image.with_projection(projection, ty)?;
    }
    actual_offset(&image, places, named)
}

/// The relative projection of a formal offset, without its reference caret.
pub(crate) fn formal_offset_projections(
    formal: super::places::FormalOffsetId,
    places: &super::places::CapturedPlaceTable,
) -> Option<Vec<GoalProjection>> {
    places
        .formal(formal)
        .iter()
        .map(|step| match step {
            super::places::PlaceStep::Deref => Some(GoalProjection::Deref),
            super::places::PlaceStep::Field(field) => Some(GoalProjection::Field(*field)),
            super::places::PlaceStep::Payload { variant, field } => Some(GoalProjection::Payload {
                variant: *variant,
                field: *field,
            }),
            _ => None,
        })
        .collect()
}

/// [ENT-2] whether one row is a widening conversion: a bare `cvt::<S, D>`
/// with integer S and D whose pair is whole-type total [OP-6]. Such a
/// conversion denotes its operand's mathematical value, so a relation term
/// or a comparison-origin operand over one is that operand itself.
pub(crate) fn widening_integer_conversion(row: &GoalOperation) -> bool {
    matches!(
        row,
        GoalOperation::NumericConversion {
            mode: CheckedConversionMode::Exact,
            source: source @ (CheckedNumericType::Integer(_) | CheckedNumericType::GenericInteger(_)),
            destination: destination @ (CheckedNumericType::Integer(_) | CheckedNumericType::GenericInteger(_)),
        } if source.converts_totally_to(*destination)
    )
}

/// One structural goal row and its exact selected type/domain identity.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum GoalOperation {
    Integer {
        operation: CheckedIntegerOperation,
        operand_type: CheckedType,
    },
    Float {
        operation: CheckedFloatOperation,
        operand_type: CheckedType,
    },
    NumericConversion {
        mode: CheckedConversionMode,
        source: CheckedNumericType,
        destination: CheckedNumericType,
    },
    Reinterpret {
        source: CheckedNumericType,
        destination: CheckedNumericType,
    },
    /// One [MSR-1] measure of a storage shape [TYPE-9]. The measured kind is
    /// part of the row identity because the measure table gives each its own
    /// row, and the written constant is what a fixed-capacity row carries
    /// [MSR-2].
    ContainerMeasure {
        measure: CheckedMeasure,
        measured: MeasuredKind,
        /// The element type of the measured storage shape.
        element: Option<CheckedElement>,
        /// An `Array` length or constant window capacity; a runtime-capacity
        /// shape stores the corresponding measure and has none here.
        constant: Option<CheckedConst>,
    },
}
