use crate::semantic::check::CheckContext;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::collections::HashSet;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::{
    BuiltinPreludeId, DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production,
    ResolvedTarget, SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
    UnsupportedSemanticFeature,
};

use super::super::model::{
    CheckedConst, CheckedConstant, CheckedConstantId, CheckedEffectStep, CheckedElement,
    CheckedField, CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedStatePath, CheckedType,
    CheckedValue, ConstOperation, FloatType, IntegerType, NominalId, WindowShape,
    evaluate_const_operation,
};
use super::super::places::WindowPart;
use super::floats::parse_float_literal;
use super::generics::GenericSubstitution;
use super::{CheckStop, Checker, EffectRow, FunctionSignature, ParameterSignature, PreludeType};

/// [TYPE-5]'s two sides where a type spelling that takes no type arguments
/// carries a written `<...>` list.
const TYPE5_NO_TARGS_EXPECTED: &str = "this type spelled with no type arguments";
const TYPE5_NO_TARGS_FOUND: &str = "a written `<...>` type-argument list on a type that takes none";
/// The two spellings that carry `Result`'s type arguments.
///
/// This judgment is reached from a type position and from a variant
/// constructor alike, and a writer meeting it at `Ok(value: v)` sees only a
/// constructor name; naming both spellings is what makes the repair
/// mechanical there.
const RESULT_TARGS_EXPECTED: &str = "Result with both type arguments written: as a type `Result<u64, IoError>`, and as a variant constructor `Ok<u64, IoError>(value: v)`";
/// [STOR-8]'s own restructuring, shared by the type and call halves.
pub(super) const STOR8_NO_HEAP: &str =
    "use a constant-capacity shape, or withdraw the no-heap declaration";

const OPTION_TARGS_EXPECTED: &str = "Option with its type argument written: as a type `Option<u64>`, and as a variant constructor `Some<u64>(value: v)`";
/// [EFF-1]'s row conditions, each with the repair it admits. The two the specification alone
/// states, a written measure and a window's part without its length, carry the row's own paths, so
/// their repairs are written in `repairs.rs`.
///
/// The rule text carries every one of these sentences; the diagnostic did not,
/// and the blind-writer trial of 2026-08-28 recorded a writer meeting the
/// repeated-category one — `writes(cwd), writes(out)` — with nothing but the
/// rule number to work from.
const EFF1_CATEGORY_ORDER: &str =
    "a row is written in the canonical order, every `reads` entry before every `writes` entry";
const EFF1_CATEGORY_ORDER_FIX: &str = "write every `reads` entry before the first `writes` entry, and delete each entry whose path is a `writes` entry's path or lies below it, which that `writes` already covers";
const EFF1_ENTRY_ORDER: &str = "a row writes the entries of one category in the order of the parameters at their roots, and those of one parameter in the byte order of their paths";
const EFF1_ENTRY_ORDER_FIX: &str = "reorder the entries: every `reads` entry before the first `writes` entry, within each category the entries of an earlier parameter first, and those of one parameter by the bytes of their paths, as `rows.len` before `rows.next`";
const EFF1_REPEATED_PATH: &str =
    "a row lists each path at most once per category, and this entry repeats one";
const EFF1_REPEATED_PATH_FIX: &str = "delete the repeated entry";
const EFF1_WRITTEN_MEASURE: &str = "a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is";
const EFF1_UNNAMED_LENGTH: &str = "a row that names a part or a page of a window also names that window's length, in either category, or the window itself, since an operation that reaches the part observes the length";
const EFF1_NON_PARAMETER_ROOT: &str = "every effect path is rooted at one reference parameter of the same callable, and this root is not one";
const EFF1_NON_PARAMETER_ROOT_FIX: &str = "root the path at a parameter of this function; a local, a result binder, a region, and an unrelated declaration are never effect roots";
const EFF1_POSITION_NAME: &str = "an index, a range endpoint or a page number in a row is the name of a parameter of the same callable, passed by value with type `u64`, and this name is not one";
const EFF1_FIELD_OF_NON_STRUCT: &str = "each effect-path suffix must select a field, payload, measure, window part, or indexed position admitted by its prefix type";
const EFF1_FIELD_OF_NON_STRUCT_FIX: &str = "select a member or position admitted by the prefix type, or name the reference parameter's complete state; use .inner for Box contents";
const EFF1_UNKNOWN_FIELD: &str =
    "an effect-path suffix names a member its selected type does not declare";
const EFF1_UNKNOWN_FIELD_FIX: &str =
    "name a declared member of that type, or the reference parameter itself";

/// The kind selected at one point in an effect path.
///
/// A range reference carries its element type in [`ParameterSignature::ty`],
/// so that type alone cannot distinguish the range's own `len` from a field
/// or measure of its element. Keep the distinction through the row walk and
/// discard it exactly when an index selects one element.
#[derive(Clone, Copy)]
pub(super) enum SelectedPlaceType {
    Value(CheckedType),
    Range(CheckedType),
    /// A symbolic PRE-1 window part whose element type awaits its operand.
    /// It carries a path identity but admits no further typed projection.
    UnresolvedWindowElement,
}

/// The three positions a row selects by a value parameter's name [EFF-1].
#[derive(Clone, Copy, Eq, PartialEq)]
enum RowPosition {
    Index,
    Range,
    Page,
}

/// One written entry of an effect row [EFF-1], as the conditions on it read
/// it.
struct RowEntry {
    path: CheckedStatePath,
    write: bool,
    /// Its `effect`, where a condition on the entry is cited.
    node: NodeId,
    /// Its parameter's place in the signature and its path's text, which give
    /// the canonical order.
    place: (Option<usize>, String),
    /// The windows of which its path names a part or a page, outermost first.
    windows: Vec<RowWindow>,
}

/// A window a row entry's path goes through at a part or a page.
struct RowWindow {
    path: CheckedStatePath,
    text: String,
}

/// The measure an effect path ends in, as [EFF-1] tells them apart in a write
/// entry. The page count and the length are one word and one checked step, but
/// two measures.
#[derive(Clone, Copy, Eq, PartialEq)]
enum EndMeasure {
    WindowLength,
    PageCount,
    /// The length of one page, which changes only with its window's.
    PageLength,
    /// Fixed when the storage is allocated: a capacity, or the length of an
    /// array or of segments.
    Allocated,
    /// The length of one segment, fixed when all of them are allocated.
    SegmentLength,
    /// Changed in the value that has it, if at all: a ring's head, a key
    /// set's measures, or the length of a range.
    Other,
}

/// One effect path as it is written [EFF-1].
struct WrittenEffectPath {
    path: CheckedStatePath,
    windows: Vec<RowWindow>,
    measure: Option<EndMeasure>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Placement {
    Value,
    Reference,
    BoxContent,
    SharedState,
    Exchange,
}

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn parse_parameters_with(
        &mut self,
        check_context: &CheckContext<'_>,
        function: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<Vec<ParameterSignature>, CheckStop> {
        let Some(list) = self
            .types
            .declarations
            .tree
            .first_child_with(function, Production::ParamList)?
        else {
            return Ok(Vec::new());
        };
        let mut parameters = Vec::new();
        for node in self
            .types
            .declarations
            .tree
            .children_with(list, Production::Param)?
        {
            let declaration = self
                .types
                .declarations
                .declaration_at(node, DeclarationRole::Parameter)?;
            let mode = self.types.declarations.parse_parameter_mode(node)?;
            let ty_node = self
                .types
                .declarations
                .tree
                .first_child_with(node, Production::Type)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            let ty = if mode == CheckedMode::Run {
                self.run_type_argument_with(check_context, ty_node, substitution)?
            } else {
                self.parse_type_with(check_context, ty_node, substitution)?
            };
            // A reference parameter names a path into storage its caller
            // owns, so only the by-value position stores a shape inline.
            self.types.reject_placement(
                ty_node,
                ty,
                if mode == CheckedMode::Own {
                    Placement::Value
                } else {
                    Placement::Reference
                },
                substitution,
            )?;
            parameters.push(ParameterSignature {
                declaration: declaration.id(),
                node_path: self.types.declarations.tree.path(node)?.clone(),
                name: declaration.spelling().to_owned(),
                mode,
                ty,
            });
        }
        Ok(parameters)
    }

    pub(super) fn parse_rtype_with(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(CheckedMode, CheckedType), CheckStop> {
        // `rtype := type` [GRAM-3]: a result is always owned, because a
        // reference never leaves the function that formed it [REF-3].
        let ty = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Type)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let parsed = self.parse_type_with(check_context, ty, substitution)?;
        self.types
            .reject_placement(ty, parsed, Placement::Value, substitution)?;
        Ok((CheckedMode::Own, parsed))
    }

    pub(super) fn parse_type(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<CheckedType, CheckStop> {
        self.parse_type_with(check_context, node, &GenericSubstitution::default())
    }

    pub(super) fn parse_type_with(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<CheckedType, CheckStop> {
        let targs = self.types.declarations.tree.argument_list(node)?;
        if let Some(ty) = self.types.declarations.integer_type(node)? {
            if targs.is_some() {
                return self.types.declarations.issue_node(
                    self.types.declarations.nominal_argument_rule(node)?,
                    node,
                    SemanticIssueKind::type_mismatch(TYPE5_NO_TARGS_EXPECTED, TYPE5_NO_TARGS_FOUND),
                );
            }
            return Ok(CheckedType::Integer(ty));
        }
        if self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::Unit)?
        {
            if targs.is_some() {
                return self.types.declarations.issue_node(
                    self.types.declarations.nominal_argument_rule(node)?,
                    node,
                    SemanticIssueKind::type_mismatch(TYPE5_NO_TARGS_EXPECTED, TYPE5_NO_TARGS_FOUND),
                );
            }
            return Ok(CheckedType::Unit);
        }
        if self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::F32)?
        {
            return Ok(CheckedType::Float(FloatType::F32));
        }
        if self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::F64)?
        {
            return Ok(CheckedType::Float(FloatType::F64));
        }
        if self.types.declarations.tree.names_nominal(node)? {
            let usage =
                self.types
                    .declarations
                    .use_at(check_context, node, LexicalUseRole::Type)?;
            match usage.target() {
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::RUN => {
                    return self.types.declarations.issue_node(
                        SemanticRule::Type8,
                        node,
                        SemanticIssueKind::type_mismatch(
                            "Run<T> only in a parameter kind &Run<T>",
                            "Run used as a type",
                        ),
                    );
                }
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::BOOL => {
                    if targs.is_some() {
                        return self.types.declarations.issue_node(
                            self.types.declarations.nominal_argument_rule(node)?,
                            node,
                            SemanticIssueKind::type_mismatch(
                                TYPE5_NO_TARGS_EXPECTED,
                                TYPE5_NO_TARGS_FOUND,
                            ),
                        );
                    }
                    return Ok(CheckedType::Bool);
                }
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::OPTION => {
                    let value =
                        self.option_type_argument_with(check_context, node, substitution)?;
                    return self
                        .types
                        .prelude_nominals
                        .get(&PreludeType::Option(value))
                        .copied()
                        .map(CheckedType::Nominal)
                        .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into());
                }
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::RESULT => {
                    let (ok, error) =
                        self.result_type_arguments_with(check_context, node, substitution)?;
                    return self
                        .types
                        .prelude_nominals
                        .get(&PreludeType::Result(ok, error))
                        .copied()
                        .map(CheckedType::Nominal)
                        .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into());
                }
                ResolvedTarget::Prelude(id)
                    if matches!(
                        id,
                        crate::BuiltinPreludeId::OVERFLOW_TYPE
                            | crate::BuiltinPreludeId::DIV_ERROR_TYPE
                            | crate::BuiltinPreludeId::NARROW_ERROR_TYPE
                            | crate::BuiltinPreludeId::SCAN_STEP
                            | crate::BuiltinPreludeId::DECISION_STATE
                    ) =>
                {
                    if targs.is_some() {
                        return self.types.declarations.issue_node(
                            self.types.declarations.nominal_argument_rule(node)?,
                            node,
                            SemanticIssueKind::type_mismatch(
                                TYPE5_NO_TARGS_EXPECTED,
                                TYPE5_NO_TARGS_FOUND,
                            ),
                        );
                    }
                    let ty = match id {
                        crate::BuiltinPreludeId::OVERFLOW_TYPE => PreludeType::Overflow,
                        crate::BuiltinPreludeId::DIV_ERROR_TYPE => PreludeType::DivError,
                        crate::BuiltinPreludeId::NARROW_ERROR_TYPE => PreludeType::NarrowError,
                        crate::BuiltinPreludeId::SCAN_STEP => PreludeType::ScanStep,
                        crate::BuiltinPreludeId::DECISION_STATE => PreludeType::DecisionState,
                        _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
                    };
                    return Ok(CheckedType::Nominal(self.types.prelude_nominal(ty)?));
                }
                ResolvedTarget::Prelude(_) => {
                    return self
                        .types
                        .declarations
                        .unsupported(UnsupportedSemanticFeature::PreludeNominalValues, node);
                }
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::NominalType,
                } => {
                    let template_index = *self
                        .types
                        .nominal_templates_by_declaration
                        .get(&declaration)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let template = self
                        .types
                        .nominal_templates
                        .get(template_index)
                        .cloned()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let instance = self.nominal_generic_substitution(
                        check_context,
                        node,
                        &template.generic_parameters,
                        &template.region_parameters,
                        substitution,
                    )?;
                    return self
                        .types
                        .source_nominal_instance(declaration, &instance)
                        .map(CheckedType::Nominal)
                        .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into());
                }
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::GenericType,
                } => {
                    if targs.is_some() {
                        return self.types.declarations.issue_node(
                            self.types.declarations.nominal_argument_rule(node)?,
                            node,
                            SemanticIssueKind::type_mismatch(
                                TYPE5_NO_TARGS_EXPECTED,
                                TYPE5_NO_TARGS_FOUND,
                            ),
                        );
                    }
                    let Some(ty) = substitution.type_argument(declaration) else {
                        return self
                            .types
                            .declarations
                            .unsupported(UnsupportedSemanticFeature::Generics, node);
                    };
                    return Ok(ty);
                }
                ResolvedTarget::Container(id) => {
                    return self.parse_container_type(check_context, node, id, substitution);
                }
                _ => {}
            }
        }
        self.types
            .declarations
            .unsupported(UnsupportedSemanticFeature::CompositeValues, node)
    }

    pub(super) fn result_type_arguments_with(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(CheckedType, CheckedType), CheckStop> {
        let Some(targs) = self.types.declarations.tree.argument_list(node)? else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    RESULT_TARGS_EXPECTED,
                    "Result with no written type-argument list",
                ),
            );
        };
        let arguments = self
            .types
            .declarations
            .tree
            .children_with(targs, Production::Targ)?;
        let [ok, error] = arguments.as_slice() else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "Result<T, E> with exactly two type arguments",
                    "a Result type-argument list of a different length",
                ),
            );
        };
        let Some(ok) = self
            .types
            .declarations
            .tree
            .first_child_with(*ok, Production::Type)?
        else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "a type in each Result type-argument position",
                    "a const argument in a Result type-argument position",
                ),
            );
        };
        let Some(error) = self
            .types
            .declarations
            .tree
            .first_child_with(*error, Production::Type)?
        else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "a type in each Result type-argument position",
                    "a const argument in a Result type-argument position",
                ),
            );
        };
        let ok = self.parse_type_with(check_context, ok, substitution)?;
        let error = self.parse_type_with(check_context, error, substitution)?;
        Ok((ok, error))
    }

    /// One written `Array`, `Slots`, `Ring`, or `Box` type [TYPE-9].
    ///
    /// Each is a TYPEID with `targs` [GRAM-3], read positionally: a shape
    /// takes its element type and, in the constant-capacity form, the type
    /// constant N [CONST-1]; `Box` takes its referent and carries no brand,
    /// there being one heap [STOR-8].
    ///
    /// A runtime-capacity shape may appear only as the content of a `Box`
    /// [TYPE-9]. That is a judgment about the position the type is written
    /// at, not about reading the type, so this function forms the type and
    /// the writing position refuses it.
    fn parse_container_type(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        id: crate::ContainerNominalId,
        substitution: &GenericSubstitution,
    ) -> Result<CheckedType, CheckStop> {
        let shape = crate::container_nominal(id)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .shape;
        let arguments = match self.types.declarations.tree.argument_list(node)? {
            Some(targs) => self
                .types
                .declarations
                .tree
                .children_with(targs, Production::Targ)?,
            None => Vec::new(),
        };
        let expected = match shape {
            crate::ContainerShape::Array => "Array<T, N> or Array<T>",
            crate::ContainerShape::Slots => "Slots<T, N> or Slots<T>",
            crate::ContainerShape::Ring => "Ring<T, N> or Ring<T>",
            crate::ContainerShape::Segments => "Segments<T>",
            crate::ContainerShape::Paged => "Paged<T>",
            crate::ContainerShape::KeySet => "KeySet with no type argument",
            crate::ContainerShape::Entries => "Entries<V> with one value type",
            crate::ContainerShape::Box => "Box<T> with one referent type",
        };
        let mismatch = |found: &str| -> Result<CheckedType, CheckStop> {
            self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(expected, found),
            )
        };
        // [STOR-8] a unit carrying the no-heap declaration cannot name `Box`,
        // a runtime-capacity shape or `Segments`, which is the type half of what that
        // declaration withdraws; the call half is judged at the `call`. A key
        // set's memory is the runtime's, as a shared object's state is, and
        // keyed entries name a table's, so the declaration withdraws neither.
        if self.types.declarations.no_heap
            && names_heap_storage(shape, arguments.len())
            && !self.types.declarations.tree.is_prelude_node(node)?
        {
            return self.types.declarations.issue_node(
                SemanticRule::Prog5,
                node,
                SemanticIssueKind::HeapTypeUnderNoHeap {
                    spelling: expected.to_owned(),
                    mechanical_fix: STOR8_NO_HEAP,
                },
            );
        }
        // [SHARE-1] a key set takes no type argument.
        if shape == crate::ContainerShape::KeySet {
            if !arguments.is_empty() {
                return mismatch("a KeySet type-argument list");
            }
            return Ok(CheckedType::KeySet);
        }
        // [SHARE-2] the entries an entry binding names over a key set: one
        // prelude `Option<V>` place per key.
        if shape == crate::ContainerShape::Entries {
            let [value] = arguments.as_slice() else {
                return mismatch("a Entries type-argument list of a different length");
            };
            let Some(value_node) = self
                .types
                .declarations
                .tree
                .first_child_with(*value, Production::Type)?
            else {
                return mismatch("a const argument in the Entries value position");
            };
            let value = self.parse_type_with(check_context, value_node, substitution)?;
            let entry = CheckedType::Nominal(
                self.types
                    .intern_prelude_nominal(PreludeType::Option(value))?,
            );
            return Ok(CheckedType::Entries {
                element: self.types.intern_element(entry)?,
            });
        }
        if shape == crate::ContainerShape::Box {
            let [referent] = arguments.as_slice() else {
                return mismatch("a Box type-argument list of a different length");
            };
            let Some(referent_node) = self
                .types
                .declarations
                .tree
                .first_child_with(*referent, Production::Type)?
            else {
                return mismatch("a const argument in the Box referent position");
            };
            let referent = self.parse_type_with(check_context, referent_node, substitution)?;
            return self
                .types
                .box_nominals
                .get(&referent)
                .copied()
                .map(CheckedType::Nominal)
                .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into());
        }
        // [TYPE-9]'s two placements: a written type constant is the
        // constant-capacity form, and its absence is the runtime-capacity
        // form, whose capacity is a measure fixed at construction [MSR-1].
        let (element, capacity) = match arguments.as_slice() {
            [element] => (*element, None),
            [element, length] => {
                let Some(length_node) = self
                    .types
                    .declarations
                    .tree
                    .first_child_with(*length, Production::Const)?
                else {
                    return mismatch("a type argument in the capacity position");
                };
                (*element, Some(length_node))
            }
            _ => return mismatch("a type-argument list of a different length"),
        };
        let Some(element_node) = self
            .types
            .declarations
            .tree
            .first_child_with(element, Production::Type)?
        else {
            return mismatch("a const argument in the element position");
        };
        let element_type = self.parse_type_with(check_context, element_node, substitution)?;
        // [CONST-1, PRE-1] a storage shape's capacity is the argument of its
        // declared `const n: u64` parameter.
        let capacity = capacity
            .map(|length| {
                let value =
                    self.parse_const_expression_with(check_context, length, substitution)?;
                self.check_const_argument(check_context, length, value, IntegerType::U64)?;
                Ok::<_, CheckStop>(value)
            })
            .transpose()?;
        match (shape, capacity) {
            // An `Array` has no window: every slot always holds a value and
            // `a.len == a.cap` [WIN-1].
            (crate::ContainerShape::Array, Some(length)) => Ok(CheckedType::Array {
                element: self.types.intern_element(element_type)?,
                length,
            }),
            (crate::ContainerShape::Array, None) => Ok(CheckedType::Buffer {
                element: self.types.intern_element(element_type)?,
            }),
            // The two window shapes in both placements [WIN-1]: the filled
            // prefix is `r.len` and a `Ring` additionally carries the window
            // origin `head`.
            (crate::ContainerShape::Slots, capacity) => Ok(CheckedType::Window {
                shape: WindowShape::Slots,
                element: self.types.intern_element(element_type)?,
                capacity,
            }),
            (crate::ContainerShape::Paged, None) => Ok(CheckedType::Window {
                shape: WindowShape::Paged,
                element: self.types.intern_element(element_type)?,
                capacity: None,
            }),
            (crate::ContainerShape::Paged, Some(_)) => {
                mismatch("a capacity argument, which Paged<T> does not take")
            }
            (crate::ContainerShape::Ring, capacity) => Ok(CheckedType::Window {
                shape: WindowShape::Ring,
                element: self.types.intern_element(element_type)?,
                capacity,
            }),
            // [TYPE-9] segments exist only as `Box` content and have no
            // constant-capacity form.
            (crate::ContainerShape::Segments, None) => Ok(CheckedType::Segments {
                element: self.types.intern_element(element_type)?,
            }),
            (crate::ContainerShape::Segments, Some(_)) => {
                mismatch("a capacity argument, which Segments<T> does not take")
            }
            (
                crate::ContainerShape::Box
                | crate::ContainerShape::KeySet
                | crate::ContainerShape::Entries,
                _,
            ) => Err(SemanticCompilerFailure::InvalidResolution.into()),
        }
    }

    pub(super) fn run_type_argument_with(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<CheckedType, CheckStop> {
        let Some(targs) = self.types.declarations.tree.argument_list(node)? else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "Run<T> with exactly one type argument",
                    "Run with no written type-argument list",
                ),
            );
        };
        let arguments = self
            .types
            .declarations
            .tree
            .children_with(targs, Production::Targ)?;
        let [value] = arguments.as_slice() else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "Run<T> with exactly one type argument",
                    "a Run type-argument list of a different length",
                ),
            );
        };
        let Some(value) = self
            .types
            .declarations
            .tree
            .first_child_with(*value, Production::Type)?
        else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "a type in the Run type-argument position",
                    "a const argument in the Run type-argument position",
                ),
            );
        };
        let value = self.parse_type_with(check_context, value, substitution)?;
        Ok(value)
    }

    pub(super) fn option_type_argument_with(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<CheckedType, CheckStop> {
        let Some(targs) = self.types.declarations.tree.argument_list(node)? else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    OPTION_TARGS_EXPECTED,
                    "Option with no written type-argument list",
                ),
            );
        };
        let arguments = self
            .types
            .declarations
            .tree
            .children_with(targs, Production::Targ)?;
        let [value] = arguments.as_slice() else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "Option<T> with exactly one type argument",
                    "an Option type-argument list of a different length",
                ),
            );
        };
        let Some(value) = self
            .types
            .declarations
            .tree
            .first_child_with(*value, Production::Type)?
        else {
            return self.types.declarations.issue_node(
                self.types.declarations.nominal_argument_rule(node)?,
                node,
                SemanticIssueKind::type_mismatch(
                    "a type in the Option type-argument position",
                    "a const argument in the Option type-argument position",
                ),
            );
        };
        let value = self.parse_type_with(check_context, value, substitution)?;
        Ok(value)
    }

    pub(super) fn parse_const_expression_with(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<CheckedConst, CheckStop> {
        let digits = self
            .types
            .declarations
            .tree
            .direct_tokens_matching(node, &[TerminalPredicate::Digits])?;
        let identifiers = self.types.declarations.tree.direct_identifiers(node)?;
        let mut terms = digits
            .iter()
            .copied()
            .chain(identifiers.iter().copied())
            .collect::<Vec<_>>();
        terms.sort_unstable();
        let Some(operator) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::InfixOp)?
        else {
            let [term] = terms.as_slice() else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            return self.parse_const_term(check_context, node, *term, &identifiers, substitution);
        };
        // The candidate CONST-1 shape: exactly one operation over two terms,
        // evaluated at monomorphization. Both terms concrete evaluates now
        // under the const-eval overflow policy; a symbolic operand interns
        // one symbolic operation instead, and every concrete instantiation
        // re-enters this path with a concrete substitution.
        let operation = self.types.declarations.const_operation(operator)?;
        let [left, right] = terms.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let left = self.parse_const_term(check_context, node, *left, &identifiers, substitution)?;
        let right =
            self.parse_const_term(check_context, node, *right, &identifiers, substitution)?;
        if let (CheckedConst::Value(left), CheckedConst::Value(right)) = (left, right) {
            return evaluate_const_operation(operation, left, right)
                .map(CheckedConst::Value)
                .ok_or_else(|| {
                    self.types.declarations.issue_value(
                        SemanticRule::Const1,
                        node,
                        SemanticIssueKind::ConstEvalOverflow {
                            operation: operation.spelling(),
                        },
                    )
                });
        }
        self.types
            .combine_const(operation, left, right)
            .ok_or_else(|| SemanticCompilerFailure::CounterOverflow.into())
    }

    /// [CONST-1] admits one const argument for a const parameter of integer
    /// type `parameter`: each IDENT term must declare exactly that type, and
    /// the evaluated `value` must lie in its closed range [FORM-7]. A closed
    /// argument's value is concrete wherever it is written; a symbolic one is
    /// judged at each concrete instance, whose substitution evaluates it, as
    /// the u64 domain of [`Self::parse_const_expression_with`] is.
    pub(super) fn check_const_argument(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        value: CheckedConst,
        parameter: IntegerType,
    ) -> Result<(), CheckStop> {
        let terms = self.const_term_types(check_context, node)?;
        if let Some(found) = terms.into_iter().find(|term| *term != parameter) {
            return self.types.declarations.issue_node(
                SemanticRule::Const1,
                node,
                SemanticIssueKind::type_mismatch(
                    self.types
                        .checked_type_name(CheckedType::Integer(parameter))?,
                    self.types.checked_type_name(CheckedType::Integer(found))?,
                ),
            );
        }
        let CheckedConst::Value(value) = value else {
            return Ok(());
        };
        // Every const value is a nonnegative u64, so only the upper end of
        // the closed range can fail.
        let unused_high_bits = 64 - u32::from(parameter.width()) + u32::from(parameter.signed());
        if value <= u64::MAX >> unused_high_bits {
            return Ok(());
        }
        self.types.declarations.issue_node(
            SemanticRule::Const1,
            node,
            SemanticIssueKind::ConstArgumentOutOfRange {
                parameter_type: self
                    .types
                    .checked_type_name(CheckedType::Integer(parameter))?,
                value,
            },
        )
    }

    /// The declared integer type of each IDENT term of `node`, in source
    /// order: a const generic's written `gparam` type [MSR-6] or a named
    /// const's declared type [CONST-2]. [`Self::parse_const_term`] has
    /// already resolved every term to one of the two.
    fn const_term_types(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<Vec<IntegerType>, CheckStop> {
        let uses =
            self.types
                .declarations
                .uses_at_ordered(check_context, node, LexicalUseRole::Const)?;
        uses.iter()
            .map(|usage| match usage.target() {
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::ConstGeneric,
                } => self.types.const_generic_type(declaration),
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::NamedConst,
                } => {
                    let constant = self
                        .types
                        .constants
                        .get(&declaration)
                        .copied()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    match &self.types.constant(constant)?.value {
                        CheckedValue::Integer { ty, .. } => Ok(*ty),
                        _ => Err(SemanticCompilerFailure::InvalidResolution.into()),
                    }
                }
                _ => Err(SemanticCompilerFailure::InvalidResolution.into()),
            })
            .collect()
    }

    /// One `const` term: a bare decimal u64 literal, an integer-typed named
    /// const, or an in-scope const-generic parameter [CONST-1].
    fn parse_const_term(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        terminal: usize,
        identifiers: &[usize],
        substitution: &GenericSubstitution,
    ) -> Result<CheckedConst, CheckStop> {
        let Some(ordinal) = identifiers.iter().position(|entry| *entry == terminal) else {
            return std::str::from_utf8(self.types.declarations.tree.token_bytes(terminal)?)
                .ok()
                .and_then(|digits| digits.parse::<u64>().ok())
                .map(CheckedConst::Value)
                .ok_or_else(|| {
                    self.types.declarations.issue_value(
                        SemanticRule::Const1,
                        node,
                        SemanticIssueKind::InvalidConstValue,
                    )
                });
        };
        let uses =
            self.types
                .declarations
                .uses_at_ordered(check_context, node, LexicalUseRole::Const)?;
        let usage = uses
            .get(ordinal)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let (declaration, named) = match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NamedConst,
            } => (declaration, true),
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::ConstGeneric,
            } => (declaration, false),
            _ => {
                return self.types.declarations.issue_node(
                    SemanticRule::Const1,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            }
        };
        if !named {
            let Some(value) = substitution.const_argument(declaration) else {
                return self
                    .types
                    .declarations
                    .unsupported(UnsupportedSemanticFeature::Generics, node);
            };
            return Ok(value);
        }
        let Some(constant) = self.types.constants.get(&declaration).copied() else {
            if self
                .analysis
                .postcondition_declaration_unavailable(declaration)
            {
                return Err(CheckStop::PostconditionPrerequisiteUnavailable);
            }
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let constant = self.types.constant(constant)?;
        let CheckedValue::Integer { ty, bits } = &constant.value else {
            return self.types.declarations.issue_node(
                SemanticRule::Const1,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        };
        if ty.signed() && bits & (1_u64 << (ty.width() - 1)) != 0 {
            return self.types.declarations.issue_node(
                SemanticRule::Const1,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        }
        Ok(CheckedConst::Value(*bits))
    }

    pub(super) fn parse_const_value(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        expected: CheckedType,
    ) -> Result<CheckedValue, CheckStop> {
        // The construction shape is decided first: its direct tokens include
        // the field-label IDENTs, so the single-identifier reference reader
        // below must never see it.
        if self.types.declarations.tree.names_nominal(node)? {
            return self.parse_const_construction(check_context, node, expected);
        }
        if let Some(literal) = self
            .types
            .declarations
            .tree
            .direct_token_with(node, TerminalPredicate::Literal)?
        {
            let value = self.types.declarations.parse_literal(node, literal)?;
            if value.ty() == expected {
                return Ok(value);
            }
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        }
        if let Some(literal) = self
            .types
            .declarations
            .tree
            .direct_token_with(node, TerminalPredicate::String)?
        {
            // [CONST-2] a STRING defines an `Array<u8, N>` and no other type.
            let CheckedType::Array { element, length } = expected else {
                return self.types.declarations.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            };
            if self.types.element_type(element)? != CheckedType::Integer(IntegerType::U8) {
                return self.types.declarations.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            }
            let length = length
                .value()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            return self
                .types
                .declarations
                .parse_string_constant(node, literal, expected, length);
        }
        if self
            .types
            .declarations
            .tree
            .direct_token_with(node, TerminalPredicate::Identifier)?
            .is_some()
        {
            // CONST-2 permits earlier-constant identifiers only for primitive
            // values. Arrays/runs require lists and structs require a complete
            // construction; physical constant storage cannot authorize an
            // implicit conversion between array and fixed-run source types.
            if !matches!(
                expected,
                CheckedType::Unit | CheckedType::Integer(_) | CheckedType::Float(_)
            ) {
                return self.types.declarations.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            }
            let usage =
                self.types
                    .declarations
                    .use_at(check_context, node, LexicalUseRole::ConstValue)?;
            let ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NamedConst,
            } = usage.target()
            else {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            };
            let Some(id) = self.types.constants.get(&declaration).copied() else {
                if self
                    .analysis
                    .postcondition_declaration_unavailable(declaration)
                {
                    return Err(CheckStop::PostconditionPrerequisiteUnavailable);
                }
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            };
            let constant = self.types.constant(id)?;
            if constant.ty == expected {
                return Ok(constant.value.clone());
            }
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        }
        let CheckedType::Array { element, length } = expected else {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        };
        if !self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::LeftBracket)?
        {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }
        let entries = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Cvalue)?;
        let Some(length) = length.value() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        if u64::try_from(entries.len()).ok() != Some(length) {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        }
        let element_type = self.types.element_type(element)?;
        let mut elements = Vec::with_capacity(entries.len());
        for entry in entries {
            elements.push(self.parse_const_value(check_context, entry, element_type)?);
        }
        Ok(CheckedValue::Array {
            ty: expected,
            elements,
        })
    }

    /// One construction cvalue [CONST-2] totally defining a struct-typed constant, or an enum-typed
    /// one. The constructor's complete instance must match the declared type, and the written
    /// fields must be the declared fields in exact declared order [GRAM-8], each field value a
    /// cvalue of the declared field type.
    fn parse_const_construction(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        expected: CheckedType,
    ) -> Result<CheckedValue, CheckStop> {
        if let Some(value) = self.parse_const_variant(check_context, node, expected)? {
            return Ok(value);
        }
        let CheckedType::Nominal(id) = expected else {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        };
        let declared_fields = {
            let nominal = self.types.nominal(id)?;
            let super::super::model::CheckedNominalKind::Struct { fields } = &nominal.kind else {
                return self.types.declarations.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            };
            fields.clone()
        };
        self.reject_const_field_access(check_context, node, id, None, &declared_fields)?;
        // The constructor is named as the source writes its type, with an
        // instance's type and const arguments [GRAM-3].
        let constructor_name = self.types.checked_type_name(expected)?;
        let (expected_template, expected_arguments) = self
            .types
            .source_nominal_instances
            .get(id.0 as usize)
            .and_then(Option::as_ref)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let usage =
            self.types
                .declarations
                .use_at(check_context, node, LexicalUseRole::Construct)?;
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            // A core prelude constructor never names a const-eligible
            // struct.
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        };
        let written_template = match self
            .types
            .constructor_templates_by_declaration
            .get(&declaration)
        {
            Some(super::ConstructorTemplate::Struct { template }) => *template,
            _ => {
                return self.types.declarations.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            }
        };
        if written_template != expected_template {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        }
        let template = self
            .types
            .nominal_templates
            .get(written_template)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let written_arguments = self.nominal_generic_substitution(
            check_context,
            node,
            &template.generic_parameters,
            &template.region_parameters,
            &GenericSubstitution::default(),
        )?;
        if written_arguments != expected_arguments {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            );
        }
        let fields =
            self.parse_const_fields(check_context, node, constructor_name, &declared_fields)?;
        Ok(CheckedValue::Struct {
            ty: expected,
            fields,
        })
    }

    /// One construction of an enum's variant [CONST-2, TYPE-6] naming the
    /// enum instance `expected` is and writing the variant's payload fields as
    /// a struct's are written; `None` where `expected` is no enum.
    fn parse_const_variant(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        expected: CheckedType,
    ) -> Result<Option<CheckedValue>, CheckStop> {
        let of_enum = match expected {
            CheckedType::Bool => true,
            CheckedType::Nominal(id) => matches!(
                self.types.nominal(id)?.kind,
                CheckedNominalKind::Enum { .. }
            ),
            _ => false,
        };
        if !of_enum {
            return Ok(None);
        }
        let usage =
            self.types
                .declarations
                .use_at(check_context, node, LexicalUseRole::Construct)?;
        let (target, constructor_name) = (usage.target(), usage.spelling().to_owned());
        let constructor = match target {
            ResolvedTarget::Prelude(id @ (BuiltinPreludeId::TRUE | BuiltinPreludeId::FALSE)) => {
                if expected != CheckedType::Bool {
                    return self.invalid_const_value(node);
                }
                self.parse_const_fields(check_context, node, constructor_name, &[])?;
                return Ok(Some(CheckedValue::Bool(id == BuiltinPreludeId::TRUE)));
            }
            ResolvedTarget::Prelude(id) => {
                self.prelude_constructor(check_context, node, id, &GenericSubstitution::default())?
            }
            ResolvedTarget::Source { declaration, .. } => self.source_constructor(
                check_context,
                node,
                declaration,
                &GenericSubstitution::default(),
            )?,
            _ => return self.invalid_const_value(node),
        };
        let super::Constructor::Enum { nominal, variant } = constructor else {
            return self.invalid_const_value(node);
        };
        if expected != CheckedType::Nominal(nominal) {
            return self.invalid_const_value(node);
        }
        let CheckedNominalKind::Enum { variants } = &self.types.nominal(nominal)?.kind else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let selected = variants
            .get(variant as usize)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        self.reject_const_field_access(
            check_context,
            node,
            nominal,
            Some(variant as usize),
            &selected.fields,
        )?;
        let fields =
            self.parse_const_fields(check_context, node, constructor_name, &selected.fields)?;
        Ok(Some(CheckedValue::Enum {
            ty: expected,
            variant: selected.tag,
            fields,
        }))
    }

    fn invalid_const_value<T>(&self, node: NodeId) -> Result<T, CheckStop> {
        self.types.declarations.issue_node(
            SemanticRule::Const2,
            node,
            SemanticIssueKind::InvalidConstValue,
        )
    }

    fn reject_const_field_access(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        owner: NominalId,
        variant: Option<usize>,
        declared: &[CheckedField],
    ) -> Result<(), CheckStop> {
        // [MOD-5, TYPE-2] a const construction names every field, so outside
        // the struct's declaring module each must be published and none may
        // be readonly, exactly as for a runtime construction.
        for (index, field) in declared.iter().enumerate() {
            self.types.reject_inaccessible_field(
                check_context,
                owner,
                variant,
                index,
                &field.name,
                node,
            )?;
            if field.readonly
                && self
                    .types
                    .field_withholds_writes(check_context, owner, field)
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Mod5,
                    node,
                    SemanticIssueKind::InaccessibleField {
                        field: field.name.clone(),
                        reason: "a readonly field takes its value only from its declaring module, so a construction outside that module is refused; use one of its operations",
                    },
                );
            }
        }
        Ok(())
    }

    /// The values the construction at `node` writes for `declared_fields`: each
    /// with its label, in declared order [GRAM-8].
    fn parse_const_fields(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        constructor: String,
        declared_fields: &[CheckedField],
    ) -> Result<Vec<CheckedValue>, CheckStop> {
        let labels = self.types.declarations.tree.direct_identifiers(node)?;
        let values = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Cvalue)?;
        let declared_field_names = declared_fields
            .iter()
            .map(|field| field.name.clone())
            .collect::<Vec<_>>();
        if labels.len() != declared_fields.len() || values.len() != declared_fields.len() {
            return self.types.declarations.issue_node(
                SemanticRule::Gram8,
                node,
                SemanticIssueKind::InvalidConstructionFields {
                    constructor,
                    declared_fields: declared_field_names,
                },
            );
        }
        let mut fields = Vec::with_capacity(declared_fields.len());
        for ((label, value), declared) in labels.iter().zip(&values).zip(declared_fields) {
            if self.types.declarations.tree.token_bytes(*label)? != declared.name.as_bytes() {
                return self.types.declarations.issue_node(
                    SemanticRule::Gram8,
                    node,
                    SemanticIssueKind::InvalidConstructionFields {
                        constructor,
                        declared_fields: declared_field_names,
                    },
                );
            }
            fields.push(self.parse_const_value(check_context, *value, declared.ty)?);
        }
        Ok(fields)
    }

    pub(super) fn parse_const_type(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<CheckedType, CheckStop> {
        self.types
            .declarations
            .reject_ineligible_const_storage(check_context, node)?;
        let ty = self.parse_type(check_context, node)?;
        if self.types.const_item(ty) == Some(true) {
            Ok(ty)
        } else {
            self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::InvalidConstValue,
            )
        }
    }
}

fn parse_integer(bytes: &[u8]) -> Option<CheckedValue> {
    let split = bytes.iter().rposition(|byte| *byte == b'_')?;
    let ty = match bytes.get(split + 1..)? {
        b"i8" => IntegerType::I8,
        b"i16" => IntegerType::I16,
        b"i32" => IntegerType::I32,
        b"i64" => IntegerType::I64,
        b"u8" => IntegerType::U8,
        b"u16" => IntegerType::U16,
        b"u32" => IntegerType::U32,
        b"u64" => IntegerType::U64,
        _ => return None,
    };
    let negative = bytes.first() == Some(&b'-');
    if negative && !ty.signed() {
        return None;
    }
    let digits = bytes.get(usize::from(negative)..split)?;
    if digits.is_empty()
        || (digits.len() > 1 && digits.first() == Some(&b'0'))
        || (negative && digits == b"0")
    {
        return None;
    }
    let magnitude = std::str::from_utf8(digits).ok()?.parse::<u128>().ok()?;
    let width = ty.width();
    let bits = if ty.signed() {
        let maximum = (1_u128 << (width - 1)) - 1;
        let minimum_magnitude = 1_u128 << (width - 1);
        if (!negative && magnitude > maximum) || (negative && magnitude > minimum_magnitude) {
            return None;
        }
        if negative {
            let modulus = 1_u128 << width;
            u64::try_from(modulus - magnitude).ok()?
        } else {
            u64::try_from(magnitude).ok()?
        }
    } else {
        let maximum = (1_u128 << width) - 1;
        if magnitude > maximum {
            return None;
        }
        u64::try_from(magnitude).ok()?
    };
    Some(CheckedValue::Integer { ty, bits })
}

/// The measure-vocabulary candidate for one `.IDENT` spelling [MSR-1,
/// TYPE-10]. A consumer still checks the type the suffix follows: these names
/// reserve nothing and remain ordinary fields of types with no matching row.
pub(super) fn measure_named(spelling: &str) -> Option<CheckedMeasure> {
    match spelling {
        "len" => Some(CheckedMeasure::Length),
        "cap" => Some(CheckedMeasure::Capacity),
        "head" => Some(CheckedMeasure::Head),
        "bytes" => Some(CheckedMeasure::Bytes),
        _ => None,
    }
}

/// The window-part-vocabulary candidate for one `.IDENT` spelling [WIN-2,
/// TYPE-10]. A consumer still checks that the suffix follows a window.
pub(super) fn window_part_named(spelling: &str) -> Option<WindowPart> {
    match spelling {
        "next" => Some(WindowPart::Next),
        "last" => Some(WindowPart::Last),
        "filled" => Some(WindowPart::Filled),
        "free" => Some(WindowPart::Free),
        _ => None,
    }
}

impl<'unit> DeclarationInventory<'unit> {
    pub(super) fn integer_type(&self, node: NodeId) -> Result<Option<IntegerType>, CheckStop> {
        let fixed = [
            (FixedTerminal::I8, IntegerType::I8),
            (FixedTerminal::I16, IntegerType::I16),
            (FixedTerminal::I32, IntegerType::I32),
            (FixedTerminal::I64, IntegerType::I64),
            (FixedTerminal::U8, IntegerType::U8),
            (FixedTerminal::U16, IntegerType::U16),
            (FixedTerminal::U32, IntegerType::U32),
            (FixedTerminal::U64, IntegerType::U64),
        ];
        for (terminal, ty) in fixed {
            if self.tree.has_fixed(node, terminal)? {
                return Ok(Some(ty));
            }
        }
        Ok(None)
    }
    /// The parameter of the same callable a row names at `node`, or `None`
    /// where the name resolves to none [EFF-1].
    fn effect_parameter<'signature>(
        &self,
        node: NodeId,
        role: LexicalUseRole,
        parameters: &'signature [ParameterSignature],
    ) -> Option<&'signature ParameterSignature> {
        let usage = self
            .resolved
            .lexical_uses_at(node)
            .find(|usage| usage.role() == role)?;
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            return None;
        };
        parameters
            .iter()
            .find(|parameter| parameter.declaration == declaration)
    }
    /// The root of one row entry [EFF-1]: one reference parameter of the same
    /// callable, whose complete state a bare parameter names.
    fn effect_root(
        &self,
        effect: NodeId,
        base: NodeId,
        parameters: &[ParameterSignature],
    ) -> Result<(CheckedStatePath, SelectedPlaceType), CheckStop> {
        let Some(parameter) = self.effect_parameter(base, LexicalUseRole::EffectRoot, parameters)
        else {
            return self.invalid_effect_row(effect, EFF1_NON_PARAMETER_ROOT);
        };
        // A by-value parameter has no effect entry [EFF-1, EFF-5].
        if !parameter.mode.is_reference() {
            return self.issue_node(
                SemanticRule::Eff1,
                effect,
                SemanticIssueKind::InvalidEffectRow {
                    reason: EFF1_NON_PARAMETER_ROOT,
                    mechanical_fix: super::repairs::writer_references::by_value_effect_root(
                        &parameter.name,
                    ),
                },
            );
        };
        Ok((
            CheckedStatePath {
                root: parameter.declaration,
                steps: Vec::new(),
            },
            if parameter.mode.is_range() {
                SelectedPlaceType::Range(parameter.ty)
            } else {
                SelectedPlaceType::Value(parameter.ty)
            },
        ))
    }
    fn invalid_effect_row<T>(&self, node: NodeId, reason: &'static str) -> Result<T, CheckStop> {
        let mechanical_fix = if reason == EFF1_UNKNOWN_FIELD {
            EFF1_UNKNOWN_FIELD_FIX
        } else if reason == EFF1_NON_PARAMETER_ROOT {
            EFF1_NON_PARAMETER_ROOT_FIX
        } else {
            EFF1_FIELD_OF_NON_STRUCT_FIX
        };
        self.issue_node(
            SemanticRule::Eff1,
            node,
            SemanticIssueKind::InvalidEffectRow {
                reason,
                mechanical_fix: mechanical_fix.to_owned(),
            },
        )
    }
    /// The one const operation of a candidate-grammar `const` tail. The
    /// grammar reuses `infix_op`; the runtime arithmetic modes are rejected
    /// here, so const evaluation has exactly the five bare spellings and
    /// never overloads a runtime overflow mode [CONST-1].
    fn const_operation(&self, operator: NodeId) -> Result<ConstOperation, CheckStop> {
        let [terminal] = self.tree.direct_token_indices(operator)? else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let spelling = self.tree.token_bytes(*terminal)?;
        if let Some(operation) = ConstOperation::of(spelling) {
            return Ok(operation);
        }
        match spelling {
            b"+wrap" | b"+checked" | b"+sat" | b"-wrap" | b"-checked" | b"-sat" | b"*wrap"
            | b"*checked" | b"*sat" | b"/checked" | b"%checked" => self.issue_node(
                SemanticRule::Const1,
                operator,
                SemanticIssueKind::ConstRuntimeArithmeticMode {
                    mechanical_fix: "write the bare operator: const evaluation rejects overflow at compile time and has no runtime arithmetic modes",
                },
            ),
            _ => Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        }
    }
    /// [CONST-2] reject an ineligible storage shape before parsing types whose
    /// nominal instances need not exist for an ineligible const declaration.
    ///
    /// A const is pure static rodata, so `Box`, `Slots`, and `Ring` are not
    /// const-eligible, and a runtime-capacity `Array<T>` is not either, its
    /// capacity being fixed at a construction a const never performs. The
    /// walk follows only the `Array` element position: an arbitrary nominal
    /// type argument may be phantom and does not itself decide eligibility.
    fn reject_ineligible_const_storage(
        &self,
        check_context: &CheckContext<'_>,
        root: NodeId,
    ) -> Result<(), CheckStop> {
        let mut current = Some(root);
        while let Some(node) = current {
            let shape = self.written_container_shape(check_context, node)?;
            let eligible_array = matches!(shape, Some(crate::ContainerShape::Array))
                && self.written_container_capacity(node)?.is_some();
            if shape.is_some() && !eligible_array {
                return self.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::InvalidConstValue,
                );
            }
            current = if eligible_array {
                self.written_container_element(node)?
            } else {
                None
            };
        }
        Ok(())
    }
    /// The storage shape one written `type` node spells [TYPE-9], or `None`
    /// where the node spells any other type.
    fn written_container_shape(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<Option<crate::ContainerShape>, CheckStop> {
        if !self.tree.names_nominal(node)? {
            return Ok(None);
        }
        let ResolvedTarget::Container(id) = self
            .use_at(check_context, node, LexicalUseRole::Type)?
            .target()
        else {
            return Ok(None);
        };
        Ok(crate::container_nominal(id).map(|nominal| nominal.shape))
    }
    /// The written element `type` node of a storage shape [TYPE-9], which is
    /// its first type argument.
    fn written_container_element(&self, node: NodeId) -> Result<Option<NodeId>, CheckStop> {
        let Some(targs) = self.tree.argument_list(node)? else {
            return Ok(None);
        };
        let arguments = self.tree.children_with(targs, Production::Targ)?;
        let Some(first) = arguments.first() else {
            return Ok(None);
        };
        Ok(self.tree.first_child_with(*first, Production::Type)?)
    }
    /// The written capacity `const` node of a constant-capacity storage shape
    /// [TYPE-9], which is its second type argument.
    fn written_container_capacity(&self, node: NodeId) -> Result<Option<NodeId>, CheckStop> {
        let Some(targs) = self.tree.argument_list(node)? else {
            return Ok(None);
        };
        let arguments = self.tree.children_with(targs, Production::Targ)?;
        let Some(second) = arguments.get(1) else {
            return Ok(None);
        };
        Ok(self.tree.first_child_with(*second, Production::Const)?)
    }
    /// The value of the literal token `literal` written at `node`, judged
    /// by [FORM-7].
    pub(super) fn parse_literal(
        &self,
        node: NodeId,
        literal: usize,
    ) -> Result<CheckedValue, CheckStop> {
        let bytes = self.tree.token_bytes(literal)?;
        if bytes.first() == Some(&crate::syntax::text::CHARACTER_QUOTE) {
            return self.parse_character_literal(node, literal);
        }
        if bytes == b"unit" {
            return Ok(CheckedValue::Unit);
        }
        if bytes.ends_with(b"_f32") || bytes.ends_with(b"_f64") {
            return parse_float_literal(bytes).map_err(|canonical_spelling| {
                let mechanical_fix =
                    super::repairs::float_literal_repair(canonical_spelling.as_deref());
                self.issue_value(
                    SemanticRule::Form7,
                    node,
                    SemanticIssueKind::InvalidFloatLiteral {
                        canonical_spelling,
                        mechanical_fix,
                    },
                )
            });
        }
        parse_integer(bytes).ok_or_else(|| {
            self.issue_value(
                SemanticRule::Form7,
                node,
                SemanticIssueKind::InvalidIntegerLiteral,
            )
        })
    }
}

impl<'unit> TypeContext<'unit> {
    /// The element type of a storage shape [TYPE-9], or `None` where the type
    /// is not one.
    pub(in crate::semantic::check) fn container_element_type(
        &self,
        ty: CheckedType,
    ) -> Result<Option<CheckedType>, CheckStop> {
        ty.storage_element()
            .map(|element| self.element_type(element))
            .transpose()
    }
    /// The place a row position selects of `selected`, or `None` where the
    /// type supplies no such step [EFF-1]. An index selects as the type's
    /// Subscript cell says [TYPE-12], an element or a whole segment, and a
    /// range selects a run where the type forms one [REF-4].
    fn effect_selected_position(
        &self,
        selected: SelectedPlaceType,
        position: RowPosition,
    ) -> Result<Option<SelectedPlaceType>, CheckStop> {
        let (element, run) = match selected {
            SelectedPlaceType::Range(element) => (element, position != RowPosition::Index),
            SelectedPlaceType::Value(ty) => {
                let Some(element) = self.container_element_type(ty)? else {
                    return Ok(None);
                };
                let segments = matches!(ty, CheckedType::Segments { .. });
                let rangeless = segments
                    || matches!(
                        ty,
                        CheckedType::Entries { .. }
                            | CheckedType::Window {
                                shape: WindowShape::Ring,
                                ..
                            }
                    );
                if position == RowPosition::Range && rangeless {
                    return Ok(None);
                }
                (element, position != RowPosition::Index || segments)
            }
            SelectedPlaceType::UnresolvedWindowElement => return Ok(None),
        };
        Ok(Some(if run {
            SelectedPlaceType::Range(element)
        } else {
            SelectedPlaceType::Value(element)
        }))
    }
    pub(super) fn constant(&self, id: CheckedConstantId) -> Result<&CheckedConstant, CheckStop> {
        self.checked_constants
            .get(id.0 as usize)
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    /// Resolve one checked-program-local structural element handle.
    pub(in crate::semantic) fn element_type(
        &self,
        element: CheckedElement,
    ) -> Result<CheckedType, CheckStop> {
        self.elements
            .get(element.0 as usize)
            .copied()
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    /// Hash-cons the complete slot type. Children have already been formed by
    /// the ordinary type parser, so structural edges always point backwards.
    pub(in crate::semantic) fn intern_element(
        &mut self,
        ty: CheckedType,
    ) -> Result<CheckedElement, CheckStop> {
        if let Some(element) = self.element_ids.get(&ty).copied() {
            return Ok(element);
        }
        let element = CheckedElement(
            u32::try_from(self.elements.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
        );
        self.elements.push(ty);
        self.element_ids.insert(ty, element);
        Ok(element)
    }
    /// Judge TYPE-9 homes through the concrete type and attribute an instance
    /// refusal to the argument that puts its parameter in the refused position.
    pub(super) fn reject_placement(
        &self,
        node: NodeId,
        ty: CheckedType,
        position: Placement,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        fn visit(
            cx: &TypeContext<'_>,
            ty: CheckedType,
            position: Placement,
            seen: &mut HashSet<CheckedType>,
        ) -> Option<(CheckedType, Placement)> {
            let runtime = matches!(
                ty,
                CheckedType::Buffer { .. }
                    | CheckedType::Segments { .. }
                    | CheckedType::Window { capacity: None, .. }
            );
            if runtime && !matches!(position, Placement::BoxContent | Placement::Reference) {
                return Some((ty, position));
            }
            if !seen.insert(ty) {
                return None;
            }
            match ty {
                CheckedType::Nominal(id) => match &cx.nominals[id.0 as usize].kind {
                    CheckedNominalKind::Box { content, .. } => visit(
                        cx,
                        content.read(),
                        if content.is_frozen() {
                            Placement::Value
                        } else {
                            Placement::BoxContent
                        },
                        seen,
                    ),
                    CheckedNominalKind::Shared {
                        state,
                        shape: super::super::model::CheckedShared::Object,
                    } => visit(cx, *state, Placement::SharedState, seen),
                    CheckedNominalKind::Shared { state, .. } => {
                        visit(cx, *state, Placement::Value, seen)
                    }
                    CheckedNominalKind::Struct { fields } => fields
                        .iter()
                        .find_map(|f| visit(cx, f.ty, Placement::Value, seen)),
                    CheckedNominalKind::Enum { variants } => variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .find_map(|f| visit(cx, f.ty, Placement::Value, seen)),
                    _ => None,
                },
                CheckedType::Array { element, .. }
                | CheckedType::Buffer { element }
                | CheckedType::Segments { element }
                | CheckedType::Window { element, .. }
                | CheckedType::Entries { element } => {
                    visit(cx, cx.elements[element.0 as usize], Placement::Value, seen)
                }
                _ => None,
            }
        }
        let Some((found, refused_position)) = visit(self, ty, position, &mut HashSet::new()) else {
            return Ok(());
        };
        // Compiler-owned generic records are checked at their concrete call below.
        if self.declarations.tree.is_prelude_node(node)? {
            return Ok(());
        }
        let owner = self.declarations.tree.path(node)?.components();
        let parameter_uses = if matches!(position, Placement::Exchange)
            && let Some(parameter) = self.behavior.exchange_parameters.get(&node)
        {
            vec![*parameter]
        } else {
            // A written `fn swap::<T>` can be resolved concretely before
            // the canonical symbolic body records its exchange. Its targ
            // still names the supplying parameter directly [TYPE-9, FN-2].
            self.declarations
                .resolved
                .lexical_uses()
                .iter()
                .filter_map(|usage| {
                    if !usage.origin().node().components().starts_with(owner) {
                        return None;
                    }
                    match usage.target() {
                        ResolvedTarget::Source {
                            declaration,
                            class: DeclarationClass::GenericType,
                        } => Some(declaration),
                        _ => None,
                    }
                })
                .collect::<Vec<_>>()
        };
        let mut source = node;
        for (key, argument) in substitution.entries() {
            let super::generics::GenericArgument::Type(argument) = argument else {
                continue;
            };
            let super::generics::GenericParameterKey::Source(declaration) = key else {
                continue;
            };
            if (!parameter_uses.is_empty() || matches!(position, Placement::Exchange))
                && !parameter_uses.contains(declaration)
            {
                continue;
            }
            if visit(self, *argument, Placement::Value, &mut HashSet::new()).map(|(ty, _)| ty)
                == Some(found)
            {
                source = self.behavior_binding_site(node, *key, substitution)?;
                if source != node {
                    break;
                }
            }
        }
        let mechanical_fix = if source != node {
            let position = match refused_position {
                Placement::Value => "an inline value",
                Placement::Reference => "a reference referent",
                Placement::BoxContent => "Box content",
                Placement::SharedState => "shared-object state",
                Placement::Exchange => "the exchange of a `swap`",
            };
            let repair = if matches!(refused_position, Placement::Exchange) {
                "swap the owning `Box` values instead of their contents"
            } else {
                "put the runtime-capacity storage behind a Box and pass a reference to its content"
            };
            format!(
                "this type argument would place `{}` as {position}; {repair}",
                self.checked_type_name(found)?
            )
        } else if matches!(refused_position, Placement::Exchange) {
            "swap the owning `Box` values instead of their contents".to_owned()
        } else if matches!(
            found,
            CheckedType::Segments { .. }
                | CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                }
        ) {
            super::repairs::INLINE_SEGMENTS_OR_PAGED.to_owned()
        } else {
            super::repairs::INLINE_RUNTIME_STORAGE.to_owned()
        };
        self.declarations.issue_node(
            SemanticRule::Type9,
            source,
            SemanticIssueKind::InvalidRestrictedTypePlacement {
                spelling: self.checked_type_name(found)?,
                mechanical_fix,
            },
        )
    }
    /// Only the order relative to the settling state matters [SHARE-2].
    /// Built-ins precede it, and source types compare by declaring module
    /// and name. No two ordinary states need their arguments compared.
    pub(super) fn atomic_type_order(&self, ty: CheckedType) -> Result<Vec<String>, CheckStop> {
        if let CheckedType::Nominal(id) = ty {
            if let Some((template, _)) = &self.source_nominal_instances[id.0 as usize] {
                let template = &self.nominal_templates[*template];
                if !matches!(
                    template.name.as_str(),
                    "Box"
                        | "Shared"
                        | "SharedRead"
                        | "ConcurrentHashMap"
                        | "Option"
                        | "Result"
                        | "Overflow"
                        | "DivError"
                        | "NarrowError"
                        | "ScanStep"
                ) {
                    let base = self
                        .declarations
                        .module_symbol_base(template.declaration, &template.name);
                    let (module, name) = base.rsplit_once('.').unwrap_or(("", base.as_str()));
                    return Ok(vec![module.to_owned(), name.to_owned()]);
                }
            } else if self.prelude_type(id).is_none() {
                return Ok(vec![self.checked_type_name(ty)?]);
            }
        }
        Ok(Vec::new())
    }

    /// [EFF-1] one written row: every `reads` entry before every `writes`
    /// entry, each entry naming exactly one path, each path written at most
    /// once per category, and no entry another entry covers: nothing at or
    /// below the path of a `writes` entry, and no `reads` entry below the path
    /// of another `reads` entry.
    ///
    /// `pure` is the unique spelling of the empty row. Allocation and release carry no effect entry
    /// at all [STOR-8], so the row has exactly these two categories. The entries of one category
    /// follow the order of the parameters at their roots, and those of one parameter the byte order
    /// of their paths. [EFF-1] also refuses a written measure other than a window's `len`, and a
    /// part or a page of a window whose length the row does not name.
    pub(super) fn parse_effects(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        parameters: &[ParameterSignature],
    ) -> Result<EffectRow, CheckStop> {
        if self
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::Pure)?
        {
            return Ok(EffectRow::PURE);
        }
        let effects = self
            .declarations
            .tree
            .children_with(node, Production::Effect)?;
        let mut previous = None;
        let mut declared = EffectRow::PURE;
        let mut written = [Vec::new(), Vec::new()];
        // The last entry of each category: its parameter's place in the
        // signature and its path's text.
        let mut placed: [Option<(Option<usize>, String)>; 2] = [None, None];
        // Every entry in written order with its category and `effect` node,
        // for the subsumption judgment once the whole row is read.
        let mut entries: Vec<RowEntry> = Vec::new();
        for effect in effects {
            let ordinal = if self
                .declarations
                .tree
                .has_fixed(effect, FixedTerminal::Reads)?
            {
                0_usize
            } else if self
                .declarations
                .tree
                .has_fixed(effect, FixedTerminal::Writes)?
            {
                1
            } else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            // [EFF-1] "A category may appear more than once in one row, and
            // the canonical order is every `reads` entry before every
            // `writes` entry"; only a descending step is the rejection.
            if previous.is_some_and(|last| last > ordinal) {
                return self.declarations.issue_node(
                    SemanticRule::Eff1,
                    node,
                    SemanticIssueKind::InvalidEffectRow {
                        reason: EFF1_CATEGORY_ORDER,
                        mechanical_fix: EFF1_CATEGORY_ORDER_FIX.to_owned(),
                    },
                );
            }
            previous = Some(ordinal);
            for (path_node, written_path) in self.effect_paths(check_context, effect, parameters)? {
                let WrittenEffectPath {
                    path,
                    windows,
                    measure,
                } = written_path;
                let place = (
                    parameters
                        .iter()
                        .position(|parameter| parameter.declaration == path.root),
                    self.declarations.tree.source_spelling(path_node)?,
                );
                // [EFF-1] the canonical order within a category.
                let named = Some(place.clone());
                if placed[ordinal] > named {
                    return self.declarations.issue_node(
                        SemanticRule::Eff1,
                        node,
                        SemanticIssueKind::InvalidEffectRow {
                            reason: EFF1_ENTRY_ORDER,
                            mechanical_fix: EFF1_ENTRY_ORDER_FIX.to_owned(),
                        },
                    );
                }
                placed[ordinal] = named;
                if ordinal == 1
                    && let Some(measure) = measure
                    && measure != EndMeasure::WindowLength
                {
                    return self
                        .written_measure(effect, &path, &place.1, measure, &windows, &entries);
                }
                // [EFF-1] "A row lists each path at most once per category,
                // and a repeated entry is an EFF-1 rejection at that
                // `effect`."
                if written[ordinal].contains(&path) {
                    return self.declarations.issue_node(
                        SemanticRule::Eff1,
                        effect,
                        SemanticIssueKind::InvalidEffectRow {
                            reason: EFF1_REPEATED_PATH,
                            mechanical_fix: EFF1_REPEATED_PATH_FIX.to_owned(),
                        },
                    );
                }
                written[ordinal].push(path.clone());
                entries.push(RowEntry {
                    path: path.clone(),
                    write: ordinal == 1,
                    node: effect,
                    place,
                    windows,
                });
                if ordinal == 0 {
                    declared.add_read(path);
                } else {
                    declared.add_write(path);
                }
            }
        }
        // [EFF-1] a `writes` entry states every access at or below its path
        // and a `reads` entry every observation at or below its path, so an
        // entry that another entry of the row covers is a second spelling of
        // what that entry already states [FORM-1]: a `writes` entry covers
        // every entry at or below it, and a `reads` entry every `reads` entry
        // at or below it. "At or below" is [EFF-2]'s covering relation: one
        // root and a step prefix. Two entries of one category and one path
        // were already refused above as a repeated entry, so a cover of the
        // same category reaching this pass is a proper prefix. The first such
        // entry in written order is refused at its own `effect`, naming the
        // first entry that covers it; EFF-1 names no restructuring, so none is
        // carried.
        for (index, entry) in entries.iter().enumerate() {
            let covering = entries.iter().enumerate().find(|(other, cover)| {
                *other != index
                    && (cover.write || !entry.write)
                    && lies_at_or_below(&entry.path, &cover.path)
            });
            if let Some((_, covering)) = covering {
                return self.declarations.issue_node(
                    SemanticRule::Eff1,
                    entry.node,
                    SemanticIssueKind::SubsumedEffectEntry {
                        entry: self.declarations.tree.source_spelling(entry.node)?,
                        covering: self.declarations.tree.source_spelling(covering.node)?,
                    },
                );
            }
        }
        self.lengths_named(&entries)?;
        Ok(declared)
    }
    /// [EFF-1] a write entry that names a measure other than a window's `len`,
    /// after the entries `before` it.
    fn written_measure<T>(
        &self,
        effect: NodeId,
        path: &CheckedStatePath,
        text: &str,
        measure: EndMeasure,
        windows: &[RowWindow],
        before: &[RowEntry],
    ) -> Result<T, CheckStop> {
        // The entry a function that changes the measure writes in its place.
        // The canonical order puts every entry at or above it before this one.
        let invalid = SemanticCompilerFailure::InvalidCanonicalTree;
        let (_, holder) = path.steps.split_last().ok_or(invalid)?;
        let (holder_text, _) = text.rsplit_once('.').ok_or(invalid)?;
        // A length that takes the entry's place covers a read of the page
        // count too, which is one path with it.
        let mut page_count = None;
        let (steps, instead) = match measure {
            EndMeasure::PageCount | EndMeasure::PageLength => {
                let window = if measure == EndMeasure::PageLength {
                    holder.split_last().ok_or(invalid)?.1
                } else {
                    holder
                };
                let (window_text, _) = text.rsplit_once(".pages").ok_or(invalid)?;
                let mut steps = window.to_vec();
                steps.push(CheckedEffectStep::Measure(CheckedMeasure::Length));
                page_count = Some(format!("{window_text}.pages.len"));
                (steps, format!("{window_text}.len"))
            }
            EndMeasure::Allocated | EndMeasure::SegmentLength => {
                let (storage, storage_text) = if measure == EndMeasure::SegmentLength {
                    let (_, segments) = holder.split_last().ok_or(invalid)?;
                    (segments, holder_text.rsplit_once('[').ok_or(invalid)?.0)
                } else {
                    (holder, holder_text)
                };
                match storage.split_last() {
                    // The content of a `Box` gets another such measure only
                    // with another allocation, which writes the `Box` [OP-10].
                    Some((CheckedEffectStep::Deref, cell)) => (
                        cell.to_vec(),
                        storage_text
                            .strip_suffix(".inner")
                            .ok_or(invalid)?
                            .to_owned(),
                    ),
                    _ => (holder.to_vec(), holder_text.to_owned()),
                }
            }
            EndMeasure::WindowLength | EndMeasure::Other => {
                (holder.to_vec(), holder_text.to_owned())
            }
        };
        let written = before.iter().any(|entry| {
            entry.write && entry.path.root == path.root && steps.starts_with(&entry.path.steps)
        });
        // A part or a page the new entry still names needs its window's length,
        // which an entry after this one may name.
        let unnamed = windows
            .iter()
            .filter(|window| {
                let at = window.path.steps.len();
                steps
                    .get(at)
                    .is_some_and(|step| path.steps.get(at) == Some(step))
                    && !names_length(before, &window.path)
            })
            .map(|window| window.text.as_str())
            .collect::<Vec<_>>();
        self.declarations.issue_node(
            SemanticRule::Eff1,
            effect,
            SemanticIssueKind::InvalidEffectRow {
                reason: EFF1_WRITTEN_MEASURE,
                mechanical_fix: super::repairs::written_measure_repair(
                    text,
                    (!written).then_some(instead.as_str()),
                    page_count.as_deref(),
                    &unnamed,
                ),
            },
        )
    }
    /// [EFF-1] the row names the length of each window of which an entry names
    /// a part or a page: by an entry for that length, or by one for the window
    /// or a place above it.
    fn lengths_named(&self, entries: &[RowEntry]) -> Result<(), CheckStop> {
        let mut unnamed: Vec<(&RowEntry, &RowWindow)> = Vec::new();
        for entry in entries {
            for window in &entry.windows {
                if !names_length(entries, &window.path)
                    && !unnamed.iter().any(|(_, listed)| listed.path == window.path)
                {
                    unnamed.push((entry, window));
                }
            }
        }
        let Some((cited, _)) = unnamed.first() else {
            return Ok(());
        };
        let row = |write: bool| {
            let mut row = entries
                .iter()
                .map(|entry| (entry.write, entry.place.clone()))
                .chain(unnamed.iter().map(|(entry, window)| {
                    (write, (entry.place.0, format!("{}.len", window.text)))
                }))
                .collect::<Vec<_>>();
            row.sort();
            row.into_iter()
                .map(|(write, (_, path))| {
                    format!("{}({path})", if write { "writes" } else { "reads" })
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        let windows = unnamed
            .iter()
            .map(|(_, window)| window.text.as_str())
            .collect::<Vec<_>>();
        self.declarations.issue_node(
            SemanticRule::Eff1,
            cited.node,
            SemanticIssueKind::InvalidEffectRow {
                reason: EFF1_UNNAMED_LENGTH,
                mechanical_fix: super::repairs::unnamed_length_repair(
                    &windows,
                    &row(false),
                    &row(true),
                    &self.declarations.tree.source_spelling(cited.node)?,
                ),
            },
        )
    }
    fn effect_paths(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        parameters: &[ParameterSignature],
    ) -> Result<Vec<(NodeId, WrittenEffectPath)>, CheckStop> {
        let mut paths = Vec::new();
        for path_node in self
            .declarations
            .tree
            .children_with(node, Production::EffectPath)?
        {
            paths.push((
                path_node,
                self.effect_path(check_context, node, path_node, parameters)?,
            ));
        }
        Ok(paths)
    }
    /// One checked effect path in its canonical source spelling [EFF-1].
    /// Keep the selected value or range type through every selector, so
    /// fields and payloads below an indexed Box retain their declared names.
    /// A checked path with no matching declaration is an internal resolution
    /// failure, never a source repair containing field or payload ordinals.
    pub(super) fn render_effect_path(
        &self,
        path: &CheckedStatePath,
        signature: &FunctionSignature,
    ) -> Result<String, CheckStop> {
        let parameter = signature
            .parameters
            .iter()
            .find(|parameter| parameter.declaration == path.root)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let mut rendered = parameter.name.clone();
        let mut selected = if parameter.mode.is_range() {
            SelectedPlaceType::Range(parameter.ty)
        } else {
            SelectedPlaceType::Value(parameter.ty)
        };
        for step in &path.steps {
            match *step {
                CheckedEffectStep::Field(field) => {
                    let SelectedPlaceType::Value(CheckedType::Nominal(nominal)) = selected else {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    };
                    let CheckedNominalKind::Struct { fields } = &self.nominal(nominal)?.kind else {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    };
                    let field = fields
                        .get(field as usize)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    rendered.push('.');
                    rendered.push_str(&field.name);
                    selected = SelectedPlaceType::Value(field.ty);
                }
                CheckedEffectStep::Deref => {
                    let SelectedPlaceType::Value(ty) = selected else {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    };
                    let referent = self
                        .box_content(ty)?
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    rendered.push_str(".inner");
                    selected = SelectedPlaceType::Value(referent);
                }
                CheckedEffectStep::Payload { variant, field } => {
                    let SelectedPlaceType::Value(CheckedType::Nominal(nominal)) = selected else {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    };
                    let CheckedNominalKind::Enum { variants } = &self.nominal(nominal)?.kind else {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    };
                    let variant = variants
                        .get(variant as usize)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let field = variant
                        .fields
                        .get(field as usize)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    rendered.push_str(&format!(".{}.{}", variant.name, field.name));
                    selected = SelectedPlaceType::Value(field.ty);
                }
                CheckedEffectStep::Page(index)
                | CheckedEffectStep::Index(index)
                | CheckedEffectStep::Range { start: index, .. } => {
                    let position = match *step {
                        CheckedEffectStep::Page(_) => RowPosition::Page,
                        CheckedEffectStep::Range { .. } => RowPosition::Range,
                        _ => RowPosition::Index,
                    };
                    selected = self
                        .effect_selected_position(selected, position)?
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let index = self.declarations.declaration_spelling(index)?;
                    match *step {
                        CheckedEffectStep::Page(_) => {
                            rendered.push_str(&format!(".pages[{index}]"));
                        }
                        CheckedEffectStep::Range { end, .. } => {
                            rendered.push_str(&format!(
                                "[{index}..{}]",
                                self.declarations.declaration_spelling(end)?
                            ));
                        }
                        _ => {
                            rendered.push_str(&format!("[{index}]"));
                        }
                    };
                }
                CheckedEffectStep::Part(part) => {
                    let SelectedPlaceType::Value(ty) = selected else {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    };
                    rendered.push('.');
                    rendered.push_str(part.spelling());
                    selected = if matches!(ty, CheckedType::Generic(declaration)
                        if self.declarations.is_window_type_parameter(declaration)?)
                    {
                        SelectedPlaceType::UnresolvedWindowElement
                    } else {
                        SelectedPlaceType::Value(self.container_element_type(ty)?.unwrap_or(ty))
                    };
                }
                CheckedEffectStep::Measure(measure) => {
                    rendered.push('.');
                    rendered.push_str(measure.spelling());
                    selected = SelectedPlaceType::Value(CheckedType::Integer(IntegerType::U64));
                }
            }
        }
        Ok(rendered)
    }
    /// One `effect_path := epbase epsuffix*` [EFF-1], with the windows it goes
    /// through at a part or a page and the measure it ends in.
    ///
    /// `epbase := IDENT` names the reference parameter's selected storage;
    /// the row has no source `^` suffix.
    fn effect_path(
        &self,
        check_context: &CheckContext<'_>,
        effect: NodeId,
        path_node: NodeId,
        parameters: &[ParameterSignature],
    ) -> Result<WrittenEffectPath, CheckStop> {
        let base = self
            .declarations
            .tree
            .first_child_with(path_node, Production::Epbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let (mut path, mut ty) = self.declarations.effect_root(effect, base, parameters)?;
        let mut text = self.declarations.tree.source_spelling(base)?;
        let mut windows = Vec::new();
        let mut measure = None;
        // The repair at the first position whose name is no `u64` value
        // parameter, refused once every step has formed.
        let mut misnamed: Option<String> = None;
        let suffixes = self
            .declarations
            .tree
            .children_with(path_node, Production::Epsuffix)?;
        let mut suffixes = suffixes.into_iter();
        while let Some(suffix) = suffixes.next() {
            if matches!(
                ty,
                SelectedPlaceType::Value(CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                })
            ) && self.declarations.tree.source_spelling(suffix)? == ".pages"
            {
                let Some(next) = suffixes.next() else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                let next_text = self.declarations.tree.source_spelling(next)?;
                if next_text == ".len" {
                    measure = Some(EndMeasure::PageCount);
                    path.steps
                        .push(CheckedEffectStep::Measure(CheckedMeasure::Length));
                    ty = SelectedPlaceType::Value(CheckedType::Integer(IntegerType::U64));
                } else {
                    if !self
                        .declarations
                        .tree
                        .has_fixed(next, FixedTerminal::LeftBracket)?
                        || self
                            .declarations
                            .tree
                            .first_child_with(next, Production::Erange)?
                            .is_some()
                    {
                        return self
                            .declarations
                            .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                    }
                    ty = self
                        .effect_selected_position(ty, RowPosition::Page)?
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    windows.push(RowWindow {
                        path: path.clone(),
                        text: text.clone(),
                    });
                    match self.effect_position_name(effect, next, parameters)? {
                        Ok(index) => path.steps.push(CheckedEffectStep::Page(index)),
                        Err(repair) => {
                            misnamed.get_or_insert(repair);
                        }
                    }
                }
                text.push_str(".pages");
                text.push_str(&next_text);
                continue;
            }
            if self
                .declarations
                .tree
                .has_fixed(suffix, FixedTerminal::LeftBracket)?
            {
                let (step, next) = self.effect_index_step(effect, suffix, ty, parameters)?;
                match step {
                    Ok(step) => path.steps.push(step),
                    Err(repair) => {
                        misnamed.get_or_insert(repair);
                    }
                }
                text.push_str(&self.declarations.tree.source_spelling(suffix)?);
                ty = next;
                continue;
            }
            let (step, next) = self.effect_step(check_context, effect, path_node, suffix, ty)?;
            match step {
                CheckedEffectStep::Part(_) => windows.push(RowWindow {
                    path: path.clone(),
                    text: text.clone(),
                }),
                CheckedEffectStep::Measure(CheckedMeasure::Length)
                    if self.selects_window(ty)? =>
                {
                    measure = Some(EndMeasure::WindowLength);
                }
                CheckedEffectStep::Measure(named) => {
                    measure = Some(match (ty, path.steps.last()) {
                        (SelectedPlaceType::Range(_), Some(CheckedEffectStep::Page(_))) => {
                            EndMeasure::PageLength
                        }
                        // An index step that selects a run selects a segment.
                        (SelectedPlaceType::Range(_), Some(CheckedEffectStep::Index(_))) => {
                            EndMeasure::SegmentLength
                        }
                        (
                            SelectedPlaceType::Range(_)
                            | SelectedPlaceType::Value(CheckedType::KeySet),
                            _,
                        ) => EndMeasure::Other,
                        _ if named == CheckedMeasure::Head => EndMeasure::Other,
                        _ => EndMeasure::Allocated,
                    });
                }
                _ => {}
            }
            path.steps.push(step);
            text.push_str(&self.declarations.tree.source_spelling(suffix)?);
            ty = next;
        }
        if let Some(mechanical_fix) = misnamed {
            return self.declarations.issue_node(
                SemanticRule::Eff1,
                effect,
                SemanticIssueKind::InvalidEffectRow {
                    reason: EFF1_POSITION_NAME,
                    mechanical_fix,
                },
            );
        }
        Ok(WrittenEffectPath {
            path,
            windows,
            measure,
        })
    }
    /// Whether an effect path's prefix selects a window [WIN-1]: a value of a
    /// type with a length and a capacity, or of PRE-1's W or X, which a window
    /// type stands for [OP-10].
    fn selects_window(&self, selected: SelectedPlaceType) -> Result<bool, CheckStop> {
        Ok(match selected {
            SelectedPlaceType::Value(CheckedType::Generic(declaration)) => {
                self.declarations.is_window_type_parameter(declaration)?
            }
            SelectedPlaceType::Value(ty) => matches!(ty, CheckedType::Window { .. }),
            SelectedPlaceType::Range(_) | SelectedPlaceType::UnresolvedWindowElement => false,
        })
    }
    /// One `"." IDENT` or `"." TYPEID "." IDENT` suffix [EFF-1], with the type
    /// it selects.
    ///
    /// A one-name `.IDENT` suffix is a struct field, a measure, or a window
    /// part [TYPE-10, WIN-2]. The spelling reserves nothing: the type selected
    /// by the preceding path decides whether the measure/part vocabulary
    /// applies, and every other type takes the ordinary field walk.
    fn effect_step(
        &self,
        check_context: &CheckContext<'_>,
        effect: NodeId,
        path_node: NodeId,
        suffix: NodeId,
        selected: SelectedPlaceType,
    ) -> Result<(CheckedEffectStep, SelectedPlaceType), CheckStop> {
        let mut names = self
            .declarations
            .resolved
            .deferred_uses_at(suffix)
            .filter(|field| {
                matches!(
                    field.role(),
                    crate::DeferredUseRole::EffectField | crate::DeferredUseRole::PayloadVariant
                )
            })
            .collect::<Vec<_>>();
        names.sort_by_key(|field| field.origin().role_ordinal());
        match names.as_slice() {
            // `.TYPEID.IDENT`: one enum payload step [GRAM-5].
            [variant_use, field_use] => {
                let SelectedPlaceType::Value(ty) = selected else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                let CheckedType::Nominal(nominal) = ty else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                let CheckedNominalKind::Enum { variants } = &self.nominal(nominal)?.kind else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                let Some((variant_ordinal, variant)) = variants
                    .iter()
                    .enumerate()
                    .find(|(_, variant)| variant.name == variant_use.spelling())
                else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_UNKNOWN_FIELD);
                };
                let Some((field_ordinal, field)) = variant
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, field)| field.name == field_use.spelling())
                else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_UNKNOWN_FIELD);
                };
                self.reject_inaccessible_field(
                    check_context,
                    nominal,
                    Some(variant_ordinal),
                    field_ordinal,
                    field_use.spelling(),
                    path_node,
                )?;
                Ok((
                    CheckedEffectStep::Payload {
                        variant: u32::try_from(variant_ordinal)
                            .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                        field: u32::try_from(field_ordinal)
                            .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                    },
                    SelectedPlaceType::Value(field.ty),
                ))
            }
            [field_use] => {
                let spelling = field_use.spelling();
                // [OP-10] PRE-1's W/X parameters carry a window identity
                // before an operand supplies their shape. Their declaration
                // origin distinguishes them from an ordinary source generic
                // with the same name; concrete rows are checked again below.
                let symbolic_window = match selected {
                    SelectedPlaceType::Value(CheckedType::Generic(declaration)) => {
                        self.declarations.is_window_type_parameter(declaration)?
                    }
                    _ => false,
                };
                let selected_measure = match selected {
                    SelectedPlaceType::Range(_) => {
                        (spelling == "len").then_some(CheckedMeasure::Length)
                    }
                    SelectedPlaceType::Value(ty) => measure_named(spelling).filter(|measure| {
                        (symbolic_window
                            && matches!(measure, CheckedMeasure::Length | CheckedMeasure::Capacity))
                            || ty.measured().is_some_and(|measured| {
                                !matches!(
                                    measure.cell(measured),
                                    super::super::model::MeasureCell::Absent
                                )
                            })
                    }),
                    SelectedPlaceType::UnresolvedWindowElement => None,
                };
                if let Some(measure) = selected_measure {
                    // A measure is a u64 pseudo-field of the measured place
                    // and selects no storage below itself [MSR-1, TYPE-10]. A
                    // missing row falls through: the same spelling may be an
                    // ordinary field of another type.
                    return Ok((
                        CheckedEffectStep::Measure(measure),
                        SelectedPlaceType::Value(CheckedType::Integer(IntegerType::U64)),
                    ));
                }
                let SelectedPlaceType::Value(ty) = selected else {
                    // A range has only its own `len`; its element's fields,
                    // measures and parts require an intervening index.
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                if let Some(part) = window_part_named(spelling)
                    && (symbolic_window || matches!(ty, CheckedType::Window { .. }))
                {
                    // A window part names slots of the window it belongs to,
                    // so the selected type stays the element type [WIN-2].
                    let element = self.container_element_type(ty)?.unwrap_or(ty);
                    return Ok((
                        CheckedEffectStep::Part(part),
                        if symbolic_window {
                            SelectedPlaceType::UnresolvedWindowElement
                        } else {
                            SelectedPlaceType::Value(element)
                        },
                    ));
                }
                let CheckedType::Nominal(nominal) = ty else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                // [TYPE-9] a `Box`'s content is its field `inner`, reached by
                // the ordinary field step, so a row names it as that step and
                // the selected type below it is the cell's referent. The
                // resolved place identity of that step is the dereference the
                // content already is, which is what [OWN-7] compares.
                if let CheckedNominalKind::Box { content, .. } = self.nominal(nominal)?.kind {
                    if spelling != "inner" {
                        return self
                            .declarations
                            .invalid_effect_row(effect, EFF1_UNKNOWN_FIELD);
                    }
                    return Ok((
                        CheckedEffectStep::Deref,
                        SelectedPlaceType::Value(content.read()),
                    ));
                }
                let CheckedNominalKind::Struct { fields } = &self.nominal(nominal)?.kind else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
                };
                let Some((ordinal, field)) = fields
                    .iter()
                    .enumerate()
                    .find(|(_, field)| field.name == spelling)
                else {
                    return self
                        .declarations
                        .invalid_effect_row(effect, EFF1_UNKNOWN_FIELD);
                };
                self.reject_inaccessible_field(
                    check_context,
                    nominal,
                    None,
                    ordinal,
                    spelling,
                    path_node,
                )?;
                Ok((
                    CheckedEffectStep::Field(
                        u32::try_from(ordinal)
                            .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                    ),
                    SelectedPlaceType::Value(field.ty),
                ))
            }
            _ => Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        }
    }
    /// One `"[" IDENT erange? "]"` suffix [EFF-1] with the type it selects: an
    /// index position, or a range position with two endpoints. The step is the
    /// repair where one of its names is no `u64` value parameter.
    fn effect_index_step(
        &self,
        effect: NodeId,
        suffix: NodeId,
        selected: SelectedPlaceType,
        parameters: &[ParameterSignature],
    ) -> Result<(Result<CheckedEffectStep, String>, SelectedPlaceType), CheckStop> {
        let erange = self
            .declarations
            .tree
            .first_child_with(suffix, Production::Erange)?;
        let position = if erange.is_some() {
            RowPosition::Range
        } else {
            RowPosition::Index
        };
        let Some(next) = self.effect_selected_position(selected, position)? else {
            return self
                .declarations
                .invalid_effect_row(effect, EFF1_FIELD_OF_NON_STRUCT);
        };
        let start = self.effect_position_name(effect, suffix, parameters)?;
        let step = match erange {
            None => start.map(CheckedEffectStep::Index),
            Some(erange) => {
                let end = self.effect_position_name(effect, erange, parameters)?;
                start.and_then(|start| end.map(|end| CheckedEffectStep::Range { start, end }))
            }
        };
        Ok((step, next))
    }
    /// The value parameter of type `u64` [TYPE-12] that the position name at
    /// `node` resolves to, or the repair [EFF-1]. A signature holds no index
    /// expression, so a position enters a row only through such a name.
    fn effect_position_name(
        &self,
        effect: NodeId,
        node: NodeId,
        parameters: &[ParameterSignature],
    ) -> Result<Result<DeclarationId, String>, CheckStop> {
        let parameter =
            self.declarations
                .effect_parameter(node, LexicalUseRole::EffectIndex, parameters);
        Ok(match parameter {
            Some(parameter)
                if parameter.mode == CheckedMode::Own
                    && parameter.ty == CheckedType::Integer(IntegerType::U64) =>
            {
                Ok(parameter.declaration)
            }
            Some(parameter)
                if parameter.mode.is_reference()
                    && self.roots_an_entry(effect, parameter, parameters)? =>
            {
                Err(super::repairs::writer_references::position_at_a_root(
                    &parameter.name,
                ))
            }
            Some(parameter) => Err(super::repairs::writer_references::position_parameter_type(
                &parameter.name,
            )),
            None => Err(
                super::repairs::writer_references::position_without_a_parameter(
                    &self.declarations.identifier(node)?,
                ),
            ),
        })
    }
    /// Whether an entry of the row that holds `effect` is rooted at
    /// `parameter`, which then has to stay a reference [EFF-1].
    fn roots_an_entry(
        &self,
        effect: NodeId,
        parameter: &ParameterSignature,
        parameters: &[ParameterSignature],
    ) -> Result<bool, CheckStop> {
        let tree = &self.declarations.tree;
        let row = tree
            .parent(effect)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        for entry in tree.children_with(row, Production::Effect)? {
            for path in tree.children_with(entry, Production::EffectPath)? {
                let base = tree
                    .first_child_with(path, Production::Epbase)?
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                if self
                    .declarations
                    .effect_parameter(base, LexicalUseRole::EffectRoot, parameters)
                    .is_some_and(|root| root.declaration == parameter.declaration)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

/// Whether an entry names the length of `window`, by its length or its page
/// count, which are one path, or by the window or a place above it [EFF-1].
fn names_length(entries: &[RowEntry], window: &CheckedStatePath) -> bool {
    entries.iter().any(|entry| {
        lies_at_or_below(window, &entry.path)
            || matches!(
                entry.path.steps.split_last(),
                Some((CheckedEffectStep::Measure(CheckedMeasure::Length), above))
                    if entry.path.root == window.root && above == window.steps
            )
    })
}

/// Whether `path` is `above` followed by zero or more steps [EFF-1].
fn lies_at_or_below(path: &CheckedStatePath, above: &CheckedStatePath) -> bool {
    path.root == above.root && path.steps.starts_with(&above.steps)
}

/// [STOR-8] whether a container spelled with `shape` and `arguments` type and
/// const arguments names storage of its own on the heap: a `Box`, or a
/// runtime-capacity shape written with its one type argument. A key set's
/// memory is the runtime's, as a shared object's state is, and keyed entries
/// name a table's, so neither is heap storage of its own.
pub(super) fn names_heap_storage(shape: crate::ContainerShape, arguments: usize) -> bool {
    shape == crate::ContainerShape::Box
        || (arguments == 1 && shape != crate::ContainerShape::Entries)
}
