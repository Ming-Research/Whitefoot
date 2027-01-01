//! How a permitted counted loop splits, read off its body.
//!
//! A split loop writes a cell two iterations may share only by updates that
//! combine: each leaf of the split updates a private value that begins at
//! the operation's identity, and the join combines them. So the split must
//! know every such cell: the one scalar the body accumulates, or a *family*,
//! the same field of every element of one array, updated with one operation
//! or marked with one constant, in the body or in the helpers it calls.
//!
//! The permission has shown that what these updates read of a cell reaches
//! no other write of it. It has not shown that the body uses a family's
//! array for nothing else: it may read another field of an accumulated
//! record, which a private block does not hold, and a loop may keep a value
//! it copied out of a family that is private only because another one of the
//! same array is. Such a loop is [`Split::Undescribed`].

use std::cell::RefCell;
use std::collections::HashMap;

use super::added::{KeptPath, kept};
use super::recognize::{
    CallProjection, argument_places, boolean_combine, call_projection, collect_introduced,
    combine_of, container_steps, field_steps, indexed_parts, integer_combine, named_binding,
    nested_bodies, operation_arguments, reference_root, same_element_root, same_update_atom,
    same_update_path, statement_value,
};
use super::storage::target_places;
use super::{
    IndexedCall, IndexedFamilyKind, IndexedReduction, LoopActualization, LoopCombine, SharedWrite,
    Split,
};
use crate::NodePath;
use crate::semantic::model::{
    BindingId, CheckedArrayRoot, CheckedContainerRoot, CheckedExpression, CheckedFunction,
    CheckedPlaceStep, CheckedSetTarget, CheckedStatement, CheckedType, CheckedValue, FunctionId,
    WindowShape, expression_children,
};
use crate::semantic::places::{
    PlaceMap, PlaceRoot, ResolvedPlace, UnprovedSeparations, named_place, substituted_steps,
};

/// The splits of one program's loops, with the updates each helper makes
/// through a reference parameter read once.
pub(in crate::semantic) struct Splits<'f> {
    functions: &'f [CheckedFunction],
    /// By function and parameter; none while it is being read, so that a
    /// cycle of helpers has no updates.
    helpers: RefCell<HashMap<(u32, usize), HelperFamilies>>,
}

/// The families one helper updates through one parameter; none where it does
/// anything else with what that names.
type HelperFamilies = Option<Vec<IndexedReduction>>;

impl<'f> Splits<'f> {
    pub(in crate::semantic) fn new(functions: &'f [CheckedFunction]) -> Self {
        Self {
            functions,
            helpers: RefCell::new(HashMap::new()),
        }
    }

    /// How the counted loop over `binder` with the body `body` splits, where
    /// `shared` names each write of a cell two iterations may both write, and
    /// `outlives` says whether the body writes storage that is not its
    /// iteration's own.
    pub(in crate::semantic) fn split(
        &self,
        places: &PlaceMap,
        binder: BindingId,
        body: &[CheckedStatement],
        shared: &[SharedWrite],
        outlives: bool,
    ) -> Split {
        if !outlives {
            return Split::Nothing;
        }
        let mut introduced = vec![binder];
        collect_introduced(body, &mut introduced);
        let mut updates = Updates::new(self, places, introduced, None);
        let mut scalar = Scalar::default();
        if !updates.scalar(body, &mut scalar)
            || scalar
                .cell
                .is_some_and(|(accumulator, _)| !updates.only_combined(body, accumulator))
        {
            return Split::Undescribed;
        }
        updates.collect(body);
        updates.keep(shared);
        let accounted = |write: &SharedWrite| {
            scalar.updates.contains(write)
                || updates
                    .families
                    .iter()
                    .any(|family| family.writes.contains(write))
        };
        if !shared.iter().all(accounted) {
            return Split::Undescribed;
        }
        let Some(indexed) = updates.described(body) else {
            return Split::Undescribed;
        };
        Split::Described {
            actualization: scalar.cell.map_or(
                LoopActualization::IndependentMap,
                |(accumulator, combine)| LoopActualization::Reduction {
                    accumulator,
                    combine,
                },
            ),
            indexed,
        }
    }

    /// The families `function` updates through its reference parameter
    /// `parameter`, and nothing else of what that names; none where it does
    /// anything else with it.
    fn helper(&self, function: FunctionId, parameter: usize) -> HelperFamilies {
        let key = (function.0, parameter);
        if let Some(known) = self.helpers.borrow().get(&key) {
            return known.clone();
        }
        self.helpers.borrow_mut().insert(key, None);
        let updates = self.read_helper(function, parameter);
        self.helpers.borrow_mut().insert(key, updates.clone());
        updates
    }

    fn read_helper(&self, function: FunctionId, parameter: usize) -> HelperFamilies {
        let function = self.functions.get(function.0 as usize)?;
        let parameter = function
            .parameters
            .get(parameter)
            .filter(|parameter| parameter.mode.is_reference())?;
        let body = function.body.as_deref()?;
        let places = PlaceMap::for_function(function);
        let mut introduced = Vec::new();
        collect_introduced(body, &mut introduced);
        let mut updates = Updates::new(self, &places, introduced, Some(parameter.binding));
        updates.collect(body);
        if updates.families.is_empty() {
            return Some(Vec::new());
        }
        updates.described(body)
    }
}

/// The one scalar a loop accumulates, with the statements that update it.
#[derive(Default)]
struct Scalar {
    cell: Option<(BindingId, LoopCombine)>,
    updates: Vec<SharedWrite>,
}

/// One array with one field path below its elements, updated cell by cell.
struct Family {
    root: CheckedContainerRoot,
    binding: BindingId,
    origin: ResolvedPlace,
    fields: Vec<u32>,
    value_type: CheckedType,
    kind: Option<IndexedFamilyKind>,
    /// What updates it.
    writes: Vec<SharedWrite>,
    calls: Vec<IndexedCall>,
}

/// One reference actual whose callee updates families through it.
struct HelperUpdate {
    call: NodePath,
    argument: usize,
    kinds: Vec<(ResolvedPlace, Vec<u32>, IndexedFamilyKind)>,
}

/// A value bound earlier in the block being read, with its position there.
struct Initializer<'b> {
    binding: BindingId,
    value: &'b CheckedExpression,
    position: usize,
}

/// The updates of one body to families outside it: those of a loop, or those
/// a helper makes through one parameter.
struct Updates<'s, 'f> {
    splits: &'s Splits<'f>,
    places: &'s PlaceMap,
    /// The bindings the body introduces.
    introduced: Vec<BindingId>,
    parameter: Option<BindingId>,
    families: Vec<Family>,
    helpers: Vec<HelperUpdate>,
}

impl<'s, 'f> Updates<'s, 'f> {
    fn new(
        splits: &'s Splits<'f>,
        places: &'s PlaceMap,
        introduced: Vec<BindingId>,
        parameter: Option<BindingId>,
    ) -> Self {
        Self {
            splits,
            places,
            introduced,
            parameter,
            families: Vec::new(),
            helpers: Vec::new(),
        }
    }

    /// Whether every binding declared outside that the body sets, whole or a
    /// field of its own, is one, and each `set` combines the whole of it under
    /// one operation; notes it. A leaf holds a binding as a value, so a write
    /// of a field would end with the leaf; what a `set` writes below a
    /// reference, a box or a subscript is storage the leaf reaches in place.
    fn scalar(&self, statements: &[CheckedStatement], scalar: &mut Scalar) -> bool {
        statements.iter().all(|statement| {
            if let CheckedStatement::Set {
                target: CheckedSetTarget::Storage(target),
                ..
            } = statement
                && target.binding().is_some_and(|binding| {
                    !self.introduced.contains(&binding) && !self.places.is_reference(binding)
                })
                && !target.path.iter().any(|step| {
                    matches!(
                        step,
                        CheckedPlaceStep::BoxReferent(_) | CheckedPlaceStep::Subscript(_)
                    )
                })
            {
                return false;
            }
            if let CheckedStatement::Set {
                node_path,
                target: CheckedSetTarget::Place(target),
                value,
                ..
            } = statement
                && (target.fields.is_empty() || !self.places.is_reference(target.binding))
                && !target.declares
                && !self.introduced.contains(&target.binding)
            {
                if !target.fields.is_empty() {
                    return false;
                }
                let combined = (!self.places.is_reference(target.binding))
                    .then(|| combine_of(target.binding, value))
                    .flatten()
                    .map(|combine| (target.binding, combine));
                if combined.is_none() || scalar.cell.is_some_and(|cell| Some(cell) != combined) {
                    return false;
                }
                scalar.cell = combined;
                scalar.updates.push(SharedWrite {
                    node: node_path.clone(),
                    argument: None,
                });
            }
            nested_bodies(statement)
                .into_iter()
                .all(|nested| self.scalar(nested, scalar))
        })
    }

    /// Whether the body does nothing with `accumulator` but combine it: a
    /// leaf's own value of it begins at the identity, so it is not the value
    /// in order anywhere else. One iteration alone may use it so with no write
    /// shared.
    fn only_combined(&self, statements: &[CheckedStatement], accumulator: BindingId) -> bool {
        let whole = ResolvedPlace::binding(accumulator);
        let names = |binding: BindingId| {
            binding == accumulator
                || self.places.is_reference(binding) && {
                    let named = self.owners(binding);
                    named.is_empty()
                        || named
                            .iter()
                            .any(|place| self.places.overlaps(&UnprovedSeparations, place, &whole))
                }
        };
        statements.iter().all(|statement| {
            let mut combined = 0;
            if let CheckedStatement::Set { target, .. } = statement {
                if target.binding() == accumulator {
                    // The operand its update combines.
                    combined = 1;
                } else if names(target.binding()) {
                    return false;
                }
            }
            let mut mentions = 0;
            for expression in evaluated(statement) {
                visit(expression, &mut |expression| {
                    mentions += usize::from(named_binding(expression).is_some_and(names));
                });
            }
            mentions == combined
                && nested_bodies(statement)
                    .into_iter()
                    .all(|nested| self.only_combined(nested, accumulator))
        })
    }

    /// Finds every family the body may update, in source order.
    fn collect(&mut self, statements: &[CheckedStatement]) {
        for statement in statements {
            if let CheckedStatement::Set {
                node_path,
                target: CheckedSetTarget::Storage(target),
                ..
            } = statement
                && let Some((binding, origin)) = self.origin(target)
                && let Some((position, index, fields)) = indexed_parts(target)
            {
                let mut root = target.clone();
                root.path.truncate(position);
                root.ty = index.base_type;
                let family = self.family(root, binding, origin, fields, target.ty);
                self.families[family].writes.push(SharedWrite {
                    node: node_path.clone(),
                    argument: None,
                });
            }
            if let Some(value) = statement_value(statement)
                && let Some(call) = call_projection(value)
            {
                self.collect_call(&call);
            }
            for nested in nested_bodies(statement) {
                self.collect(nested);
            }
        }
    }

    /// The position of the family at `origin` and `fields`, added where the
    /// body has not updated it before. Equal families can be spelled through
    /// different inline ancestors; the enclosing owner is kept, so that a
    /// helper's reference reaches the private cells and not an inline copy in
    /// an argument wrapper.
    fn family(
        &mut self,
        root: CheckedContainerRoot,
        binding: BindingId,
        origin: ResolvedPlace,
        fields: Vec<u32>,
        value_type: CheckedType,
    ) -> usize {
        let known = self.families.iter().position(|family| {
            same_element_root(&family.origin, &origin) && family.fields == fields
        });
        let Some(known) = known else {
            self.families.push(Family {
                root,
                binding,
                origin,
                fields,
                value_type,
                kind: None,
                writes: Vec::new(),
                calls: Vec::new(),
            });
            return self.families.len() - 1;
        };
        let owner = |root: &CheckedContainerRoot| {
            let prefix = root
                .path
                .iter()
                .rposition(|step| matches!(step, CheckedPlaceStep::BoxReferent(_)))
                .map_or(0, |index| index + 1);
            self.places.resolve(root.root, &root.place_path()[..prefix])
        };
        let current = owner(&self.families[known].root);
        let candidate = owner(&root);
        if matches!((current.as_slice(), candidate.as_slice()), ([current], [candidate])
            if candidate.path.len() < current.path.len() && candidate.contains(current))
        {
            self.families[known].root = root;
            self.families[known].binding = binding;
        }
        known
    }

    fn collect_call(&mut self, call: &CallProjection<'_>) {
        let Some(function) = self.splits.functions.get(call.target.0 as usize) else {
            return;
        };
        for (argument, parameter) in function.parameters.iter().enumerate() {
            if !parameter.mode.is_reference() {
                continue;
            }
            let Some(actual) = call.arguments.get(argument) else {
                continue;
            };
            let Some(actual_root) = reference_root(actual, self.places) else {
                continue;
            };
            let Some(binding) = actual_root.binding() else {
                continue;
            };
            if !self.outside(binding)
                || actual_root
                    .path
                    .iter()
                    .any(|step| matches!(step, CheckedPlaceStep::Subscript(_)))
            {
                continue;
            }
            let resolved = self
                .places
                .resolve(actual_root.root, &actual_root.place_path());
            let [actual] = resolved.as_slice() else {
                continue;
            };
            let Some(families) = self.splits.helper(call.target, argument) else {
                continue;
            };
            if families.is_empty() {
                continue;
            }
            let keeps = row_keeps(function, call, argument);
            let mut kinds = Vec::with_capacity(families.len());
            for updated in families {
                let mut root = actual_root.clone();
                root.path.extend_from_slice(&updated.root.path);
                root.ty = updated.root.ty;
                let mut origin = actual.clone();
                origin.path.extend(updated.root.place_path());
                let family = self.family(
                    root,
                    binding,
                    origin.clone(),
                    updated.fields.clone(),
                    updated.value_type,
                );
                let family = &mut self.families[family];
                family.writes.push(SharedWrite {
                    node: call.call.clone(),
                    argument: Some(argument),
                });
                family.calls.push(IndexedCall {
                    call: call.call.clone(),
                    function: call.target,
                    argument,
                    callee_root: updated.root,
                    actual: actual.clone(),
                    kept: keeps.clone(),
                });
                kinds.push((origin, updated.fields, updated.kind));
            }
            self.helpers.push(HelperUpdate {
                call: call.call.clone(),
                argument,
                kinds,
            });
        }
    }

    /// Whether storage rooted at `binding` is what the updates are of.
    fn outside(&self, binding: BindingId) -> bool {
        !self.introduced.contains(&binding)
            && self.parameter.is_none_or(|parameter| parameter == binding)
    }

    /// The root binding and the array of the integer or Bool cell `target`
    /// selects by one subscript, where it lies outside the body.
    fn origin(&self, target: &CheckedContainerRoot) -> Option<(BindingId, ResolvedPlace)> {
        let binding = target.binding().filter(|binding| self.outside(*binding))?;
        let (position, index, _) = indexed_parts(target)?;
        if !matches!(target.ty, CheckedType::Integer(_) | CheckedType::Bool)
            || !matches!(
                index.base_type,
                CheckedType::Array { .. }
                    | CheckedType::Buffer { .. }
                    | CheckedType::Window {
                        shape: WindowShape::Slots,
                        ..
                    }
            )
        {
            return None;
        }
        let resolved = self
            .places
            .resolve(target.root, &target.place_path()[..position]);
        let [origin] = resolved.as_slice() else {
            return None;
        };
        Some((binding, origin.clone()))
    }

    /// Keeps the families that a write of `shared` updates, and every other
    /// one of their roots: a private block stands for the whole root, so its
    /// other updates write there too.
    fn keep(&mut self, shared: &[SharedWrite]) {
        let selected = self
            .families
            .iter()
            .filter(|family| family.writes.iter().any(|write| shared.contains(write)))
            .flat_map(|family| self.owners(family.binding))
            .collect::<Vec<_>>();
        let places = self.places;
        self.families.retain(|family| {
            selected
                .iter()
                .any(|owner| places.overlaps(&UnprovedSeparations, owner, &family.origin))
        });
    }

    fn owners(&self, binding: BindingId) -> Vec<ResolvedPlace> {
        self.places.resolve(PlaceRoot::Binding(binding), &[])
    }

    fn within(&self, binding: BindingId, place: &ResolvedPlace) -> bool {
        self.owners(binding)
            .iter()
            .any(|owner| self.places.overlaps(&UnprovedSeparations, owner, place))
    }

    /// The kept families with what each combines, where the body does nothing
    /// else with their roots; none otherwise.
    fn described(mut self, body: &[CheckedStatement]) -> Option<Vec<IndexedReduction>> {
        if self.families.is_empty() {
            return Some(Vec::new());
        }
        for (position, family) in self.families.iter().enumerate() {
            for other in &self.families[..position] {
                if (self.within(family.binding, &other.origin)
                    || self.within(other.binding, &family.origin))
                    && (!same_element_root(&family.origin, &other.origin)
                        || family.fields.starts_with(&other.fields)
                        || other.fields.starts_with(&family.fields))
                {
                    return None;
                }
            }
        }
        let mut bindings = self
            .families
            .iter()
            .map(|family| family.binding)
            .chain(self.parameter)
            .collect::<Vec<_>>();
        bindings.sort_unstable();
        bindings.dedup();
        let mut roots = Roots {
            owners: bindings
                .iter()
                .flat_map(|binding| self.owners(*binding))
                .collect(),
            bindings,
            reads: Vec::new(),
            copies: Vec::new(),
        };
        if !self.updates(body, &mut roots) {
            return None;
        }
        let helpers = std::mem::take(&mut self.helpers);
        for (origin, fields, kind) in helpers.iter().flat_map(|helper| &helper.kinds) {
            let family = self.families.iter().position(|family| {
                same_element_root(&family.origin, origin) && family.fields == *fields
            });
            // A helper of a family that was not kept updates another root.
            if let Some(family) = family
                && !self.combine(family, kind.clone())
            {
                return None;
            }
        }
        self.helpers = helpers;
        let copied_once = roots.copies.iter().all(|copy| uses(body, *copy) == Some(1));
        if !copied_once || !self.only_updated(body, &roots) {
            return None;
        }
        self.families
            .into_iter()
            .map(|family| {
                Some(IndexedReduction {
                    root: family.root,
                    fields: family.fields,
                    value_type: family.value_type,
                    kind: family.kind?,
                    updates: family.writes,
                    calls: family.calls,
                })
            })
            .collect()
    }

    /// Notes what one update combines a family under; whether every other
    /// one does the same.
    fn combine(&mut self, family: usize, kind: IndexedFamilyKind) -> bool {
        let family = &mut self.families[family];
        *family.kind.get_or_insert_with(|| kind.clone()) == kind
    }

    /// Reads each `set` of the roots as an update, noting the reads of a cell
    /// that belong to one; whether each is one.
    fn updates(&mut self, statements: &[CheckedStatement], roots: &mut Roots) -> bool {
        let mut initializers = Vec::new();
        for (position, statement) in statements.iter().enumerate() {
            match statement {
                CheckedStatement::Set { target, value, .. } => {
                    let written = target_places(self.places, target);
                    let root = roots.bindings.contains(&target.binding())
                        || written.is_empty()
                        || written.iter().any(|place| roots.hold(self.places, place));
                    if root
                        && !self.update(target, value, (statements, position, &initializers), roots)
                    {
                        return false;
                    }
                }
                CheckedStatement::Let { binding, value, .. } => initializers.push(Initializer {
                    binding: *binding,
                    value,
                    position,
                }),
                _ => {}
            }
            if !nested_bodies(statement)
                .into_iter()
                .all(|nested| self.updates(nested, roots))
            {
                return false;
            }
        }
        true
    }

    /// Whether the `set` of `target` to `value`, the statement `position` of
    /// `block`, updates a cell of a family: with one constant, or with one
    /// operation of the cell itself, read here, copied from it, or combined
    /// in the value the statement writes.
    fn update(
        &mut self,
        target: &CheckedSetTarget,
        value: &CheckedExpression,
        (block, position, initializers): (&[CheckedStatement], usize, &[Initializer<'_>]),
        roots: &mut Roots,
    ) -> bool {
        let CheckedSetTarget::Storage(target) = target else {
            return false;
        };
        let (Some((_, origin)), Some((_, index, fields))) =
            (self.origin(target), indexed_parts(target))
        else {
            return false;
        };
        let Some(family) = self.families.iter().position(|family| {
            same_element_root(&family.origin, &origin) && family.fields == fields
        }) else {
            return false;
        };
        if let CheckedExpression::Constant(constant)
        | CheckedExpression::NamedConstant {
            value: constant, ..
        } = value
            && matches!(
                constant,
                CheckedValue::Integer { .. } | CheckedValue::Bool(_)
            )
        {
            return self.combine(
                family,
                IndexedFamilyKind::Mark {
                    constant: constant.clone(),
                },
            );
        }
        let bound = |operand: &CheckedExpression| {
            let CheckedExpression::Binding { binding, .. } = operand else {
                return None;
            };
            initializers.iter().find(|entry| entry.binding == *binding)
        };
        let temporary = bound(value).filter(|entry| operation_arguments(entry.value).is_some());
        let combined = temporary.map_or(value, |entry| entry.value);
        let operation = match combined {
            CheckedExpression::IntegerOperation {
                operation,
                operand_type,
                ..
            } => integer_combine(*operation, *operand_type),
            CheckedExpression::BooleanOperation { operation, .. } => boolean_combine(*operation),
            _ => None,
        };
        let (Some(op), Some(operands @ [_, _])) = (operation, operation_arguments(combined)) else {
            return false;
        };
        let read = operands.iter().find_map(|operand| {
            if self.same_cell(target, operand) {
                return Some((operand, None));
            }
            let copy = bound(operand).filter(|entry| self.same_cell(target, entry.value))?;
            Some((copy.value, Some(copy)))
        });
        let Some((read, copy)) = read else {
            return false;
        };
        for entry in [temporary, copy].into_iter().flatten() {
            // The subscript names the same cell where the value was read.
            if self.changes(&block[entry.position + 1..position], &index.offset) {
                return false;
            }
            roots.copies.push(entry.binding);
        }
        roots.reads.push(std::ptr::from_ref(read));
        self.combine(family, IndexedFamilyKind::Reduce { op })
    }

    /// Whether `operand` reads the cell `target`, evaluated beside it. Its
    /// offsets are atoms, so equal paths select one cell.
    fn same_cell(&self, target: &CheckedContainerRoot, operand: &CheckedExpression) -> bool {
        let Some((position, index, _)) = indexed_parts(target) else {
            return false;
        };
        let read = match operand {
            CheckedExpression::ReadStorage { root, .. } => {
                let Some((read, _, _)) = indexed_parts(root) else {
                    return false;
                };
                if !same_update_path(&target.path[position..], &root.path[read..]) {
                    return false;
                }
                self.places.resolve(root.root, &root.place_path()[..read])
            }
            CheckedExpression::ArrayIndex {
                root: CheckedArrayRoot::Binding { binding, fields },
                offset,
                ..
            } if position + 1 == target.path.len() && same_update_atom(&index.offset, offset) => {
                self.places
                    .resolve(PlaceRoot::Binding(*binding), &field_steps(fields))
            }
            CheckedExpression::BufferIndex { root, offset, .. }
                if position + 1 == target.path.len() && same_update_atom(&index.offset, offset) =>
            {
                self.places
                    .resolve(PlaceRoot::Binding(root.binding), &root.place_path())
            }
            _ => return false,
        };
        let written = self
            .places
            .resolve(target.root, &target.place_path()[..position]);
        matches!((written.as_slice(), read.as_slice()), ([written], [read]) if same_element_root(written, read))
    }

    /// Whether `statements` may write what the subscript atom `offset` reads.
    fn changes(&self, statements: &[CheckedStatement], offset: &CheckedExpression) -> bool {
        let mut read = Vec::new();
        let mut known = true;
        visit(offset, &mut |expression| {
            let Some(binding) = named_binding(expression) else {
                return;
            };
            let places = named_place(expression).map_or_else(
                || self.owners(binding),
                |named| named.resolve(self.places, false),
            );
            known &= !places.is_empty();
            read.extend(places);
            // The variable itself, which a `set` may rebind.
            read.push(ResolvedPlace::binding(binding));
        });
        !known || self.write_any(statements, &read)
    }

    fn write_any(&self, statements: &[CheckedStatement], read: &[ResolvedPlace]) -> bool {
        let meets = |place: &ResolvedPlace| {
            read.iter()
                .any(|read| self.places.overlaps(&UnprovedSeparations, read, place))
        };
        statements.iter().any(|statement| {
            if let CheckedStatement::Set { target, .. } = statement {
                let written = target_places(self.places, target);
                if written.is_empty()
                    || written.iter().any(&meets)
                    || meets(&ResolvedPlace::binding(target.binding()))
                        && matches!(target, CheckedSetTarget::Place(target) if target.fields.is_empty())
                {
                    return true;
                }
            }
            let mut calls = false;
            for expression in evaluated(statement) {
                visit(expression, &mut |expression| {
                    calls = calls
                        || call_projection(expression)
                            .is_some_and(|call| self.call_writes(&call, &meets));
                });
            }
            calls
                || nested_bodies(statement)
                    .into_iter()
                    .any(|nested| self.write_any(nested, read))
        })
    }

    /// Whether the declared row of `call` writes a place that `meets`
    /// [EFF-5].
    fn call_writes(
        &self,
        call: &CallProjection<'_>,
        meets: &impl Fn(&ResolvedPlace) -> bool,
    ) -> bool {
        let Some(function) = self.splits.functions.get(call.target.0 as usize) else {
            return true;
        };
        let writes = call
            .formal_effects
            .map_or(&function.declared_state_writes, |row| &row.writes);
        writes.iter().any(|path| {
            let actual = function
                .parameters
                .iter()
                .position(|parameter| parameter.declaration == path.root)
                .and_then(|position| call.arguments.get(position))
                .and_then(|actual| argument_places(self.places, actual));
            actual.is_none_or(|actual| {
                actual.into_iter().any(|mut place| {
                    place
                        .path
                        .extend(substituted_steps(&path.steps, &HashMap::new()));
                    meets(&place)
                })
            })
        })
    }

    /// Whether every mention of the roots in the body is a read that belongs
    /// to an update, a measure of a family's array, or the actual a helper
    /// updates it through.
    fn only_updated(&self, statements: &[CheckedStatement], roots: &Roots) -> bool {
        statements.iter().all(|statement| {
            // Its own bindings alias the target's storage.
            !matches!(statement, CheckedStatement::Atomic { .. })
                && evaluated(statement)
                    .into_iter()
                    .all(|expression| self.mentions_updated(expression, roots))
                && nested_bodies(statement)
                    .into_iter()
                    .all(|nested| self.only_updated(nested, roots))
        })
    }

    fn mentions_updated(&self, expression: &CheckedExpression, roots: &Roots) -> bool {
        if let Some(call) = call_projection(expression) {
            return call
                .arguments
                .iter()
                .enumerate()
                .all(|(position, argument)| {
                    self.helpers
                        .iter()
                        .any(|helper| helper.call == *call.call && helper.argument == position)
                        || self.mentions_updated(argument, roots)
                });
        }
        if let Some(binding) = named_binding(expression)
            && !roots.reads.contains(&std::ptr::from_ref(expression))
        {
            let named = self.owners(binding);
            let mentioned = roots.bindings.contains(&binding)
                || named.is_empty()
                || named.iter().any(|place| roots.hold(self.places, place));
            if mentioned && !self.measures(expression, roots) {
                return false;
            }
        }
        expression_children(expression)
            .into_iter()
            .all(|child| self.mentions_updated(child, roots))
    }

    /// Whether `expression` reads a measure the updates leave as it is: that
    /// of a family's array, or of anything a helper's parameter names.
    fn measures(&self, expression: &CheckedExpression, roots: &Roots) -> bool {
        let measured = match expression {
            CheckedExpression::ContainerMeasure { root, .. } => {
                self.places.resolve(root.root, &container_steps(root))
            }
            CheckedExpression::RangeMeasure { root, .. } => self
                .places
                .resolve(PlaceRoot::Binding(root.binding), &root.place_path()),
            CheckedExpression::RangeElementMeasure { place, .. } => self
                .places
                .resolve(PlaceRoot::Binding(place.root.binding), &place.place_path()),
            _ => return false,
        };
        !measured.is_empty()
            && measured.iter().all(|place| {
                if self.parameter.is_some() {
                    roots.owners.iter().any(|owner| owner.contains(place))
                } else {
                    self.families
                        .iter()
                        .any(|family| same_element_root(place, &family.origin))
                }
            })
    }
}

/// What a leaf's copy of a block keeps for the argument at `argument` of
/// `call` to `function`: what the declared row names below it.
fn row_keeps(
    function: &CheckedFunction,
    call: &CallProjection<'_>,
    argument: usize,
) -> Vec<KeptPath> {
    let (reads, writes) = call.formal_effects.map_or(
        (
            &function.declared_state_reads,
            &function.declared_state_writes,
        ),
        |row| (&row.reads, &row.writes),
    );
    let Some(parameter) = function.parameters.get(argument) else {
        return Vec::new();
    };
    let mut keeps = Vec::new();
    for entry in reads.iter().chain(writes) {
        if entry.root != parameter.declaration {
            continue;
        }
        let path = kept(&entry.steps);
        if !keeps.contains(&path) {
            keeps.push(path);
        }
    }
    keeps
}

/// The roots of the families being described.
struct Roots {
    bindings: Vec<BindingId>,
    owners: Vec<ResolvedPlace>,
    /// The reads of a cell that belong to an update of it, each by its
    /// address in the body.
    reads: Vec<*const CheckedExpression>,
    /// The bindings that hold such a value until the update writes it.
    copies: Vec<BindingId>,
}

impl Roots {
    fn hold(&self, places: &PlaceMap, place: &ResolvedPlace) -> bool {
        self.owners
            .iter()
            .any(|owner| places.overlaps(&UnprovedSeparations, owner, place))
    }
}

/// How often `body` reads `binding`; none where it sets it.
fn uses(body: &[CheckedStatement], binding: BindingId) -> Option<usize> {
    let mut count = 0;
    for statement in body {
        if matches!(statement, CheckedStatement::Set { target, .. } if target.binding() == binding)
        {
            return None;
        }
        for expression in evaluated(statement) {
            visit(expression, &mut |expression| {
                count += usize::from(named_binding(expression) == Some(binding));
            });
        }
        for nested in nested_bodies(statement) {
            count += uses(nested, binding)?;
        }
    }
    Some(count)
}

fn visit<'b>(expression: &'b CheckedExpression, note: &mut impl FnMut(&'b CheckedExpression)) {
    note(expression);
    for child in expression_children(expression) {
        visit(child, note);
    }
}

/// Every expression `statement` evaluates outside the blocks it holds.
fn evaluated(statement: &CheckedStatement) -> Vec<&CheckedExpression> {
    match statement {
        CheckedStatement::Set { target, value, .. } => {
            let mut evaluated = vec![value];
            match target {
                CheckedSetTarget::Place(_) => {}
                CheckedSetTarget::RangeIndex(target) => evaluated.extend(target.offsets()),
                CheckedSetTarget::Storage(target) => evaluated.extend(target.offsets()),
            }
            evaluated
        }
        CheckedStatement::CountedRange { lower, upper, .. } => vec![lower, upper.as_ref()],
        CheckedStatement::Atomic { targets, guard, .. } => targets
            .iter()
            .map(|target| target.handle.as_ref())
            .chain(guard.as_deref())
            .collect(),
        _ => statement_value(statement).into_iter().collect(),
    }
}
