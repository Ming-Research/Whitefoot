//! The IR nominals and elements the checked program's types lower to.
//!
//! Nominal identity is the checked source family plus its complete reclamation
//! graph. Equal layouts alone never merge types. Pair visitation makes cyclic
//! graphs finite without a depth limit or an acceptance heuristic.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::NominalId;
use crate::semantic::{CheckedNominalKind, CheckedProgramData, CheckedShared, FunctionId};

use super::*;

pub(super) struct PhysicalTypeMap {
    pub(super) nominals: Vec<Option<IrNominalId>>,
    pub(super) elements: Vec<Option<IrElement>>,
}

/// The checked nominals and elements an emitted program's storage is made of:
/// what its functions and constants mention, closed over fields, payloads,
/// referents, shared states and elements. [STOR-6] asks a target to lay out
/// what a build materializes, so a type that is only declared, or that only a
/// function this build leaves out names, has no physical type.
pub(super) struct ReachedTypes {
    /// In the ordinary view's order.
    pub(super) nominals: Vec<NominalId>,
    elements: BTreeSet<usize>,
}

impl ReachedTypes {
    pub(super) fn of(
        data: &CheckedProgramData,
        functions: impl Iterator<Item = FunctionId>,
    ) -> Result<Self, LoweringFailure> {
        let element = |index: usize| {
            data.elements
                .get(index)
                .copied()
                .ok_or(LoweringFailure::InvalidCheckedProgram)
        };
        let mut pending = data
            .constants
            .iter()
            .map(|constant| constant.ty)
            .collect::<Vec<_>>();
        let mut elements = BTreeSet::new();
        for source in functions {
            let function = data
                .functions
                .get(source.0 as usize)
                .ok_or(LoweringFailure::InvalidCheckedProgram)?;
            let (types, mentioned) = specialize::executable_storage(function);
            pending.extend(types);
            // [REF-4, TYPE-8] a range parameter or value-if result carries its
            // element kind separately from `CheckedType`: the written type is
            // the element type, so the walk of types cannot discover the
            // interned handle.
            elements.extend(mentioned.into_iter().map(CheckedElement::index));
            elements.extend(
                function
                    .parameters
                    .iter()
                    .filter_map(|parameter| parameter.range_element)
                    .map(CheckedElement::index),
            );
        }
        for index in elements.iter().copied() {
            pending.push(element(index)?);
        }
        let mut nominals = HashSet::new();
        while let Some(ty) = pending.pop() {
            match ty {
                CheckedType::Array { element: of, .. }
                | CheckedType::Window { element: of, .. }
                | CheckedType::Buffer { element: of }
                | CheckedType::Segments { element: of }
                | CheckedType::Entries { element: of } => {
                    if elements.insert(of.index()) {
                        pending.push(element(of.index())?);
                    }
                }
                CheckedType::Nominal(id) if nominals.insert(id) => {
                    let nominal = data
                        .nominals
                        .get(id.0 as usize)
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                    match &nominal.kind {
                        CheckedNominalKind::Struct { fields } => {
                            pending.extend(fields.iter().map(|field| field.ty))
                        }
                        CheckedNominalKind::Enum { variants } => pending.extend(
                            variants
                                .iter()
                                .flat_map(|variant| &variant.fields)
                                .map(|field| field.ty),
                        ),
                        CheckedNominalKind::Box { referent, .. } => pending.push(*referent),
                        CheckedNominalKind::Shared { state, shape } => {
                            pending.push(*state);
                            if let CheckedShared::Map { entry } = shape {
                                pending.push(*entry);
                            }
                        }
                        CheckedNominalKind::Opaque => {}
                    }
                }
                _ => {}
            }
        }
        Ok(Self {
            nominals: data
                .executable_nominals
                .iter()
                .copied()
                .filter(|id| nominals.contains(id))
                .collect(),
            elements,
        })
    }
}

/// Lower only the elements `reached` names. Symbolic checking retains entries
/// outside the ordinary view; they have no physical type.
/// Structural children are interned before parents, so ascending handle order
/// is a topological order even when nominal references close an owning graph.
pub(super) fn base_elements(
    data: &CheckedProgramData,
    reached: &ReachedTypes,
    nominals: &[Option<IrNominalId>],
) -> Result<(Vec<IrType>, Vec<Option<IrElement>>), LoweringFailure> {
    let mut map = vec![None; data.elements.len()];
    let mut elements = Vec::new();
    let mut interned = HashMap::new();
    for index in reached.elements.iter().copied() {
        let ty = lower_type(
            TypeLowering {
                nominals,
                elements: &map,
            },
            data.elements[index],
        )?;
        map[index] = Some(intern_element(&mut elements, &mut interned, ty)?);
    }
    Ok((elements, map))
}

fn intern_element(
    elements: &mut Vec<IrType>,
    interned: &mut HashMap<IrType, IrElement>,
    ty: IrType,
) -> Result<IrElement, LoweringFailure> {
    if let Some(id) = interned.get(&ty) {
        return Ok(*id);
    }
    let id =
        IrElement(u32::try_from(elements.len()).map_err(|_| LoweringFailure::CounterOverflow)?);
    elements.push(ty);
    interned.insert(ty, id);
    Ok(id)
}

struct Instance {
    source: NominalId,
    id: IrNominalId,
}

pub(super) struct PhysicalTypes<'a> {
    data: &'a CheckedProgramData,
    reached: &'a ReachedTypes,
    pub(super) nominals: Vec<IrNominal>,
    pub(super) elements: Vec<IrType>,
    base_elements: Vec<Option<IrElement>>,
    base_nominals: Vec<Option<IrNominalId>>,
    interned_elements: HashMap<IrType, IrElement>,
    element_instances: HashMap<CheckedElement, IrElement>,
    instances: Vec<Instance>,
}

impl<'a> PhysicalTypes<'a> {
    pub(super) fn new(
        data: &'a CheckedProgramData,
        reached: &'a ReachedTypes,
        nominals: Vec<IrNominal>,
        elements: Vec<IrType>,
        base_elements: Vec<Option<IrElement>>,
        base_nominals: Vec<Option<IrNominalId>>,
    ) -> Self {
        let instances = reached
            .nominals
            .iter()
            .enumerate()
            .filter(|(ordinal, source)| {
                base_nominals[source.0 as usize] == Some(IrNominalId(*ordinal as u32))
            })
            .map(|(ordinal, source)| Instance {
                source: *source,
                id: IrNominalId(ordinal as u32),
            })
            .collect();
        Self {
            data,
            reached,
            nominals,
            interned_elements: elements
                .iter()
                .enumerate()
                .map(|(index, ty)| (*ty, IrElement(index as u32)))
                .collect(),
            elements,
            base_elements,
            base_nominals,
            element_instances: HashMap::new(),
            instances,
        }
    }

    pub(super) fn map(&mut self) -> Result<PhysicalTypeMap, LoweringFailure> {
        let mut nominals = vec![None; self.data.nominals.len()];
        for source in &self.reached.nominals {
            nominals[source.0 as usize] = Some(self.nominal(*source)?);
        }
        let mut elements = vec![None; self.data.elements.len()];
        for (index, mapped) in elements.iter_mut().enumerate() {
            if self.base_elements[index].is_some() {
                *mapped = Some(self.element(CheckedElement(
                    u32::try_from(index).map_err(|_| LoweringFailure::CounterOverflow)?,
                ))?);
            }
        }
        Ok(PhysicalTypeMap { nominals, elements })
    }

    fn element(&mut self, source: CheckedElement) -> Result<IrElement, LoweringFailure> {
        if let Some(id) = self.element_instances.get(&source) {
            return Ok(*id);
        }
        let ty = *self
            .data
            .elements
            .get(source.index())
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        let ty = self.ty(ty)?;
        let id = intern_element(&mut self.elements, &mut self.interned_elements, ty)?;
        self.element_instances.insert(source, id);
        Ok(id)
    }

    fn family(&self, source: NominalId) -> Result<NominalId, LoweringFailure> {
        self.data
            .nominal_physical_alias
            .get(source.0 as usize)
            .copied()
            .ok_or(LoweringFailure::InvalidCheckedProgram)
    }

    fn nominal(&mut self, source: NominalId) -> Result<IrNominalId, LoweringFailure> {
        let family = self.family(source)?;
        for candidate in &self.instances {
            if self.family(candidate.source)? == family
                && self.same_graph(source, candidate.source)?
            {
                return Ok(candidate.id);
            }
        }
        let id = IrNominalId(
            u32::try_from(self.nominals.len()).map_err(|_| LoweringFailure::CounterOverflow)?,
        );
        let mut nominal = self
            .nominals
            .get(
                self.base_nominals
                    .get(source.0 as usize)
                    .copied()
                    .flatten()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?
                    .index(),
            )
            .cloned()
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        nominal.id = id;
        // Publish the identity before visiting children, so recursive fields
        // refer to this same instance. The placeholder is closed before use.
        self.nominals.push(nominal);
        self.instances.push(Instance { source, id });
        let kind = self
            .data
            .nominals
            .get(source.0 as usize)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?
            .kind
            .clone();
        let lowered = match kind {
            CheckedNominalKind::Struct { fields } => IrNominalKind::Struct {
                fields: fields
                    .iter()
                    .map(|field| {
                        Ok(IrField {
                            ty: self.ty(field.ty)?,
                        })
                    })
                    .collect::<Result<_, LoweringFailure>>()?,
            },
            CheckedNominalKind::Enum { variants } => IrNominalKind::Enum {
                variants: variants
                    .iter()
                    .map(|variant| {
                        Ok(IrVariant {
                            tag: variant.tag,
                            fields: variant
                                .fields
                                .iter()
                                .map(|field| {
                                    Ok(IrField {
                                        ty: self.ty(field.ty)?,
                                    })
                                })
                                .collect::<Result<_, LoweringFailure>>()?,
                        })
                    })
                    .collect::<Result<_, LoweringFailure>>()?,
            },
            CheckedNominalKind::Box {
                referent, release, ..
            } => IrNominalKind::Box {
                referent: self.ty(referent)?,
                release: lower_release_class(release),
            },
            CheckedNominalKind::Shared { state, shape } => IrNominalKind::Shared {
                state: self.ty(state)?,
                shape: match shape {
                    CheckedShared::Object => IrShared::Object,
                    CheckedShared::Map { entry } => IrShared::Map {
                        entry: self.ty(entry)?,
                    },
                },
            },
            CheckedNominalKind::Opaque => self.nominals[id.index()].kind.clone(),
        };
        self.nominals[id.index()].kind = lowered;
        Ok(id)
    }

    fn ty(&mut self, ty: CheckedType) -> Result<IrType, LoweringFailure> {
        match ty {
            CheckedType::Buffer { element } => {
                return Ok(IrType::Buffer {
                    element: self.element(element)?,
                });
            }
            CheckedType::Segments { element } => {
                return Ok(IrType::Segments {
                    element: self.element(element)?,
                });
            }
            CheckedType::Entries { element } => {
                return Ok(IrType::Entries {
                    element: self.element(element)?,
                });
            }
            CheckedType::Array { element, length } => {
                return Ok(IrType::Array {
                    element: self.element(element)?,
                    length: length
                        .value()
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                });
            }
            CheckedType::Window {
                shape,
                element,
                capacity,
            } => {
                return Ok(IrType::Window {
                    shape: lower_window_shape(shape),
                    element: self.element(element)?,
                    capacity: capacity
                        .map(|capacity| {
                            capacity
                                .value()
                                .ok_or(LoweringFailure::InvalidCheckedProgram)
                        })
                        .transpose()?,
                });
            }
            _ => {}
        }
        let mut map = self.base_nominals.clone();
        if let CheckedType::Nominal(id) = ty {
            map[id.0 as usize] = Some(self.nominal(id)?);
        }
        lower_type(
            TypeLowering {
                nominals: &map,
                elements: &[],
            },
            ty,
        )
    }

    fn same_graph(&self, left: NominalId, right: NominalId) -> Result<bool, LoweringFailure> {
        let mut pending = vec![(CheckedType::Nominal(left), CheckedType::Nominal(right))];
        let mut visited = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            if !visited.insert((left, right)) {
                continue;
            }
            match (left, right) {
                (CheckedType::Nominal(left), CheckedType::Nominal(right)) => {
                    if self.family(left)? != self.family(right)? {
                        return Ok(false);
                    }
                    let left = &self
                        .data
                        .nominals
                        .get(left.0 as usize)
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?
                        .kind;
                    let right = &self
                        .data
                        .nominals
                        .get(right.0 as usize)
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?
                        .kind;
                    match (left, right) {
                        (
                            CheckedNominalKind::Box {
                                referent: lt,
                                release: lc,
                                ..
                            },
                            CheckedNominalKind::Box {
                                referent: rt,
                                release: rc,
                                ..
                            },
                        ) => {
                            if lc != rc {
                                return Ok(false);
                            }
                            pending.push((*lt, *rt));
                        }
                        (
                            CheckedNominalKind::Struct { fields: left },
                            CheckedNominalKind::Struct { fields: right },
                        ) => {
                            if left.len() != right.len() {
                                return Ok(false);
                            }
                            pending.extend(
                                left.iter()
                                    .zip(right)
                                    .map(|(left, right)| (left.ty, right.ty)),
                            );
                        }
                        (
                            CheckedNominalKind::Enum { variants: left },
                            CheckedNominalKind::Enum { variants: right },
                        ) => {
                            if left.len() != right.len() {
                                return Ok(false);
                            }
                            for (left, right) in left.iter().zip(right) {
                                if left.tag != right.tag || left.fields.len() != right.fields.len()
                                {
                                    return Ok(false);
                                }
                                pending.extend(
                                    left.fields
                                        .iter()
                                        .zip(&right.fields)
                                        .map(|(left, right)| (left.ty, right.ty)),
                                );
                            }
                        }
                        (CheckedNominalKind::Opaque, CheckedNominalKind::Opaque) => {}
                        (
                            CheckedNominalKind::Shared {
                                state: left,
                                shape: left_shape,
                            },
                            CheckedNominalKind::Shared {
                                state: right,
                                shape: right_shape,
                            },
                        ) => match (left_shape, right_shape) {
                            (CheckedShared::Object, CheckedShared::Object) => {
                                pending.push((*left, *right))
                            }
                            (
                                CheckedShared::Map { entry: left_entry },
                                CheckedShared::Map { entry: right_entry },
                            ) => {
                                pending.push((*left, *right));
                                pending.push((*left_entry, *right_entry));
                            }
                            _ => return Ok(false),
                        },
                        _ => return Ok(false),
                    }
                }
                (
                    CheckedType::Window {
                        shape: ls,
                        element: left,
                        capacity: ln,
                    },
                    CheckedType::Window {
                        shape: rs,
                        element: right,
                        capacity: rn,
                    },
                ) if ls == rs && ln == rn => pending.push((
                    *self
                        .data
                        .elements
                        .get(left.index())
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                    *self
                        .data
                        .elements
                        .get(right.index())
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                )),
                (
                    CheckedType::Array {
                        element: left,
                        length: ln,
                    },
                    CheckedType::Array {
                        element: right,
                        length: rn,
                    },
                ) if ln == rn => pending.push((
                    *self
                        .data
                        .elements
                        .get(left.index())
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                    *self
                        .data
                        .elements
                        .get(right.index())
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                )),
                (CheckedType::Buffer { element: left }, CheckedType::Buffer { element: right })
                | (
                    CheckedType::Segments { element: left },
                    CheckedType::Segments { element: right },
                ) => {
                    pending.push((
                        *self
                            .data
                            .elements
                            .get(left.index())
                            .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                        *self
                            .data
                            .elements
                            .get(right.index())
                            .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                    ));
                }
                _ if left == right => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
}
