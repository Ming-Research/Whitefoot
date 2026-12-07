//! Active range facts, their instances, and the problems that judge one
//! obligation [RANGE-3, RANGE-4].
//!
//! A fact is a checked clause with a *frame*: what each place and value it
//! names denoted when it became active. A frame binds each place to one
//! version of one container, so a fact never changes meaning: a later write
//! makes a newer version, and a question about that version reaches the
//! fact's version only through the write's definition.
//!
//! One problem judges one obligation. Its instances are fixed by the
//! problem itself: every active fact is instantiated at each tuple whose
//! every bound variable takes a value some element read of the problem
//! already selects through one of the fact's own reads (its triggers), then
//! once more at the reads those first instances add. Second-round instances
//! form none. Written certificate instances join the completed two rounds.
//! A fact active only under join-arm guards forms the same instances, each
//! asserting its conclusions only where those guards also hold.

use std::collections::{BTreeMap, BTreeSet};

mod unchanged;

use super::super::model::CheckedMeasure;
use super::super::range_facts::{
    CheckedRangeClause, CheckedRangePlace, CheckedRangeProjection, CheckedRangeRelation,
    CheckedRangeRoot, CheckedRangeShape, CheckedRangeTerm, RangeComparison,
};
use super::solver::{
    AtomId, AtomKind, Capacity, E1Joins, Linear, Literal, Problem, Relation, Rule, Verdict,
};
use super::world::{
    AtomDef, ContainerId, FactId, Guarded, RangeBarrier, RangeFrame, Stored, VersionDef, VersionId,
    World, projections_overlap,
};

/// What one place of a clause denotes in a frame.
#[derive(Clone, Debug)]
pub(super) enum PlaceView {
    /// A run of elements: element `k` is the container's element at
    /// `prefix ++ [offset + k]` in `version`.
    Run {
        container: ContainerId,
        version: VersionId,
        generation: u32,
        prefix: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
        barrier: Option<RangeBarrier>,
        offset: Linear,
        length: Linear,
    },
    /// A `Segments`: element `[d, k]` in `version`, `rows` segments.
    Segments {
        container: ContainerId,
        version: VersionId,
        generation: u32,
        rows: Linear,
    },
    /// An indexable value below an outer container element.
    Element {
        barrier: Option<RangeBarrier>,
        version: VersionId,
        indices: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
    },
    /// A place the judgment cannot view.
    Unknown,
}

/// What a clause's places and values denote.
#[derive(Clone, Debug, Default)]
pub(super) struct Frame {
    pub(super) places: BTreeMap<CheckedRangePlace, PlaceView>,
    pub(super) values: BTreeMap<CheckedRangeRoot, Linear>,
    pub(super) value_reads: BTreeMap<CheckedRangeRoot, Vec<ReadProvenance>>,
    pub(super) aggregates: BTreeMap<CheckedRangeRoot, VersionId>,
}

impl Frame {
    /// [MSR-1] fixes the descriptor length wherever a formed term substituted
    /// its type's constant. A copied descriptor may read the source's length,
    /// so this equality connects the copy's bounds to the source's facts.
    fn type_facts(
        &self,
        world: &mut World,
        fixed_lengths: &BTreeSet<CheckedRangePlace>,
    ) -> BTreeSet<Literal> {
        fixed_lengths
            .iter()
            .filter_map(|place| {
                let fixed = Linear::constant(i128::from(place.fixed_length?));
                let length = match self.places.get(place)? {
                    PlaceView::Run { length, .. } => length.clone(),
                    PlaceView::Element {
                        version,
                        indices,
                        projection,
                        ..
                    } => {
                        let mut path = projection.clone();
                        path.push(CheckedRangeProjection::Measure(CheckedMeasure::Length));
                        world.read(
                            *version,
                            indices.clone(),
                            path,
                            Some(super::super::model::IntegerType::U64),
                        )
                    }
                    PlaceView::Segments { .. } | PlaceView::Unknown => return None,
                };
                (length != fixed).then(|| Literal::new(length, Relation::Equal, fixed))
            })
            .collect()
    }
}

/// One active fact.
#[derive(Clone, Debug)]
pub(super) struct Fact {
    pub(super) clause: CheckedRangeClause,
    pub(super) frame: Frame,
}

/// One clause formed at one tuple.
pub(super) struct Formed {
    pub(super) reads: Vec<Vec<ReadProvenance>>,
    /// Descriptor equalities needed by fixed-length substitutions in this instance.
    pub(super) type_facts: BTreeSet<Literal>,
    /// Each bound variable's range, the clause's guards, and the definedness
    /// of every read the ranges and guards form [RANGE-1].
    pub(super) premises: Vec<Literal>,
    pub(super) conditions: Vec<Rule>,
    pub(super) conclusions: Vec<Rule>,
}

/// Forms clause terms in one frame at one tuple.
struct Former<'world> {
    world: &'world mut World,
    frame: &'world Frame,
    binders: &'world [Linear],
    iterations: &'world [Linear],
    bounds: Vec<Literal>,
    guards: Vec<Literal>,
    fixed_lengths: BTreeSet<CheckedRangePlace>,
    reads: Vec<ReadProvenance>,
}

impl Former<'_> {
    /// Record only lengths actually substituted while forming terms. Delay
    /// descriptor reads until formation succeeds; the vacuity check must not
    /// introduce reads for a clause with no instances.
    fn fixed_length(&mut self, place: &CheckedRangePlace) -> Option<Linear> {
        let fixed = Linear::constant(i128::from(place.fixed_length?));
        self.fixed_lengths.insert(place.clone());
        Some(fixed)
    }

    fn term(&mut self, term: &CheckedRangeTerm) -> Option<Linear> {
        match term {
            CheckedRangeTerm::Constant(value) => Some(Linear::constant(*value)),
            CheckedRangeTerm::ConstGeneric { declaration, ty } => {
                Some(self.world.const_generic(*declaration, *ty))
            }
            CheckedRangeTerm::Bound(position) => self.binders.get(*position as usize).cloned(),
            CheckedRangeTerm::Iteration(position) => {
                self.iterations.get(*position as usize).cloned()
            }
            CheckedRangeTerm::Value(root) => {
                self.reads.extend(
                    self.frame
                        .value_reads
                        .get(root)
                        .into_iter()
                        .flatten()
                        .cloned(),
                );
                self.frame.values.get(root).cloned()
            }
            CheckedRangeTerm::ValueProjection {
                root,
                indices,
                projection,
                element,
            } => {
                let values = indices
                    .iter()
                    .map(|index| self.term(index))
                    .collect::<Option<Vec<_>>>()?;
                let version = *self.frame.aggregates.get(root)?;
                let implicit: Vec<_> = (0..values.len() as u32).collect();
                Some(self.projected_read(
                    version,
                    values,
                    projection,
                    *element,
                    &implicit,
                    Some(0),
                    None,
                ))
            }
            CheckedRangeTerm::Measure { place, measure, .. } => {
                if *measure == CheckedMeasure::Length
                    && let Some(length) = self.fixed_length(place)
                {
                    return Some(length);
                }
                match (self.frame.places.get(place)?, measure) {
                    (
                        PlaceView::Run {
                            length, barrier, ..
                        },
                        CheckedMeasure::Length,
                    ) => {
                        let length = length.clone();
                        let barrier = barrier.clone();
                        self.record_read(&length, barrier.as_ref());
                        Some(length)
                    }
                    (
                        PlaceView::Run {
                            container,
                            generation,
                            ..
                        },
                        measure,
                    ) => Some(self.world.measure(*container, *generation, *measure)),
                    (PlaceView::Segments { rows, .. }, CheckedMeasure::Length) => {
                        Some(rows.clone())
                    }
                    (
                        PlaceView::Element {
                            version,
                            indices,
                            projection,
                            barrier,
                        },
                        measure,
                    ) => {
                        let mut path = projection.clone();
                        path.push(CheckedRangeProjection::Measure(*measure));
                        let barrier = barrier.clone();
                        let value = self.world.read(
                            *version,
                            indices.clone(),
                            path,
                            Some(super::super::model::IntegerType::U64),
                        );
                        self.record_read(&value, barrier.as_ref());
                        Some(value)
                    }
                    _ => None,
                }
            }
            CheckedRangeTerm::SegmentLength { place, segment } => {
                let row = self.term(segment)?;
                match self.frame.places.get(place)?.clone() {
                    PlaceView::Segments {
                        container,
                        generation,
                        rows,
                        ..
                    } => {
                        self.within(&row, &rows);
                        Some(self.world.segment_length(container, generation, row))
                    }
                    PlaceView::Element {
                        version,
                        mut indices,
                        mut projection,
                        barrier,
                    } => {
                        projection.push(CheckedRangeProjection::Index(indices.len() as u32));
                        indices.push(row);
                        projection.push(CheckedRangeProjection::Measure(CheckedMeasure::Length));
                        Some(self.projected_read(
                            version,
                            indices,
                            &projection,
                            super::super::model::IntegerType::U64,
                            &[],
                            None,
                            barrier.as_ref(),
                        ))
                    }
                    _ => None,
                }
            }
            CheckedRangeTerm::Read {
                place,
                shape,
                indices,
                projection,
                element,
                implicit_indices,
                guarded_from,
            } => {
                let mut values = Vec::with_capacity(indices.len());
                for index in indices {
                    values.push(self.term(index)?);
                }
                match (self.frame.places.get(place)?.clone(), shape) {
                    (
                        PlaceView::Run {
                            version,
                            prefix,
                            projection: mut path,
                            barrier,
                            offset,
                            length,
                            ..
                        },
                        CheckedRangeShape::Run,
                    ) => {
                        let index = values.first()?;
                        let length = self.fixed_length(place).unwrap_or(length);
                        self.record_read(&length, barrier.as_ref());
                        self.within(index, &length);
                        let guarded = guarded_from.map(|at| at + path.len());
                        path.extend(super::world::shift_projection(projection, 0, prefix.len()));
                        let mut implicit: Vec<_> = implicit_indices
                            .iter()
                            .map(|index| *index + prefix.len() as u32)
                            .collect();
                        implicit.push(prefix.len() as u32);
                        let mut selected = prefix;
                        selected.push(offset.plus(index)?);
                        selected.extend_from_slice(&values[1..]);
                        Some(self.projected_read(
                            version,
                            selected,
                            &path,
                            *element,
                            &implicit,
                            guarded,
                            barrier.as_ref(),
                        ))
                    }
                    (
                        PlaceView::Segments {
                            container,
                            version,
                            generation,
                            rows,
                        },
                        CheckedRangeShape::Segments,
                    ) => {
                        let row = values.first()?;
                        let index = values.get(1)?;
                        self.within(row, &rows);
                        let length = self
                            .world
                            .segment_length(container, generation, row.clone());
                        self.within(index, &length);
                        Some(self.projected_read(
                            version,
                            values,
                            projection,
                            *element,
                            implicit_indices,
                            *guarded_from,
                            None,
                        ))
                    }
                    (
                        PlaceView::Element {
                            version,
                            indices: prefix,
                            projection: mut path,
                            barrier,
                        },
                        _,
                    ) => {
                        let base = prefix.len();
                        let count = match shape {
                            CheckedRangeShape::Run => 1,
                            CheckedRangeShape::Segments => 2,
                        };
                        for position in 0..count {
                            path.push(CheckedRangeProjection::Index((base + position) as u32));
                        }
                        let guarded = guarded_from.map(|at| at + path.len());
                        path.extend(super::world::shift_projection(projection, 0, base));
                        let mut implicit: Vec<_> = implicit_indices
                            .iter()
                            .map(|index| *index + base as u32)
                            .collect();
                        if let Some(length) = self.fixed_length(place) {
                            self.within(values.first()?, &length);
                            implicit.push(base as u32);
                        }
                        let mut indices = prefix;
                        indices.extend(values);
                        Some(self.projected_read(
                            version,
                            indices,
                            &path,
                            *element,
                            &implicit,
                            guarded,
                            barrier.as_ref(),
                        ))
                    }
                    _ => None,
                }
            }
            CheckedRangeTerm::Sum { terms, constant } => {
                let mut sum = Linear::constant(*constant);
                for (weight, part) in terms {
                    sum = sum.plus(&self.term(part)?.scaled(*weight)?)?;
                }
                Some(sum)
            }
        }
    }

    fn record_read(&mut self, value: &Linear, barrier: Option<&RangeBarrier>) {
        self.reads
            .extend(value.terms.iter().map(|(atom, _)| ReadProvenance {
                atom: *atom,
                frames: barrier.map_or_else(Vec::new, |barrier| barrier.frames.clone()),
            }));
    }

    #[allow(clippy::too_many_arguments)]
    fn projected_read(
        &mut self,
        version: VersionId,
        indices: Vec<Linear>,
        projection: &[CheckedRangeProjection],
        element: super::super::model::IntegerType,
        implicit_indices: &[u32],
        guarded_from: Option<usize>,
        barrier: Option<&RangeBarrier>,
    ) -> Linear {
        let mut depth = projection
            .iter()
            .find_map(|step| match step {
                CheckedRangeProjection::Index(position) => Some(*position as usize),
                _ => None,
            })
            .unwrap_or(indices.len());
        for (at, step) in projection.iter().enumerate() {
            if let CheckedRangeProjection::Index(position) = step {
                let position = *position as usize;
                depth = position + 1;
                if implicit_indices.contains(&(position as u32)) {
                    continue;
                }
                let mut length_path = projection[..at].to_vec();
                length_path.push(CheckedRangeProjection::Measure(CheckedMeasure::Length));
                let length = self.world.read(
                    version,
                    indices[..position].to_vec(),
                    length_path,
                    Some(super::super::model::IntegerType::U64),
                );
                self.record_read(&length, barrier);
                self.within(&indices[position], &length);
                depth = position + 1;
            }
            if let CheckedRangeProjection::Payload {
                variant, variants, ..
            } = step
            {
                let mut tag_path = projection[..at].to_vec();
                tag_path.push(CheckedRangeProjection::Tag(*variants));
                let tag = self
                    .world
                    .read(version, indices[..depth].to_vec(), tag_path, None);
                self.record_read(&tag, barrier);
                let guards = if guarded_from.is_some_and(|start| at >= start) {
                    &mut self.guards
                } else {
                    &mut self.bounds
                };
                guards.push(Literal::new(
                    tag,
                    Relation::Equal,
                    Linear::constant(*variant as i128),
                ));
            }
        }
        let value = self
            .world
            .read(version, indices, projection.to_vec(), Some(element));
        self.record_read(&value, barrier);
        value
    }

    fn within(&mut self, index: &Linear, length: &Linear) {
        self.bounds.push(Literal::new(
            index.clone(),
            Relation::GreaterEqual,
            Linear::constant(0),
        ));
        self.bounds
            .push(Literal::new(index.clone(), Relation::Less, length.clone()));
    }

    fn relation(&mut self, relation: &CheckedRangeRelation) -> Option<Literal> {
        let left = self.term(&relation.left)?;
        let right = self.term(&relation.right)?;
        Some(Literal::new(left, comparison(relation.comparison), right))
    }
}

pub(super) const fn comparison(comparison: RangeComparison) -> Relation {
    match comparison {
        RangeComparison::Equal => Relation::Equal,
        RangeComparison::NotEqual => Relation::NotEqual,
        RangeComparison::Less => Relation::Less,
        RangeComparison::LessEqual => Relation::LessEqual,
        RangeComparison::Greater => Relation::Greater,
        RangeComparison::GreaterEqual => Relation::GreaterEqual,
    }
}

/// An empty range contributes no tuple and no projected reads to a problem.
/// Compare affine endpoints before forming the clause's guards/conclusions;
/// fresh binders preserve dependencies between two written ranges.
pub(super) fn vacuous(world: &mut World, clause: &CheckedRangeClause, frame: &Frame) -> bool {
    let binders: Vec<_> = clause.binders.iter().map(|_| world.opaque(None)).collect();
    let mut former = Former {
        world,
        frame,
        binders: &binders,
        iterations: &[],
        bounds: Vec::new(),
        guards: Vec::new(),
        fixed_lengths: BTreeSet::new(),
        reads: Vec::new(),
    };
    clause.binders.iter().any(|binder| {
        let Some(start) = former.term(&binder.start) else {
            return false;
        };
        let Some(end) = former.term(&binder.end) else {
            return false;
        };
        end.minus(&start)
            .is_some_and(|width| width.is_constant() && width.constant <= 0)
    })
}

/// Forms `clause` in `frame` at the tuple `binders`, or `None` where the
/// frame cannot view one of its places.
pub(super) fn form(
    world: &mut World,
    clause: &CheckedRangeClause,
    frame: &Frame,
    binders: &[Linear],
    iterations: &[Linear],
) -> Option<Formed> {
    let mut former = Former {
        world,
        frame,
        binders,
        iterations,
        bounds: Vec::new(),
        guards: Vec::new(),
        fixed_lengths: BTreeSet::new(),
        reads: Vec::new(),
    };
    let mut premises = Vec::new();
    for (position, binder) in clause.binders.iter().enumerate() {
        let value = binders.get(position)?.clone();
        let start = former.term(&binder.start)?;
        let end = former.term(&binder.end)?;
        premises.push(Literal::new(value.clone(), Relation::GreaterEqual, start));
        premises.push(Literal::new(value, Relation::Less, end));
    }
    let mut conditions = Vec::new();
    for guard in &clause.guards {
        let literal = former.relation(guard)?;
        if former.guards.is_empty() {
            premises.push(literal);
        } else {
            conditions.push(Rule {
                guards: std::mem::take(&mut former.guards),
                conclusions: vec![literal],
            });
        }
    }
    // [RANGE-1] the ranges' and guards' reads condition every conclusion;
    // each conclusion's own reads, element selections and payload variants
    // alike, condition that conclusion only, so conclusions over payloads of
    // different variants each hold where their own variant is held.
    premises.append(&mut former.bounds);
    let mut conclusions = Vec::new();
    let mut reads = Vec::new();
    let prerequisite_reads = former.reads.clone();
    for conclusion in &clause.conclusions {
        former.reads = prerequisite_reads.clone();
        let literal = former.relation(conclusion)?;
        reads.push(former.reads.clone());
        let mut guards = std::mem::take(&mut former.bounds);
        guards.append(&mut former.guards);
        let mut seen: BTreeSet<Literal> = premises.iter().cloned().collect();
        guards.retain(|literal| seen.insert(literal.clone()));
        conclusions.push(Rule {
            guards,
            conclusions: vec![literal],
        });
    }
    // An expanded equality guard repeats the outer read's bounds in every
    // leaf. Each conclusion needs the conjunction once; repeated literals
    // otherwise cause a full theory probe per leaf per conclusion during
    // saturation.
    let mut seen = BTreeSet::new();
    premises.retain(|literal| seen.insert(literal.clone()));
    Some(Formed {
        type_facts: frame.type_facts(former.world, &former.fixed_lengths),
        reads,
        premises,
        conditions,
        conclusions,
    })
}

/// One read of a clause whose indices name bound variables directly.
struct Trigger {
    place: CheckedRangePlace,
    shape: CheckedRangeShape,
    /// Per index position: the bound variable it names, or `None`.
    positions: Vec<Option<u32>>,
    projection: Vec<CheckedRangeProjection>,
    /// Only an overflowing template uses the original aggregate prefix. It
    /// must still report capacity when a later, unmaterialized field is read.
    descendants: bool,
    /// An unchanged selection triggers at every read at or below it,
    /// including measures and the whole-element identity itself [RANGE-3].
    unchanged: bool,
}

fn collect_triggers(term: &CheckedRangeTerm, out: &mut Vec<Trigger>, overflowing: bool) {
    match term {
        CheckedRangeTerm::Read {
            place,
            shape,
            indices,
            projection,
            implicit_indices,
            guarded_from,
            ..
        } => {
            let unchanged = projection.last() == Some(&CheckedRangeProjection::WholeElement);
            let descendants = unchanged || (overflowing && guarded_from.is_some());
            let count = if descendants && !unchanged {
                implicit_indices
                    .first()
                    .map_or(indices.len(), |at| *at as usize)
            } else {
                indices.len()
            };
            let positions: Vec<Option<u32>> = indices[..count]
                .iter()
                .map(|index| match index {
                    CheckedRangeTerm::Bound(position) => Some(*position),
                    _ => None,
                })
                .collect();
            if positions.iter().any(Option::is_some) {
                out.push(Trigger {
                    place: place.clone(),
                    shape: *shape,
                    positions,
                    projection: if unchanged {
                        projection[..projection.len() - 1].to_vec()
                    } else if descendants {
                        projection[..guarded_from.unwrap()].to_vec()
                    } else {
                        projection.clone()
                    },
                    descendants,
                    unchanged,
                });
            }
            for index in indices {
                collect_triggers(index, out, overflowing);
            }
        }
        CheckedRangeTerm::SegmentLength { segment, .. } => {
            collect_triggers(segment, out, overflowing)
        }
        CheckedRangeTerm::Sum { terms, .. } => {
            for (_, part) in terms {
                collect_triggers(part, out, overflowing);
            }
        }
        CheckedRangeTerm::Constant(_)
        | CheckedRangeTerm::ConstGeneric { .. }
        | CheckedRangeTerm::Bound(_)
        | CheckedRangeTerm::Iteration(_)
        | CheckedRangeTerm::Value(_)
        | CheckedRangeTerm::ValueProjection { .. }
        | CheckedRangeTerm::Measure { .. } => {}
    }
}

/// The largest number of atoms one problem may reach.
pub(super) use super::super::range_facts::MAX_RANGE_ATOMS as MAX_ATOMS;
/// The largest number of instances one fact contributes to one problem.
pub(super) use super::super::range_facts::MAX_RANGE_INSTANCES as MAX_INSTANCES;

/// Source-path provenance belongs to one formed query, not to an interned read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ReadProvenance {
    pub(super) atom: AtomId,
    pub(super) frames: Vec<RangeFrame>,
}

/// A call-footprint precision loss and the conditions that keep it relevant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CallFootprintCandidate {
    pub(super) guards: Vec<Literal>,
    /// Every group must hold; the literals within one group are alternatives.
    pub(super) conditions: Vec<Vec<Literal>>,
    pub(super) restore: Literal,
}

/// Trace a query dependency's read to a widened call. Later writes contribute
/// OWN-7 separation conditions and joins contribute their selected arm guards.
/// Restoring equalities is confined to a counterfactual diagnostic query.
pub(super) fn call_footprint_losses(
    world: &mut World,
    reads: &[ReadProvenance],
    owed: &[Literal],
) -> Vec<CallFootprintCandidate> {
    let mut used = BTreeSet::new();
    for literal in owed {
        collect_literal(literal, &mut used);
    }
    let mut losses = Vec::new();
    for read in reads.iter().filter(|read| used.contains(&read.atom)) {
        let AtomDef::Read {
            version,
            indices,
            projection,
        } = world.atoms[read.atom as usize].def.clone()
        else {
            continue;
        };
        let ty = world.atoms[read.atom as usize].ty;
        let mut pending = vec![(version, Vec::new(), Vec::new())];
        while let Some((version, guards, conditions)) = pending.pop() {
            // An unresolved formal offset can widen only the write that
            // actually retained it. Optimistically remove that write in the
            // diagnostic query; this is never a definition for acceptance.
            let unresolved_previous = match &world.versions[version as usize].def {
                VersionDef::Write {
                    previous, indices, ..
                } if indices.iter().any(|index| {
                    index
                        .terms
                        .iter()
                        .any(|(atom, _)| world.unresolved_call_offsets.contains(atom))
                }) =>
                {
                    Some(*previous)
                }
                VersionDef::Havoc {
                    previous, indices, ..
                } if indices
                    .iter()
                    .any(|index| index.has_offset_in(&world.unresolved_call_offsets)) =>
                {
                    Some(*previous)
                }
                _ => None,
            };
            if let Some(previous) = unresolved_previous {
                let before = world.read(previous, indices.clone(), projection.clone(), ty);
                losses.push(CallFootprintCandidate {
                    guards: guards.clone(),
                    conditions: conditions.clone(),
                    restore: Literal::new(Linear::atom(read.atom), Relation::Equal, before),
                });
                pending.push((previous, guards, conditions));
                continue;
            }
            if let Some(loss) = world.call_footprint_losses.get(&version).cloned()
                && loss.frames.len() == read.frames.len()
                && loss.frames.iter().zip(&read.frames).all(|(written, read)| {
                    written.prefix == read.prefix
                        && written.projection == read.projection
                        && written.offset == read.offset
                        && written.start == read.start
                        && written.end == read.end
                        && written.captured.start.provably_same(read.captured.start)
                        && written.captured.end.provably_same(read.captured.end)
                })
            {
                let VersionDef::Havoc { previous, .. } = &world.versions[version as usize].def
                else {
                    continue;
                };
                let before = world.read(*previous, indices.clone(), projection.clone(), ty);
                let mut loss_candidate = CallFootprintCandidate {
                    guards: guards.clone(),
                    conditions: conditions.clone(),
                    restore: Literal::new(Linear::atom(read.atom), Relation::Equal, before),
                };
                if !projections_overlap(&projection, &loss.projection) {
                    losses.push(loss_candidate);
                } else {
                    let conditions: Vec<_> = loss
                        .indices
                        .iter()
                        .enumerate()
                        .flat_map(|(position, index)| index.separations(indices.get(position)))
                        .collect();
                    if !conditions.is_empty() {
                        loss_candidate.conditions.push(conditions);
                        losses.push(loss_candidate);
                    }
                }
            }
            let mut conditions = conditions;
            match &world.versions[version as usize].def {
                VersionDef::Write {
                    previous,
                    indices: written,
                    projection: path,
                    ..
                } => {
                    if projections_overlap(path, &projection) {
                        let separate: Vec<_> = written
                            .iter()
                            .zip(&indices)
                            .map(|(at, index)| {
                                Literal::new(index.clone(), Relation::NotEqual, at.clone())
                            })
                            .collect();
                        if separate.is_empty() {
                            continue;
                        }
                        conditions.push(separate);
                    }
                    pending.push((*previous, guards, conditions));
                }
                VersionDef::Havoc {
                    previous,
                    indices: written,
                    projection: path,
                } => {
                    if projections_overlap(path, &projection) {
                        let separate: Vec<_> = written
                            .iter()
                            .enumerate()
                            .flat_map(|(position, index)| index.separations(indices.get(position)))
                            .collect();
                        if separate.is_empty() {
                            continue;
                        }
                        conditions.push(separate);
                    }
                    pending.push((*previous, guards, conditions));
                }
                VersionDef::Forget {
                    previous,
                    projections,
                } if projections
                    .iter()
                    .all(|path| !projections_overlap(path, &projection)) =>
                {
                    pending.push((*previous, guards, conditions));
                }
                VersionDef::Join { join, versions } => {
                    for (arm, version) in versions.iter().enumerate() {
                        let mut arm_guards = guards.clone();
                        arm_guards.extend(world.joins[*join as usize][arm].iter().cloned());
                        pending.push((*version, arm_guards, conditions.clone()));
                    }
                }
                _ => {}
            }
        }
    }
    losses
}

/// One obligation's problem under construction, over world atoms.
#[derive(Clone, Default)]
pub(super) struct Query {
    /// Each substituted descriptor equality belongs to the query once, across
    /// its owed clause, automatic instances and written instances.
    pub(super) type_facts: BTreeSet<Literal>,
    /// Terms of the whole owed conjunction count toward the problem and
    /// seed instantiation, without assuming its other conclusions.
    pub(super) support: Vec<Literal>,
    pub(super) units: Vec<Literal>,
    pub(super) choices: Vec<Vec<Vec<Literal>>>,
    pub(super) rules: Vec<Rule>,
    /// Imported frame instances contribute step-2 definitions, not a round
    /// of automatic instantiation [RANGE-3].
    pub(super) frames: unchanged::Definitions,
    /// Reached whole sets, deduplicated across repeated path conditions.
    /// Each distinct member additionally counts once for its exclusion.
    pub(super) exclusions: BTreeSet<Literal>,
    pub(super) exclusion_members: usize,
    /// An expression already represented by one atom reuses that slot.
    /// Constants and compound expressions need one structural slot, shared
    /// across their sets, plus their normally collected definition inputs.
    pub(super) exclusion_expressions: BTreeSet<Linear>,
    /// E1: the value each definition choice defines, by choice index.
    pub(super) e1_defined: BTreeMap<usize, AtomId>,
}

impl Query {
    /// Counterfactual definitions are never used by the accepting query.
    /// Each choice states: guards and every separation group imply restore.
    pub(super) fn restore_call_footprints(
        &mut self,
        world: &mut World,
        reads: &[ReadProvenance],
        owed: &[Literal],
    ) -> bool {
        let candidates = call_footprint_losses(world, reads, owed);
        let found = !candidates.is_empty();
        for candidate in candidates {
            let mut alternatives: Vec<Vec<Literal>> = candidate
                .guards
                .iter()
                .map(|guard| vec![super::world::negated(guard)])
                .collect();
            alternatives.extend(
                candidate
                    .conditions
                    .iter()
                    .map(|conditions| conditions.iter().map(super::world::negated).collect()),
            );
            alternatives.push(vec![candidate.restore]);
            self.choices.push(alternatives);
        }
        found
    }

    // An included set is a negated exclusion. Source never states one: it
    // arises only when a path condition is negated, so it is counted as the
    // exclusion it negates.
    fn record_exclusion(&mut self, literal: &Literal) {
        if matches!(literal.relation, Relation::Excluded | Relation::Included) {
            let mut exclusion = literal.clone();
            exclusion.relation = Relation::Excluded;
            if self.exclusions.insert(exclusion) {
                // One atom with coefficient one plus any constant reuses that
                // atom, as RANGE-3 counts it; other expressions add one.
                if !matches!(literal.left.terms.as_slice(), [(_, 1)]) {
                    self.exclusion_expressions.insert(literal.left.clone());
                }
                self.exclusion_members = self
                    .exclusion_members
                    .saturating_add(literal.members().len());
            }
        }
    }

    fn add_instance(
        &mut self,
        world: &mut World,
        fact: &Fact,
        guards: &[Literal],
        binders: &[Linear],
        iterations: &[Linear],
        atoms: &mut BTreeSet<AtomId>,
    ) {
        let Some(formed) = form(world, &fact.clause, &fact.frame, binders, iterations) else {
            return;
        };
        for literal in formed.type_facts {
            if self.type_facts.insert(literal.clone()) {
                collect_literal(&literal, atoms);
            }
        }
        for mut conclusion in formed.conclusions {
            conclusion.guards.extend(formed.premises.iter().cloned());
            conclusion.guards.extend(guards.iter().cloned());
            self.frames.record(world, &conclusion, &formed.conditions);
            for literal in
                conclusion
                    .guards
                    .iter()
                    .chain(&conclusion.conclusions)
                    .chain(formed.conditions.iter().flat_map(|condition| {
                        condition.guards.iter().chain(&condition.conclusions)
                    }))
            {
                collect_literal(literal, atoms);
            }
            if formed.conditions.is_empty() {
                self.rules.push(conclusion);
            } else {
                // (B and every (G => C)) => Q is the disjunction of
                // !B, each (G and !C), and Q. Keep it in the existing
                // choice representation so a violated conditional premise
                // exposes the tag that lets another instance supply C.
                self.choices
                    .push(conditional_instance(&conclusion, &formed.conditions));
            }
        }
    }
}

/// An implication with conditional premises, in the solver's existing
/// disjunction-of-conjunctions representation. Each formed conclusion is one
/// literal, and each condition may assert a conjunction.
fn conditional_instance(conclusion: &Rule, conditions: &[Rule]) -> Vec<Vec<Literal>> {
    let mut alternatives: Vec<_> = conclusion
        .guards
        .iter()
        .flat_map(Literal::negation)
        .map(|literal| vec![literal])
        .collect();
    for condition in conditions {
        for negation in condition.conclusions.iter().flat_map(Literal::negation) {
            let mut violated = condition.guards.clone();
            violated.push(negation);
            alternatives.push(violated);
        }
    }
    alternatives.push(conclusion.conclusions.clone());
    alternatives
}

/// Judges one query with the given facts active, unconditionally or under
/// join-arm guards, and the given written instances, by the fixed procedure
/// of [`super::solver`].
pub(super) fn judge(
    world: &mut World,
    facts: &[Fact],
    active: &[FactId],
    guarded: &[Guarded],
    written: &[(FactId, Vec<Linear>, Vec<Linear>)],
    mut query: Query,
) -> Result<Verdict, Capacity> {
    let e1_start = super::e1::measuring().then(std::time::Instant::now);
    // Each active fact once, with the guard sets it holds under; an
    // unconditional activation subsumes every guarded one. A tuple is one
    // instance of its fact whatever the number of its guard sets [RANGE-3].
    let mut entries: Vec<(FactId, Vec<Vec<Literal>>)> = Vec::new();
    for (fact, guards) in active.iter().map(|fact| (*fact, &[] as &[Literal])).chain(
        guarded
            .iter()
            .map(|entry| (entry.fact, entry.guards.as_slice())),
    ) {
        match entries.iter_mut().find(|(held, _)| *held == fact) {
            Some((_, sets)) => {
                if sets.iter().any(Vec::is_empty) {
                    continue;
                }
                if guards.is_empty() {
                    *sets = vec![Vec::new()];
                } else if !sets.iter().any(|set| set == guards) {
                    sets.push(guards.to_vec());
                }
            }
            None => entries.push((fact, vec![guards.to_vec()])),
        }
    }
    let mut atoms: BTreeSet<AtomId> = BTreeSet::new();
    let mut expanded: BTreeSet<AtomId> = BTreeSet::new();
    for literal in query
        .units
        .iter()
        .chain(&query.type_facts)
        .chain(&query.support)
        .chain(query.choices.iter().flatten().flatten())
        .chain(
            query
                .rules
                .iter()
                .flat_map(|rule| rule.guards.iter().chain(&rule.conclusions)),
        )
    {
        collect_literal(literal, &mut atoms);
    }
    expand(world, &mut atoms, &mut expanded, &mut query)?;
    // Freeze the read set before each round. All facts see the same set,
    // regardless of their order; reads formed in round two never trigger a
    // third round. Keep each fact/tuple once across both rounds [RANGE-3].
    let mut seen = BTreeSet::new();
    let mut counts = BTreeMap::new();
    for _ in 0..2 {
        let ground: Vec<(VersionId, Vec<Linear>, Vec<CheckedRangeProjection>)> = atoms
            .iter()
            .filter_map(|atom| match &world.atoms[*atom as usize].def {
                AtomDef::Read {
                    version,
                    indices,
                    projection,
                } => Some((*version, indices.clone(), projection.clone())),
                _ => None,
            })
            .collect();
        let mut instances = Vec::new();
        for (fact_id, _) in &entries {
            let fact = &facts[*fact_id as usize];
            let mut triggers = Vec::new();
            if vacuous(world, &fact.clause, &fact.frame) {
                continue;
            }
            let mut projections = BTreeMap::new();
            for relation in fact
                .clause
                .relations()
                .filter(|relation| relation.projected)
            {
                *projections.entry(&relation.node).or_insert(0_usize) += 1;
            }
            for binder in &fact.clause.binders {
                collect_triggers(&binder.start, &mut triggers, false);
                collect_triggers(&binder.end, &mut triggers, false);
            }
            for relation in fact.clause.relations() {
                let overflowing = projections
                    .get(&relation.node)
                    .is_some_and(|count| *count > MAX_ATOMS);
                collect_triggers(&relation.left, &mut triggers, overflowing);
                collect_triggers(&relation.right, &mut triggers, overflowing);
            }
            let mut candidates: Vec<BTreeSet<Linear>> =
                vec![BTreeSet::new(); fact.clause.binders.len()];
            for trigger in &triggers {
                let Some(view) = fact.frame.places.get(&trigger.place) else {
                    continue;
                };
                for (version, indices, projection) in &ground {
                    let expected = match view {
                        PlaceView::Run {
                            prefix, projection, ..
                        } => {
                            let mut path = projection.clone();
                            path.extend(super::world::shift_projection(
                                &trigger.projection,
                                0,
                                prefix.len(),
                            ));
                            path
                        }
                        PlaceView::Element {
                            indices: prefix,
                            projection,
                            ..
                        } => {
                            let mut path = projection.clone();
                            let count = match trigger.shape {
                                CheckedRangeShape::Run => 1,
                                CheckedRangeShape::Segments => 2,
                            };
                            for position in 0..count {
                                path.push(CheckedRangeProjection::Index(
                                    (prefix.len() + position) as u32,
                                ));
                            }
                            path.extend(super::world::shift_projection(
                                &trigger.projection,
                                0,
                                prefix.len(),
                            ));
                            path
                        }
                        _ => trigger.projection.clone(),
                    };
                    let matches = if trigger.unchanged {
                        projection.starts_with(&expected)
                    } else if trigger.descendants {
                        projection.len() > expected.len()
                            && projection.starts_with(&expected)
                            && !matches!(
                                projection.last(),
                                Some(CheckedRangeProjection::Measure(_))
                            )
                    } else {
                        expected == *projection
                    };
                    if matches {
                        match_trigger(view, trigger, *version, indices, &mut candidates);
                    }
                }
            }
            // [RANGE-3] the ceiling counts the instances the fact forms: the
            // product over its binders, which is zero when one has no value.
            // Reads accumulate across rounds, so this also counts the union
            // of both rounds, not a fresh allowance of 256 for each.
            let formed = candidates
                .iter()
                .try_fold(1_usize, |product, values| product.checked_mul(values.len()));
            if formed.is_none_or(|formed| formed > MAX_INSTANCES) {
                return Err(Capacity::Instances);
            }
            let mut tuples: Vec<Vec<Linear>> = vec![Vec::new()];
            for values in &candidates {
                let mut next = Vec::new();
                for tuple in &tuples {
                    for value in values {
                        let mut extended = tuple.clone();
                        extended.push(value.clone());
                        next.push(extended);
                    }
                }
                tuples = next;
            }
            for tuple in tuples {
                if seen.insert((*fact_id, tuple.clone(), Vec::new())) {
                    count_instance(&mut counts, *fact_id)?;
                    instances.push((*fact_id, tuple));
                }
            }
        }
        for (fact_id, binders) in instances {
            let fact = &facts[fact_id as usize];
            let sets = entries
                .iter()
                .find(|(held, _)| *held == fact_id)
                .map(|(_, sets)| sets.as_slice())
                .unwrap_or_default();
            for guards in sets {
                query.add_instance(world, fact, guards, &binders, &[], &mut atoms);
            }
        }
        expand(world, &mut atoms, &mut expanded, &mut query)?;
    }
    // [RANGE-4] Written instances join the automatic instances; their reads
    // do not seed additional automatic rounds.
    for (fact_id, binders, iterations) in written {
        let fact = &facts[*fact_id as usize];
        if !vacuous(world, &fact.clause, &fact.frame)
            && seen.insert((*fact_id, binders.clone(), iterations.clone()))
        {
            count_instance(&mut counts, *fact_id)?;
            query.add_instance(world, fact, &[], binders, iterations, &mut atoms);
        }
    }
    expand(world, &mut atoms, &mut expanded, &mut query)?;
    // Each typed atom's range.
    let typed_from = query.units.len();
    for atom in &atoms {
        if let Some(ty) = world.atoms[*atom as usize].ty {
            let (low, high) = super::walk::integer_range(ty);
            let value = Linear::atom(*atom);
            query.units.push(Literal::new(
                value.clone(),
                Relation::GreaterEqual,
                Linear::constant(low),
            ));
            query.units.push(Literal::new(
                value,
                Relation::LessEqual,
                Linear::constant(high),
            ));
        }
    }
    let chosen = super::e1::chosen();
    if e1_start.is_none() && !chosen {
        return localize(world, &atoms, query).judge();
    }
    let joins = chosen.then(|| e1_joins(world, &atoms, &query, typed_from));
    let mut problem = localize(world, &atoms, query);
    let Some(e1_start) = e1_start else {
        // The timing mode: the chosen rule alone, uncounted.
        problem.e1 = joins.map(std::sync::Arc::new);
        return problem.judge();
    };
    let form_nanos = e1_start.elapsed().as_nanos();
    let goal: BTreeSet<AtomId> = super::e1::goal_atoms()
        .into_iter()
        .filter_map(|atom| atoms.iter().position(|held| *held == atom))
        .map(|position| position as AtomId)
        .collect();
    let atom_count = atoms.len();
    let instances: usize = counts.values().sum();
    // The reference judges the same problem today's way: every live join,
    // every item split.
    let reference = (joins.is_some() && super::e1::reference()).then(|| problem.clone());
    problem.e1 = joins.map(std::sync::Arc::new);
    let judge_start = std::time::Instant::now();
    let (verdict, measure) = problem.e1_judge(&goal, reference.as_ref())?;
    let judge_nanos = judge_start
        .elapsed()
        .as_nanos()
        .saturating_sub(measure.reference_nanos);
    super::e1::judged(
        atom_count,
        instances,
        form_nanos,
        judge_nanos,
        verdict == Verdict::Refuted,
        &measure,
    );
    Ok(verdict)
}

/// E1 chosen rule: which of the query's choices are a join's, each
/// alternative beginning with `selector == arm`; the values that make each
/// near: the defined value of a definition, the values a join's arms name
/// past their selector, or else every value the choice names; and the
/// literals that reach no value, join bounds and type ranges. In local
/// atom numbering, as [`localize`] numbers them.
fn e1_joins(world: &World, atoms: &BTreeSet<AtomId>, query: &Query, typed_from: usize) -> E1Joins {
    let local: BTreeMap<AtomId, AtomId> = atoms
        .iter()
        .enumerate()
        .map(|(index, atom)| (*atom, index as AtomId))
        .collect();
    let selector_of = |literal: &Literal| -> Option<AtomId> {
        if literal.relation != Relation::Equal || !literal.right.is_constant() {
            return None;
        }
        match literal.left.terms.as_slice() {
            [(atom, 1)] if literal.left.constant == 0 => {
                matches!(world.atoms[*atom as usize].def, AtomDef::Selector { .. }).then_some(*atom)
            }
            _ => None,
        }
    };
    let mut joins = E1Joins::default();
    for (index, choice) in query.choices.iter().enumerate() {
        let first = choice
            .iter()
            .map(|alternative| alternative.first().and_then(selector_of))
            .collect::<Option<Vec<_>>>();
        let is_join = first.as_ref().is_some_and(|selectors| !selectors.is_empty());
        let mut keys: BTreeSet<AtomId> = BTreeSet::new();
        if let Some(defined) = query.e1_defined.get(&index) {
            keys.insert(*defined);
        } else if is_join
            && let Some(join) = first
                .as_ref()
                .and_then(|selectors| selectors.first())
                .and_then(|selector| world.e1_selector_join(*selector))
            && world.joins.get(join as usize) == Some(choice)
        {
            for alternative in choice {
                for literal in alternative.iter().skip(1) {
                    collect_literal(literal, &mut keys);
                }
            }
        } else {
            for literal in choice.iter().flatten() {
                collect_literal(literal, &mut keys);
            }
        }
        joins.join.push(is_join);
        joins.keys.push(keys.iter().filter_map(|atom| local.get(atom).copied()).collect());
    }
    let map_linear = |linear: &Linear| -> Linear {
        let mut terms: Vec<(AtomId, i128)> = linear
            .terms
            .iter()
            .map(|(atom, coefficient)| (local[atom], *coefficient))
            .collect();
        terms.sort_unstable();
        Linear {
            terms,
            constant: linear.constant,
        }
    };
    for (position, literal) in query.units.iter().enumerate() {
        if position >= typed_from || world.e1_bounds.contains(literal) {
            let mut mapped = literal.clone();
            mapped.left = map_linear(&literal.left);
            mapped.right = map_linear(&literal.right);
            joins.nonseed.insert(mapped);
        }
    }
    joins
}

/// E1: whether the theory step alone refutes `units`, with each typed
/// atom's range and no definition opened, no choice probed and nothing
/// split: the bounds alone.
pub(super) fn units_refuted(world: &World, units: &[Literal]) -> Result<bool, Capacity> {
    let mut atoms: BTreeSet<AtomId> = BTreeSet::new();
    for literal in units {
        collect_literal(literal, &mut atoms);
    }
    close_over_indices(world, &mut atoms);
    let mut query = Query {
        units: units.to_vec(),
        ..Query::default()
    };
    push_ranges(world, &atoms, &mut query);
    localize(world, &atoms, query).e1_units_refuted()
}

/// A read's index tuple and a segment length's row name atoms of their own,
/// which localization maps too; no definition is added.
fn close_over_indices(world: &World, atoms: &mut BTreeSet<AtomId>) {
    loop {
        let mut more = BTreeSet::new();
        for atom in atoms.iter() {
            match &world.atoms[*atom as usize].def {
                AtomDef::Read { indices, .. } => {
                    for index in indices {
                        collect_linear(index, &mut more);
                    }
                }
                AtomDef::SegmentLength { row, .. } => collect_linear(row, &mut more),
                _ => {}
            }
        }
        let before = atoms.len();
        atoms.extend(more);
        if atoms.len() == before {
            break;
        }
    }
}

fn push_ranges(world: &World, atoms: &BTreeSet<AtomId>, query: &mut Query) {
    for atom in atoms {
        if let Some(ty) = world.atoms[*atom as usize].ty {
            let (low, high) = super::walk::integer_range(ty);
            let value = Linear::atom(*atom);
            query.units.push(Literal::new(
                value.clone(),
                Relation::GreaterEqual,
                Linear::constant(low),
            ));
            query.units.push(Literal::new(
                value,
                Relation::LessEqual,
                Linear::constant(high),
            ));
        }
    }
}

/// E1: the units connected to `target`'s values through shared values, the
/// only ones a projection onto `target` can use; a contradiction among the
/// others leaves the projection's bound as it is. A join bound in `bounds`
/// is taken where it names a reached value but reaches no further.
pub(super) fn connected(
    units: &[Literal],
    target: &Linear,
    bounds: &BTreeSet<Literal>,
) -> Vec<Literal> {
    let mut reached: BTreeSet<AtomId> = target.terms.iter().map(|(atom, _)| *atom).collect();
    let mut taken = vec![false; units.len()];
    loop {
        let mut grew = false;
        for (position, literal) in units.iter().enumerate() {
            if taken[position] {
                continue;
            }
            let mut atoms = BTreeSet::new();
            collect_literal(literal, &mut atoms);
            if atoms.is_empty() || atoms.iter().any(|atom| reached.contains(atom)) {
                taken[position] = true;
                // A join bound is read, but does not bring in what its other
                // values reach (`join-reach`).
                if !bounds.contains(literal) {
                    let before = reached.len();
                    reached.extend(atoms);
                    grew |= reached.len() > before;
                }
            }
        }
        if !grew {
            break;
        }
    }
    units
        .iter()
        .zip(taken)
        .filter(|(_, taken)| *taken)
        .map(|(literal, _)| literal.clone())
        .collect()
}

/// E1, instrument check only: the units an obligation's goal reaches, seeded
/// by its counterexamples' atoms and taken as [`connected`] takes them.
pub(super) fn near_units(world: &World, units: &[Literal], goal: &[Vec<Literal>]) -> Vec<Literal> {
    let mut seeds = BTreeSet::new();
    for literal in goal.iter().flatten() {
        collect_literal(literal, &mut seeds);
    }
    let target = Linear {
        terms: seeds.into_iter().map(|atom| (atom, 1)).collect(),
        constant: 0,
    };
    connected(units, &target, &world.e1_bounds)
}

/// E1: the value interval the theory step gives `target` over `units` and
/// each typed atom's range, with no split.
pub(super) fn interval(
    world: &World,
    units: &[Literal],
    target: &Linear,
) -> Result<super::solver::Projected, Capacity> {
    let units = connected(units, target, &world.e1_bounds);
    let mut atoms: BTreeSet<AtomId> = BTreeSet::new();
    for literal in &units {
        collect_literal(literal, &mut atoms);
    }
    collect_linear(target, &mut atoms);
    close_over_indices(world, &mut atoms);
    let mut query = Query {
        units,
        ..Query::default()
    };
    push_ranges(world, &atoms, &mut query);
    super::e1::projection_size(query.units.len(), atoms.len());
    let mut terms: Vec<(AtomId, i128)> = target
        .terms
        .iter()
        .filter_map(|(atom, coefficient)| {
            atoms
                .iter()
                .position(|held| held == atom)
                .map(|position| (position as AtomId, *coefficient))
        })
        .collect();
    terms.sort_unstable();
    let local = Linear {
        terms,
        constant: target.constant,
    };
    let problem = localize(world, &atoms, query);
    super::solver::project(&problem, &local)
}

/// Charge one tuple, irrespective of the number of its conclusions.
fn count_instance(counts: &mut BTreeMap<FactId, usize>, fact: FactId) -> Result<(), Capacity> {
    let count = counts.entry(fact).or_default();
    *count += 1;
    if *count > MAX_INSTANCES {
        return Err(Capacity::Instances);
    }
    Ok(())
}

fn match_trigger(
    view: &PlaceView,
    trigger: &Trigger,
    version: VersionId,
    indices: &[Linear],
    candidates: &mut [BTreeSet<Linear>],
) {
    let (view_version, prefix, offset) = match view {
        PlaceView::Run {
            version,
            prefix,
            offset,
            ..
        } => (*version, prefix.as_slice(), Some(offset)),
        PlaceView::Segments { version, .. } => (*version, &[][..], None),
        PlaceView::Element {
            version, indices, ..
        } => (*version, indices.as_slice(), None),
        PlaceView::Unknown => return,
    };
    let expected = prefix.len() + trigger.positions.len();
    if view_version != version
        || indices.len() < expected
        || (!trigger.descendants && indices.len() != expected)
    {
        return;
    }
    if indices[..prefix.len()] != *prefix {
        return;
    }
    for (position, binder) in trigger.positions.iter().enumerate() {
        let Some(binder) = binder else {
            continue;
        };
        let index = &indices[prefix.len() + position];
        let value = match offset {
            // The last position of a run view is relative to its offset.
            Some(offset) if position == 0 => index.minus(offset),
            _ => Some(index.clone()),
        };
        if let (Some(value), Some(set)) = (value, candidates.get_mut(*binder as usize)) {
            set.insert(value);
        }
    }
}

fn collect_literal(literal: &Literal, atoms: &mut BTreeSet<AtomId>) {
    for (atom, _) in literal.left.terms.iter().chain(literal.right.terms.iter()) {
        atoms.insert(*atom);
    }
}

fn collect_linear(linear: &Linear, atoms: &mut BTreeSet<AtomId>) {
    for (atom, _) in &linear.terms {
        atoms.insert(*atom);
    }
}

/// Adds every definition the problem's atoms carry: each read of a written
/// or joined version, and each joined value, as a choice over its cases,
/// until no atom is left undefined.
fn expand(
    world: &mut World,
    atoms: &mut BTreeSet<AtomId>,
    expanded: &mut BTreeSet<AtomId>,
    query: &mut Query,
) -> Result<(), Capacity> {
    // Each expansion call starts with all currently formed instances.
    // Later definitions register the conditions they introduce below.
    let exclusions: Vec<_> = query
        .units
        .iter()
        .chain(&query.type_facts)
        .chain(&query.support)
        .chain(query.choices.iter().flatten().flatten())
        .chain(
            query
                .rules
                .iter()
                .flat_map(|rule| rule.guards.iter().chain(&rule.conclusions)),
        )
        .filter(|literal| matches!(literal.relation, Relation::Excluded | Relation::Included))
        .cloned()
        .collect();
    for exclusion in exclusions {
        query.record_exclusion(&exclusion);
    }
    loop {
        if atoms
            .len()
            .saturating_add(query.exclusion_expressions.len())
            .saturating_add(query.exclusion_members)
            > MAX_ATOMS
        {
            return Err(Capacity::Atoms);
        }
        let Some(atom) = atoms.iter().copied().find(|atom| !expanded.contains(atom)) else {
            // Frame definitions also apply to reads introduced by ordinary
            // version definitions and second-round instances. They add no
            // tuple instances, and share this step-2 closure's atom ceiling.
            if unchanged::expand(world, atoms, query)? {
                continue;
            }
            return Ok(());
        };
        expanded.insert(atom);
        let def = world.atoms[atom as usize].def.clone();
        let ty = world.atoms[atom as usize].ty;
        let value = Linear::atom(atom);
        let mut alternatives: Vec<Vec<Literal>> = Vec::new();
        match def {
            AtomDef::Opaque | AtomDef::Measure => {}
            AtomDef::SegmentLength { row, .. } => collect_linear(&row, atoms),
            AtomDef::Read {
                version,
                indices,
                projection,
            } => {
                for index in &indices {
                    collect_linear(index, atoms);
                }
                if let Some(CheckedRangeProjection::Tag(variants)) = projection.last() {
                    query.units.push(Literal::new(
                        value.clone(),
                        Relation::GreaterEqual,
                        Linear::constant(0),
                    ));
                    query.units.push(Literal::new(
                        value.clone(),
                        Relation::Less,
                        Linear::constant(*variants as i128),
                    ));
                }
                match world.versions[version as usize].def.clone() {
                    VersionDef::Initial | VersionDef::Fresh => {}
                    VersionDef::Copied { source, arity }
                        if projection.last() != Some(&CheckedRangeProjection::WholeElement) =>
                    {
                        let mut path = source.projection;
                        path.extend((0..arity).map(|position| {
                            CheckedRangeProjection::Index((source.indices.len() + position) as u32)
                        }));
                        path.extend(super::world::shift_projection(
                            &projection,
                            0,
                            source.indices.len(),
                        ));
                        let selected = world.read(
                            source.version,
                            source.indices.into_iter().chain(indices).collect(),
                            path,
                            ty,
                        );
                        alternatives.push(vec![Literal::new(
                            value.clone(),
                            Relation::Equal,
                            selected,
                        )]);
                    }
                    // [RANGE-2] Copying preserves values, not storage
                    // identity, including collections materialized lazily
                    // from an aggregate's Slot::Read source.
                    VersionDef::Copied { .. } => {}
                    VersionDef::Forget {
                        previous,
                        projections,
                    } => {
                        if !projections
                            .iter()
                            .any(|path| projections_overlap(path, &projection))
                        {
                            let old = world.read(previous, indices.clone(), projection.clone(), ty);
                            alternatives.push(vec![Literal::new(
                                value.clone(),
                                Relation::Equal,
                                old,
                            )]);
                        }
                    }
                    VersionDef::Havoc {
                        previous,
                        indices: written,
                        projection: footprint,
                    } => {
                        let old = world.read(previous, indices.clone(), projection.clone(), ty);
                        let unchanged = Literal::new(value.clone(), Relation::Equal, old);
                        if !projections_overlap(&projection, &footprint) {
                            alternatives.push(vec![unchanged]);
                        } else {
                            let separate: Vec<_> = written
                                .iter()
                                .enumerate()
                                .flat_map(|(position, written)| {
                                    written.separations(indices.get(position))
                                })
                                .collect();
                            alternatives.push(separate.iter().map(super::world::negated).collect());
                            for condition in separate {
                                alternatives.push(vec![condition, unchanged.clone()]);
                            }
                        }
                    }
                    VersionDef::Write {
                        previous,
                        indices: written,
                        projection: footprint,
                        values: stored,
                    } => {
                        let old = world.read(previous, indices.clone(), projection.clone(), ty);
                        let mut hit: Vec<Literal> = indices
                            .iter()
                            .zip(&written)
                            .map(|(index, at)| {
                                Literal::new(index.clone(), Relation::Equal, at.clone())
                            })
                            .collect();
                        // Different declared fields are disjoint. An ancestor
                        // replacement overlaps every descendant, measures included.
                        if !projections_overlap(&projection, &footprint) {
                            hit.push(Literal::new(value.clone(), Relation::Equal, old.clone()));
                        } else if projection.last() != Some(&CheckedRangeProjection::WholeElement)
                            && let Some(relative) = projection.strip_prefix(footprint.as_slice())
                        {
                            for length in (0..=relative.len()).rev() {
                                if let Some(stored) = stored.get(&relative[..length]) {
                                    let defined = match stored {
                                        Stored::Int(value) if length == relative.len() => {
                                            Some(value.clone())
                                        }
                                        Stored::Collection {
                                            container,
                                            version,
                                            generation,
                                            arity,
                                        } => {
                                            let suffix = &relative[length..];
                                            match suffix {
                                                [CheckedRangeProjection::Measure(measure)] => {
                                                    Some(world.measure(
                                                        *container,
                                                        *generation,
                                                        *measure,
                                                    ))
                                                }
                                                [
                                                    CheckedRangeProjection::Index(at),
                                                    CheckedRangeProjection::Measure(
                                                        CheckedMeasure::Length,
                                                    ),
                                                ] if *arity == 2 => Some(world.segment_length(
                                                    *container,
                                                    *generation,
                                                    indices[*at as usize].clone(),
                                                )),
                                                [CheckedRangeProjection::Index(at), ..]
                                                    if suffix.len() >= *arity =>
                                                {
                                                    let at = *at as usize;
                                                    Some(world.read(
                                                        *version,
                                                        indices[at..].to_vec(),
                                                        super::world::shift_projection(
                                                            &suffix[*arity..],
                                                            at,
                                                            0,
                                                        ),
                                                        ty,
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        }
                                        Stored::Read(source) => {
                                            let mut path = source.projection.clone();
                                            path.extend(super::world::shift_projection(
                                                &relative[length..],
                                                written.len(),
                                                source.indices.len(),
                                            ));
                                            Some(
                                                world.read(
                                                    source.version,
                                                    source
                                                        .indices
                                                        .iter()
                                                        .cloned()
                                                        .chain(
                                                            indices[written.len()..]
                                                                .iter()
                                                                .cloned(),
                                                        )
                                                        .collect(),
                                                    path,
                                                    ty,
                                                ),
                                            )
                                        }
                                        _ => None,
                                    };
                                    if let Some(defined) = defined {
                                        hit.push(Literal::new(
                                            value.clone(),
                                            Relation::Equal,
                                            defined,
                                        ));
                                    }
                                    break;
                                }
                            }
                        }
                        alternatives.push(hit);
                        for (index, at) in indices.iter().zip(&written) {
                            alternatives.push(vec![
                                Literal::new(index.clone(), Relation::NotEqual, at.clone()),
                                Literal::new(value.clone(), Relation::Equal, old.clone()),
                            ]);
                        }
                    }
                    VersionDef::Join { join, versions } => {
                        let arms = world.joins[join as usize].clone();
                        for (arm, version) in arms.iter().zip(versions) {
                            let selected =
                                world.read(version, indices.clone(), projection.clone(), ty);
                            let mut alternative = arm.clone();
                            alternative.push(Literal::new(
                                value.clone(),
                                Relation::Equal,
                                selected,
                            ));
                            alternatives.push(alternative);
                        }
                        alternatives.extend(world.not_reached(join));
                    }
                }
            }
            // [RANGE-3] A joined value is the one of the arm taken where its
            // join was reached; elsewhere a later join took an arm that
            // bypassed it, and the value is unconstrained.
            AtomDef::Joined { join, values } => {
                let arms = world.joins[join as usize].clone();
                for (arm, selected) in arms.iter().zip(values) {
                    let mut alternative = arm.clone();
                    alternative.push(Literal::new(value.clone(), Relation::Equal, selected));
                    alternatives.push(alternative);
                }
                alternatives.extend(world.not_reached(join));
            }
            // [RANGE-3] A guard names a join's selector: the join took one of
            // its arms. Every choice over the join's arms already fixes the
            // selector, so the bare split is added only where none is in the
            // problem; a choice over the join's arms has an alternative
            // beginning with each arm's number, while a bypass names a few.
            // It names no arm's conditions, which hold only on paths through
            // the join, and a guard reaching past a later join one of whose
            // arms bypassed this one carries that join's guard too.
            AtomDef::Selector { arms } => {
                let split = query.choices.iter().any(|choice| {
                    (0..arms).all(|arm| {
                        let taken = Literal::new(
                            value.clone(),
                            Relation::Equal,
                            Linear::constant(i128::from(arm)),
                        );
                        choice
                            .iter()
                            .any(|alternative| alternative.first() == Some(&taken))
                    })
                });
                if !split {
                    alternatives = (0..arms)
                        .map(|arm| {
                            vec![Literal::new(
                                value.clone(),
                                Relation::Equal,
                                Linear::constant(i128::from(arm)),
                            )]
                        })
                        .collect();
                }
            }
        }
        if !alternatives.is_empty() {
            for literal in alternatives.iter().flatten() {
                collect_literal(literal, atoms);
                query.record_exclusion(literal);
            }
            query.e1_defined.insert(query.choices.len(), atom);
            query.choices.push(alternatives);
        }
    }
}

/// Renumbers the problem's atoms densely and gives the solver each read's
/// identity for congruence. `atoms` holds every atom the query names: each
/// literal's atoms were collected before [`expand`] closed the set.
fn localize(world: &World, atoms: &BTreeSet<AtomId>, query: Query) -> Problem {
    let local: BTreeMap<AtomId, AtomId> = atoms
        .iter()
        .enumerate()
        .map(|(index, atom)| (*atom, index as AtomId))
        .collect();
    let map_linear = |linear: &Linear| -> Linear {
        let mut terms: Vec<(AtomId, i128)> = linear
            .terms
            .iter()
            .map(|(atom, coefficient)| (local[atom], *coefficient))
            .collect();
        terms.sort_unstable();
        Linear {
            terms,
            constant: linear.constant,
        }
    };
    let map_literal = |literal: &Literal| -> Literal {
        let mut mapped = literal.clone();
        mapped.left = map_linear(&literal.left);
        mapped.right = map_linear(&literal.right);
        mapped
    };
    let mut reads: BTreeMap<(VersionId, Vec<CheckedRangeProjection>), u32> = BTreeMap::new();
    let mut descriptors: BTreeMap<(ContainerId, u32), u32> = BTreeMap::new();
    let mut kinds = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let kind = match &world.atoms[*atom as usize].def {
            AtomDef::Read {
                version,
                indices,
                projection,
            } => {
                let next = reads.len() as u32;
                let place = *reads.entry((*version, projection.clone())).or_insert(next);
                AtomKind::Read {
                    place,
                    indices: indices.iter().map(&map_linear).collect(),
                }
            }
            AtomDef::SegmentLength {
                container,
                generation,
                row,
            } => {
                let next = descriptors.len() as u32;
                let place = *descriptors.entry((*container, *generation)).or_insert(next);
                AtomKind::SegmentLength {
                    place,
                    segment: map_linear(row),
                }
            }
            _ => AtomKind::Plain,
        };
        kinds.push(kind);
    }
    let mut problem = Problem {
        atoms: kinds,
        ..Problem::default()
    };
    for literal in query.units.iter().chain(&query.type_facts) {
        problem.units.push(map_literal(literal));
    }
    for choice in &query.choices {
        let mut alternatives = Vec::with_capacity(choice.len());
        for alternative in choice {
            alternatives.push(alternative.iter().map(&map_literal).collect());
        }
        problem.choices.push(alternatives);
    }
    for rule in &query.rules {
        problem.rules.push(Rule {
            guards: rule.guards.iter().map(&map_literal).collect(),
            conclusions: rule.conclusions.iter().map(&map_literal).collect(),
        });
    }
    problem
}

#[cfg(test)]
mod aggregate_tests {
    use super::*;
    use crate::semantic::model::IntegerType;

    #[test]
    fn symbolic_const_clause_and_expression_share_one_typed_value() {
        use super::super::world::{State, Value};
        use crate::semantic::model::CheckedValue;
        let declaration = crate::DeclarationId::from_index(0).unwrap();
        let ty = IntegerType::U64;
        let mut world = World::default();
        let mut state = State::default();
        let Value::Int(read) = super::super::constants::value(
            &mut world,
            &mut state,
            &CheckedValue::ConstGeneric { declaration, ty },
        ) else {
            panic!("a const generic is an integer value")
        };
        let frame = Frame::default();
        let mut former = Former {
            world: &mut world,
            frame: &frame,
            binders: &[],
            iterations: &[],
            bounds: Vec::new(),
            guards: Vec::new(),
            fixed_lengths: BTreeSet::new(),
            reads: Vec::new(),
        };
        assert_eq!(
            former.term(&CheckedRangeTerm::ConstGeneric { declaration, ty }),
            Some(read.clone())
        );
        assert_ne!(
            former.term(&CheckedRangeTerm::ConstGeneric {
                declaration: crate::DeclarationId::from_index(1).unwrap(),
                ty,
            }),
            Some(read)
        );
        assert_eq!(world.atoms.len(), 2);
        assert!(world.atoms.iter().all(|atom| atom.ty == Some(ty)));
    }

    fn projected_fact(world: &mut World, count: usize) -> Fact {
        let root = CheckedRangeRoot::Result(0);
        let mut frame = Frame::default();
        frame
            .aggregates
            .insert(root, world.new_version(VersionDef::Initial));
        let node = crate::NodePath {
            components: Vec::new(),
        };
        Fact {
            frame,
            clause: CheckedRangeClause {
                contract_reads: Vec::new(),
                declaration: crate::DeclarationId::from_index(0).unwrap(),
                name: "projected".to_owned(),
                node: node.clone(),
                binders: Vec::new(),
                guards: Vec::new(),
                conclusions: (0..count)
                    .map(|field| CheckedRangeRelation {
                        node: node.clone(),
                        left: CheckedRangeTerm::ValueProjection {
                            root,
                            indices: Vec::new(),
                            projection: vec![CheckedRangeProjection::Field(field as u32)],
                            element: IntegerType::U64,
                        },
                        comparison: RangeComparison::Equal,
                        right: CheckedRangeTerm::Constant(0),
                        projected: true,
                    })
                    .collect(),
            },
        }
    }

    #[test]
    fn projected_conclusions_belong_to_one_instance() {
        let mut world = World::default();
        let fact = projected_fact(&mut world, MAX_INSTANCES + 1);
        assert_eq!(
            judge(&mut world, &[fact], &[0], &[], &[], Query::default()),
            Ok(Verdict::Open)
        );
    }

    #[test]
    fn expanded_array_bounds_and_type_facts_are_not_repeated_per_projection() {
        use crate::semantic::range_facts::CheckedRangeBinder;
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, MAX_INSTANCES + 1);
        let place = CheckedRangePlace {
            root: CheckedRangeRoot::Result(1),
            path: Vec::new(),
            fixed_length: Some(1),
        };
        let length = world.opaque(Some(IntegerType::U64));
        fact.frame.places.insert(
            place.clone(),
            PlaceView::Run {
                container: 0,
                version: world.new_version(VersionDef::Initial),
                generation: 0,
                prefix: Vec::new(),
                projection: Vec::new(),
                barrier: None,
                offset: Linear::constant(0),
                length: length.clone(),
            },
        );
        fact.clause.binders.push(CheckedRangeBinder {
            start: CheckedRangeTerm::Constant(0),
            end: CheckedRangeTerm::Measure {
                place: place.clone(),
                measure: CheckedMeasure::Length,
                shape: CheckedRangeShape::Run,
            },
        });
        for (index, relation) in fact.clause.conclusions.iter_mut().enumerate() {
            let index = CheckedRangeTerm::Constant(index as i128);
            relation.left = CheckedRangeTerm::Read {
                place: place.clone(),
                shape: CheckedRangeShape::Run,
                indices: vec![CheckedRangeTerm::Bound(0), index.clone()],
                projection: vec![CheckedRangeProjection::Index(1)],
                element: IntegerType::U8,
                implicit_indices: vec![1],
                guarded_from: Some(0),
            };
            relation.right = CheckedRangeTerm::ValueProjection {
                root: CheckedRangeRoot::Result(0),
                indices: vec![index],
                projection: vec![CheckedRangeProjection::Index(0)],
                element: IntegerType::U8,
            };
        }
        let k = world.opaque(None);
        let formed = form(
            &mut world,
            &fact.clause,
            &fact.frame,
            std::slice::from_ref(&k),
            &[],
        )
        .unwrap();
        let expected = BTreeSet::from([Literal::new(length, Relation::Equal, Linear::constant(1))]);
        assert_eq!(formed.type_facts, expected);
        assert_eq!(
            formed.premises,
            vec![
                Literal::new(k.clone(), Relation::GreaterEqual, Linear::constant(0)),
                Literal::new(k.clone(), Relation::Less, Linear::constant(1)),
            ],
            "every projection repeats the same two outer bounds"
        );
        let mut query = Query {
            type_facts: formed.type_facts,
            ..Query::default()
        };
        let mut atoms = BTreeSet::new();
        for literal in &query.type_facts {
            collect_literal(literal, &mut atoms);
        }
        // The owed clause and distinct instances share the descriptor fact.
        // Every instance still contributes every projection and its atoms.
        for binder in [k, world.opaque(None)] {
            query.add_instance(&mut world, &fact, &[], &[binder], &[], &mut atoms);
        }
        assert_eq!(query.type_facts, expected);
        assert_eq!(query.rules.len(), 2 * fact.clause.conclusions.len());
        assert!(query.rules.iter().all(|rule| rule.guards.len() == 2));
        let problem = localize(&world, &atoms, query);
        assert_eq!(problem.units.len(), 1);
    }

    #[test]
    fn type_facts_follow_substituted_lengths_and_preserve_source_reads() {
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, 1);
        let place = CheckedRangePlace {
            root: CheckedRangeRoot::Result(1),
            path: Vec::new(),
            fixed_length: Some(1),
        };
        let version = world.new_version(VersionDef::Initial);
        let indices = vec![Linear::constant(0)];
        let projection = vec![CheckedRangeProjection::Field(0)];
        fact.frame.places.insert(
            place.clone(),
            PlaceView::Element {
                barrier: None,
                version,
                indices: indices.clone(),
                projection: projection.clone(),
            },
        );
        let formed = form(&mut world, &fact.clause, &fact.frame, &[], &[]).unwrap();
        assert!(
            formed.type_facts.is_empty(),
            "an unused place needs no length read"
        );
        assert!(!world.atoms.iter().any(|atom| {
            matches!(&atom.def, AtomDef::Read { projection, .. }
                if projection.last() == Some(&CheckedRangeProjection::Measure(CheckedMeasure::Length)))
        }));

        fact.clause.conclusions[0].left = CheckedRangeTerm::Measure {
            place: place.clone(),
            measure: CheckedMeasure::Length,
            shape: CheckedRangeShape::Run,
        };
        let formed = form(&mut world, &fact.clause, &fact.frame, &[], &[]).unwrap();
        let mut length_path = projection;
        length_path.push(CheckedRangeProjection::Measure(CheckedMeasure::Length));
        let source_length = world.read(version, indices, length_path, Some(IntegerType::U64));
        let expected = BTreeSet::from([Literal::new(
            source_length.clone(),
            Relation::Equal,
            Linear::constant(1),
        )]);
        assert_eq!(formed.type_facts, expected);
        assert_eq!(
            formed.conclusions[0].conclusions[0].left,
            Linear::constant(1)
        );

        fact.clause.conclusions[0].left = CheckedRangeTerm::Read {
            place: place.clone(),
            shape: CheckedRangeShape::Run,
            indices: vec![CheckedRangeTerm::Constant(0)],
            projection: Vec::new(),
            element: IntegerType::U64,
            implicit_indices: Vec::new(),
            guarded_from: None,
        };
        let formed = form(&mut world, &fact.clause, &fact.frame, &[], &[]).unwrap();
        assert_eq!(
            formed.type_facts, expected,
            "an element view substitutes its bound"
        );

        // A copied collection's Run length is the same source descriptor read.
        fact.frame.places.insert(
            place.clone(),
            PlaceView::Run {
                container: 0,
                version: world.new_version(VersionDef::Initial),
                generation: 0,
                prefix: Vec::new(),
                projection: Vec::new(),
                barrier: None,
                offset: Linear::constant(0),
                length: source_length,
            },
        );
        let formed = form(&mut world, &fact.clause, &fact.frame, &[], &[]).unwrap();
        assert_eq!(
            formed.type_facts, expected,
            "a copied run substitutes its bound without losing the source's length"
        );
        let PlaceView::Run { length, .. } = fact.frame.places.get_mut(&place).unwrap() else {
            unreachable!()
        };
        *length = Linear::constant(1);
        let formed = form(&mut world, &fact.clause, &fact.frame, &[], &[]).unwrap();
        assert!(
            formed.type_facts.is_empty(),
            "a constant descriptor needs no bridge"
        );
    }

    #[test]
    fn a_vacuous_fixed_length_adds_no_descriptor_read() {
        use crate::semantic::range_facts::CheckedRangeBinder;
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, 1);
        let place = CheckedRangePlace {
            root: CheckedRangeRoot::Result(1),
            path: Vec::new(),
            fixed_length: Some(0),
        };
        fact.frame.places.insert(
            place.clone(),
            PlaceView::Element {
                barrier: None,
                version: world.new_version(VersionDef::Initial),
                indices: vec![Linear::constant(0)],
                projection: Vec::new(),
            },
        );
        fact.clause.binders.push(CheckedRangeBinder {
            start: CheckedRangeTerm::Constant(0),
            end: CheckedRangeTerm::Measure {
                place,
                measure: CheckedMeasure::Length,
                shape: CheckedRangeShape::Run,
            },
        });
        assert!(vacuous(&mut world, &fact.clause, &fact.frame));
        assert!(
            world
                .atoms
                .iter()
                .all(|atom| !matches!(atom.def, AtomDef::Read { .. }))
        );
    }

    #[test]
    fn written_instance_ceiling_counts_tuples_not_conclusions() {
        use crate::semantic::range_facts::CheckedRangeBinder;
        for count in [MAX_INSTANCES, MAX_INSTANCES + 1] {
            let mut world = World::default();
            let mut fact = projected_fact(&mut world, 2);
            fact.clause.binders.push(CheckedRangeBinder {
                start: CheckedRangeTerm::Constant(0),
                end: CheckedRangeTerm::Constant(1000),
            });
            let written: Vec<_> = (0..count)
                .map(|index| (0, vec![Linear::constant(index as i128)], Vec::new()))
                .collect();
            assert_eq!(
                judge(&mut world, &[fact], &[], &[], &written, Query::default()),
                if count == MAX_INSTANCES {
                    Ok(Verdict::Open)
                } else {
                    Err(Capacity::Instances)
                }
            );
        }
    }

    #[test]
    fn a_vacuous_expansion_adds_neither_instances_nor_atoms() {
        use crate::semantic::range_facts::CheckedRangeBinder;
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, MAX_ATOMS + 1);
        fact.clause.binders.push(CheckedRangeBinder {
            start: CheckedRangeTerm::Constant(0),
            end: CheckedRangeTerm::Constant(0),
        });
        let written: Vec<_> = (0..=MAX_INSTANCES)
            .map(|index| (0, vec![Linear::constant(index as i128)], Vec::new()))
            .collect();
        assert_eq!(
            judge(&mut world, &[fact], &[0], &[], &written, Query::default()),
            Ok(Verdict::Open)
        );
        assert!(
            world
                .atoms
                .iter()
                .all(|atom| !matches!(atom.def, AtomDef::Read { .. }))
        );
    }

    #[test]
    fn every_projected_conclusion_counts_toward_the_atom_ceiling() {
        // The base context leaves exactly one atom for the fact's projections.
        // Support terms seed the problem without assuming a contradiction.
        for count in [1, 2] {
            let mut world = World::default();
            let mut query = Query::default();
            for _ in 0..MAX_ATOMS - 1 {
                query.support.push(Literal::new(
                    world.opaque(None),
                    Relation::Equal,
                    Linear::constant(0),
                ));
            }
            let fact = projected_fact(&mut world, count);
            assert_eq!(
                judge(&mut world, &[fact], &[0], &[], &[], query),
                if count == 1 {
                    Ok(Verdict::Open)
                } else {
                    Err(Capacity::Atoms)
                }
            );
        }
    }

    #[test]
    fn a_read_of_an_unmaterialized_field_still_reports_capacity() {
        use crate::semantic::range_facts::CheckedRangeBinder;
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, MAX_ATOMS + 1);
        let place = CheckedRangePlace {
            root: CheckedRangeRoot::Result(0),
            path: Vec::new(),
            fixed_length: None,
        };
        let version = world.new_version(VersionDef::Initial);
        fact.frame.places.insert(
            place.clone(),
            PlaceView::Run {
                container: 0,
                version,
                generation: 0,
                prefix: Vec::new(),
                projection: Vec::new(),
                barrier: None,
                offset: Linear::constant(0),
                length: Linear::constant(1),
            },
        );
        fact.clause.binders.push(CheckedRangeBinder {
            start: CheckedRangeTerm::Constant(0),
            end: CheckedRangeTerm::Constant(1),
        });
        for relation in &mut fact.clause.conclusions {
            let CheckedRangeTerm::ValueProjection {
                projection,
                element,
                ..
            } = &relation.left
            else {
                unreachable!()
            };
            relation.left = CheckedRangeTerm::Read {
                place: place.clone(),
                shape: CheckedRangeShape::Run,
                indices: vec![CheckedRangeTerm::Bound(0)],
                projection: projection.clone(),
                element: *element,
                implicit_indices: Vec::new(),
                guarded_from: Some(0),
            };
        }
        for (projection, expected) in [
            (
                vec![CheckedRangeProjection::Field(9999)],
                Err(Capacity::Atoms),
            ),
            (
                vec![
                    CheckedRangeProjection::Field(9999),
                    CheckedRangeProjection::Measure(CheckedMeasure::Length),
                ],
                Ok(Verdict::Open),
            ),
            (Vec::new(), Ok(Verdict::Open)),
        ] {
            let read = world.read(
                version,
                vec![Linear::constant(0)],
                projection,
                Some(IntegerType::U64),
            );
            let query = Query {
                support: vec![Literal::new(read, Relation::Equal, Linear::constant(0))],
                ..Query::default()
            };
            assert_eq!(
                judge(&mut world, &[fact.clone()], &[0], &[], &[], query),
                expected
            );
        }
    }

    #[test]
    fn bool_values_keep_distinct_stable_declaration_order_tags() {
        use super::super::world::{Cond, Value};
        let mut world = World::default();
        for (truth, expected) in [(true, 0), (false, 1)] {
            let Value::Bool(_, tag) = world.boolean(Cond::Constant(truth)) else {
                unreachable!()
            };
            assert_eq!(tag, Linear::constant(expected));
        }
        let first = world.boolean(Cond::Unknown);
        assert_eq!(first, first.clone(), "copying preserves the value identity");
        assert_ne!(
            first,
            world.boolean(Cond::Unknown),
            "unrelated Bool values are distinct"
        );
    }

    /// [RANGE-1] two written conclusions over payloads of different variants
    /// of one element, `code[j].Jump.t < 9, code[j].Branch.t < 9`, each hold
    /// where their own variant is held: the binder's range and the element's
    /// selection condition both, while each payload's tag conditions only its
    /// own conclusion. Shared tags would make every instance vacuous.
    #[test]
    fn written_payload_conclusions_are_conditioned_by_their_own_reads() {
        use crate::semantic::range_facts::CheckedRangeBinder;
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, 0);
        let place = CheckedRangePlace {
            root: CheckedRangeRoot::Result(1),
            path: Vec::new(),
            fixed_length: None,
        };
        let length = world.opaque(Some(IntegerType::U64));
        fact.frame.places.insert(
            place.clone(),
            PlaceView::Run {
                container: 0,
                version: world.new_version(VersionDef::Initial),
                generation: 0,
                prefix: Vec::new(),
                projection: Vec::new(),
                barrier: None,
                offset: Linear::constant(0),
                length: length.clone(),
            },
        );
        fact.clause.binders.push(CheckedRangeBinder {
            start: CheckedRangeTerm::Constant(0),
            end: CheckedRangeTerm::Measure {
                place: place.clone(),
                measure: CheckedMeasure::Length,
                shape: CheckedRangeShape::Run,
            },
        });
        fact.clause.conclusions = (0..2)
            .map(|variant| CheckedRangeRelation {
                node: fact.clause.node.clone(),
                left: CheckedRangeTerm::Read {
                    place: place.clone(),
                    shape: CheckedRangeShape::Run,
                    indices: vec![CheckedRangeTerm::Bound(0)],
                    projection: vec![CheckedRangeProjection::Payload {
                        variant,
                        field: 0,
                        variants: 3,
                    }],
                    element: IntegerType::U64,
                    implicit_indices: Vec::new(),
                    guarded_from: None,
                },
                comparison: RangeComparison::Less,
                right: CheckedRangeTerm::Constant(9),
                projected: false,
            })
            .collect();
        let k = world.opaque(None);
        let formed = form(
            &mut world,
            &fact.clause,
            &fact.frame,
            std::slice::from_ref(&k),
            &[],
        )
        .unwrap();
        assert_eq!(
            formed.premises,
            vec![
                Literal::new(k.clone(), Relation::GreaterEqual, Linear::constant(0)),
                Literal::new(k.clone(), Relation::Less, length),
            ],
            "only the binder's range and the shared element selection are premises"
        );
        assert_eq!(formed.conclusions.len(), 2);
        for (variant, rule) in formed.conclusions.iter().enumerate() {
            assert_eq!(rule.guards.len(), 1, "{:?}", rule.guards);
            assert_eq!(rule.guards[0].relation, Relation::Equal);
            assert_eq!(rule.guards[0].right, Linear::constant(variant as i128));
        }
    }

    #[test]
    fn enum_payload_domains_do_not_enter_the_clause_premises() {
        let mut world = World::default();
        let mut fact = projected_fact(&mut world, 1);
        let root = CheckedRangeRoot::Result(0);
        fact.clause.conclusions = (0..2)
            .map(|variant| CheckedRangeRelation {
                node: fact.clause.node.clone(),
                left: CheckedRangeTerm::ValueProjection {
                    root,
                    indices: Vec::new(),
                    projection: vec![CheckedRangeProjection::Payload {
                        variant,
                        field: 0,
                        variants: 2,
                    }],
                    element: IntegerType::U64,
                },
                comparison: RangeComparison::Equal,
                right: CheckedRangeTerm::Constant(3),
                projected: true,
            })
            .collect();
        let formed = form(&mut world, &fact.clause, &fact.frame, &[], &[]).unwrap();
        assert!(
            formed.premises.is_empty(),
            "mutually exclusive tags must not make the whole clause vacuous"
        );
        assert_eq!(formed.conclusions.len(), 2);
        for (variant, rule) in formed.conclusions.iter().enumerate() {
            assert_eq!(rule.guards.len(), 1);
            assert_eq!(rule.guards[0].right, Linear::constant(variant as i128));
        }
    }
}

#[cfg(test)]
mod integer_exclusion_tests {
    use super::super::solver::exclusion_cases;
    use super::*;

    #[test]
    fn whole_exclusion_uses_only_nonempty_gaps() {
        let cases = exclusion_cases(Linear::atom(0), &[0, 1, 2, 5]);
        assert_eq!(
            cases.len(),
            3,
            "only three nonempty complement gaps, without an inactive case"
        );
        assert!(
            cases
                .iter()
                .flatten()
                .all(|literal| literal.relation != Relation::NotEqual)
        );
        assert_eq!(exclusion_cases(Linear::atom(0), &[]).len(), 1);
    }

    #[test]
    fn separated_exclusion_members_have_exactly_cardinality_plus_one_gaps() {
        let cases = exclusion_cases(Linear::atom(0), &[0, 2, 4, 6]);
        assert_eq!(cases.len(), 5);
        assert!(cases.iter().all(|case| !case.is_empty()));
        assert!(cases.iter().flatten().all(|literal| {
            matches!(literal.relation, Relation::Less | Relation::Greater)
                && literal.left == Linear::atom(0)
        }));
        assert_eq!(
            exclusion_cases(Linear::atom(0), &[]),
            vec![Vec::<Literal>::new()]
        );
    }

    #[test]
    fn exclusion_and_bounds_determine_remaining_value() {
        let mut world = World::default();
        let value = world.opaque(Some(super::super::super::model::IntegerType::U64));
        let exclusion = Literal::exclusion(value.clone(), vec![0, 1, 2].into());
        let query = Query {
            units: vec![
                exclusion,
                Literal::new(value.clone(), Relation::LessEqual, Linear::constant(3)),
                Literal::new(value, Relation::NotEqual, Linear::constant(3)),
            ],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Refuted)
        );
    }

    #[test]
    fn exclusion_join_does_not_restrict_another_arm() {
        let mut world = World::default();
        let value = world.opaque(None);
        let exclusion = Literal::exclusion(value.clone(), vec![0, 1, 2].into());
        let zero = Literal::new(value.clone(), Relation::Equal, Linear::constant(0));
        let query = Query {
            units: vec![zero.clone()],
            choices: vec![vec![vec![exclusion], vec![zero]]],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Open)
        );
    }

    #[test]
    fn unreferenced_exclusion_does_not_count_toward_a_problem() {
        let mut world = World::default();
        let value = world.opaque(None);
        let values = (0..MAX_ATOMS as i128).collect::<Vec<_>>().into();
        let _unused = Literal::exclusion(value.clone(), values);
        let query = Query {
            units: vec![Literal::new(value, Relation::Equal, Linear::constant(0))],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Open)
        );
    }

    #[test]
    fn repeated_exclusion_conditions_count_members_once() {
        let mut world = World::default();
        let value = world.opaque(None);
        let exclusion = Literal::exclusion(
            value.clone(),
            (0..(MAX_ATOMS - 1) as i128).collect::<Vec<_>>().into(),
        );
        let query = Query {
            units: vec![
                exclusion.clone(),
                Literal::new(value, Relation::Equal, Linear::constant(-1)),
            ],
            choices: vec![vec![vec![exclusion.clone()], vec![exclusion]]],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Open)
        );
    }

    #[test]
    fn duplicate_members_count_once_at_the_structural_ceiling() {
        let mut world = World::default();
        let value = world.opaque(None);
        let mut values: Vec<_> = (0..(MAX_ATOMS - 1) as i128).rev().collect();
        values.extend([0, 1, 2]);
        let exclusion = Literal::exclusion(value.clone(), values.into());
        assert_eq!(exclusion.members().len(), MAX_ATOMS - 1);
        let query = Query {
            units: vec![
                exclusion,
                Literal::new(value, Relation::Equal, Linear::constant(-1)),
            ],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Open)
        );
    }

    #[test]
    fn distinct_exclusion_sets_count_their_own_members() {
        let mut world = World::default();
        let value = world.opaque(None);
        let first = Literal::exclusion(
            value.clone(),
            (0..(MAX_ATOMS - 1) as i128).collect::<Vec<_>>().into(),
        );
        let second = Literal::exclusion(value, vec![0].into());
        let query = Query {
            units: vec![first, second],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Err(Capacity::Atoms)
        );
    }

    #[test]
    fn exclusion_negation_is_exact_for_fixed_values_and_empty_sets() {
        for members in [vec![], vec![0, 1, 2]] {
            for selected in [-1, 0, 1, 2, 3] {
                for negate in [false, true] {
                    let mut world = World::default();
                    let value = world.opaque(None);
                    let exclusion = Literal::exclusion(value.clone(), members.clone().into());
                    let condition = if negate {
                        super::super::world::negated(&exclusion)
                    } else {
                        exclusion
                    };
                    let query = Query {
                        units: vec![
                            condition,
                            Literal::new(value, Relation::Equal, Linear::constant(selected)),
                        ],
                        ..Query::default()
                    };
                    let holds = members.contains(&selected) == negate;
                    let expected = if holds {
                        Verdict::Open
                    } else {
                        Verdict::Refuted
                    };
                    assert_eq!(
                        judge(&mut world, &[], &[], &[], &[], query),
                        Ok(expected),
                        "members={members:?}, selected={selected}, negate={negate}"
                    );
                }
            }
        }
    }

    #[test]
    fn exclusion_as_guard_uses_exact_membership_negation() {
        let mut world = World::default();
        let value = world.opaque(None);
        let exclusion = Literal::exclusion(value.clone(), vec![0, 1, 2].into());
        let query = Query {
            units: vec![Literal::new(value, Relation::Greater, Linear::constant(2))],
            rules: vec![Rule {
                guards: vec![exclusion],
                conclusions: vec![Literal::new(
                    Linear::constant(0),
                    Relation::Equal,
                    Linear::constant(1),
                )],
            }],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Refuted)
        );
    }

    #[test]
    fn constant_and_compound_exclusions_count_expression_slots() {
        for compound in [false, true] {
            // A constant has one expression slot. A two-atom sum also has
            // its two definition inputs, so its total before members is 3.
            let slots = if compound { 3 } else { 1 };
            for (members, expected) in [
                (MAX_ATOMS - slots, Ok(Verdict::Open)),
                (MAX_ATOMS - slots + 1, Err(Capacity::Atoms)),
            ] {
                let mut world = World::default();
                let value = if compound {
                    world.opaque(None).plus(&world.opaque(None)).unwrap()
                } else {
                    Linear::constant(-1)
                };
                let exclusion = Literal::exclusion(
                    value.clone(),
                    (0..members as i128).collect::<Vec<_>>().into(),
                );
                let query = Query {
                    units: vec![
                        exclusion,
                        Literal::new(value, Relation::Equal, Linear::constant(-1)),
                    ],
                    ..Query::default()
                };
                assert_eq!(
                    judge(&mut world, &[], &[], &[], &[], query),
                    expected,
                    "compound={compound}, members={members}"
                );
            }
        }
    }

    #[test]
    fn distinct_sets_share_their_compound_expression_slot() {
        let mut world = World::default();
        let value = world.opaque(None).plus(&world.opaque(None)).unwrap();
        let first = Literal::exclusion(
            value.clone(),
            (0..(MAX_ATOMS - 4) as i128).collect::<Vec<_>>().into(),
        );
        let second = Literal::exclusion(value.clone(), vec![0].into());
        let query = Query {
            units: vec![
                first,
                second,
                Literal::new(value, Relation::Equal, Linear::constant(-1)),
            ],
            ..Query::default()
        };
        assert_eq!(
            judge(&mut world, &[], &[], &[], &[], query),
            Ok(Verdict::Open)
        );
    }

    #[test]
    fn exclusion_members_share_the_structural_atom_ceiling() {
        for (members, expected) in [
            (MAX_ATOMS - 1, Ok(Verdict::Open)),
            (MAX_ATOMS, Err(Capacity::Atoms)),
        ] {
            let mut world = World::default();
            let value = world.opaque(None);
            let values = (0..members as i128).collect::<Vec<_>>().into();
            let exclusion = Literal::exclusion(value.clone(), values);
            let query = Query {
                units: vec![
                    exclusion,
                    Literal::new(value, Relation::Equal, Linear::constant(-1)),
                ],
                ..Query::default()
            };
            assert_eq!(
                judge(&mut world, &[], &[], &[], &[], query),
                expected,
                "the expression atom plus each distinct member: at the ceiling and one past it"
            );
        }
    }

    #[test]
    fn an_offset_atom_exclusion_reuses_its_atom() {
        for (members, expected) in [
            (MAX_ATOMS - 1, Ok(Verdict::Open)),
            (MAX_ATOMS, Err(Capacity::Atoms)),
        ] {
            let mut world = World::default();
            let value = world.opaque(None);
            let offset = value.plus_constant(3).expect("small offset");
            let values = (0..members as i128).collect::<Vec<_>>().into();
            let exclusion = Literal::exclusion(offset, values);
            let query = Query {
                units: vec![
                    exclusion,
                    Literal::new(value, Relation::Equal, Linear::constant(-10)),
                ],
                ..Query::default()
            };
            assert_eq!(
                judge(&mut world, &[], &[], &[], &[], query),
                expected,
                "`i + 3` counts as the atom `i`, not as a further expression"
            );
        }
    }
}
