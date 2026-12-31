//! The integers and measures a type has where a part of a joined value may be
//! [STATE-4]: along struct fields, `Box` contents and at most one enum's
//! payload, in their order, and which of them a join bounds.
//!
//! A join bounds the first [`PARTS`] of them in each joined value's type. A
//! type of `n` nested declarations may have `2^n`, so none is counted alone:
//! how many are below a type is kept once for each type, and the place of one
//! is the sum of the counts beside its path.

use std::collections::HashMap;

use super::graph::Def;
use super::types::Types;
use super::values::{Path, Step, ValueId};
use super::{State, StateFailure};
use crate::ir::IrBlockId;
use crate::semantic::model::{
    CheckedMeasure, CheckedNominalKind, CheckedType, MeasureCell, NominalId,
};

/// How many of the integers and measures of a joined value's type a join
/// bounds [STATE-4].
pub(crate) const PARTS: usize = 512;

/// Every measure; a type has those its Measures cell gives [TYPE-12].
pub(crate) const MEASURES: [CheckedMeasure; 5] = [
    CheckedMeasure::Length,
    CheckedMeasure::Capacity,
    CheckedMeasure::Head,
    CheckedMeasure::Pages,
    CheckedMeasure::Bytes,
];

/// The steps to the parts one step below a value of `ty`, in the order of the
/// parts [STATE-4]: a struct's fields or, where no payload is `entered` yet,
/// each variant's fields, as declared, then a `Box`'s content, then the
/// measures the type has.
pub(crate) fn steps_below(types: Types<'_>, ty: CheckedType, entered: bool) -> Vec<Step> {
    let mut steps = Vec::new();
    match types.nominal(ty) {
        Some(CheckedNominalKind::Struct { fields }) => {
            steps.extend((0_u32..).zip(fields).map(|(field, _)| Step::Field(field)));
        }
        Some(CheckedNominalKind::Enum { variants }) if !entered => {
            for variant in variants {
                let fields = (0_u32..).zip(&variant.fields);
                steps.extend(fields.map(|(field, _)| Step::Payload {
                    variant: variant.tag,
                    field,
                }));
            }
        }
        Some(CheckedNominalKind::Box { .. }) => steps.push(Step::Deref),
        _ => {}
    }
    if let Some(measured) = ty.measured() {
        steps.extend(
            MEASURES
                .into_iter()
                .filter(|measure| measure.cell(measured) != MeasureCell::Absent)
                .map(Step::Measure),
        );
    }
    steps
}

/// The type one of [`steps_below`]'s steps, no measure, leads to.
pub(crate) fn type_below(types: Types<'_>, ty: CheckedType, step: &Step) -> Option<CheckedType> {
    match (types.nominal(ty)?, step) {
        (CheckedNominalKind::Struct { fields }, Step::Field(field)) => {
            Some(fields.get(*field as usize)?.ty)
        }
        (CheckedNominalKind::Enum { variants }, Step::Payload { variant, field }) => {
            let held = variants.iter().find(|held| held.tag == *variant)?;
            Some(held.fields.get(*field as usize)?.ty)
        }
        (CheckedNominalKind::Box { content, .. }, Step::Deref) => Some(content.read()),
        _ => None,
    }
}

/// How many integers and measures are below each type asked for, a payload
/// entered above it or not, up to the ceiling.
#[derive(Clone)]
pub(crate) struct PartCounts {
    ceiling: usize,
    counts: HashMap<(NominalId, bool), usize>,
    /// The types whose count is under way. A type inside itself with no
    /// payload between has no value, and none is counted there.
    under: Vec<(NominalId, bool)>,
    /// How many types were counted or listed.
    #[cfg(test)]
    pub(crate) visited: usize,
}

impl PartCounts {
    pub(crate) fn new(ceiling: usize) -> Self {
        Self {
            ceiling,
            counts: HashMap::new(),
            under: Vec::new(),
            #[cfg(test)]
            visited: 0,
        }
    }

    /// How many are below `ty`, or `ty` itself, an integer, is.
    fn count(&mut self, types: Types<'_>, ty: CheckedType, entered: bool) -> usize {
        #[cfg(test)]
        {
            self.visited += 1;
        }
        let key = match ty {
            CheckedType::Integer(_) => return 1,
            CheckedType::Nominal(nominal) => (nominal, entered),
            _ => return steps_below(types, ty, entered).len(),
        };
        if let Some(count) = self.counts.get(&key) {
            return *count;
        }
        if self.under.contains(&key) {
            return 0;
        }
        self.under.push(key);
        let mut count = 0;
        for step in steps_below(types, ty, entered) {
            count = self
                .ceiling
                .min(count + self.count_at(types, ty, &step, entered));
        }
        self.under.pop();
        self.counts.insert(key, count);
        count
    }

    /// How many are at or below `step`, one of `ty`'s.
    fn count_at(&mut self, types: Types<'_>, ty: CheckedType, step: &Step, entered: bool) -> usize {
        match step {
            Step::Measure(_) => 1,
            _ => type_below(types, ty, step).map_or(0, |below| {
                self.count(
                    types,
                    below,
                    entered || matches!(step, Step::Payload { .. }),
                )
            }),
        }
    }

    /// The steps below a value of `ty` that lead to an integer or a measure
    /// a join bounds, each with the place of the first at or below it, where
    /// `first` is that of the first below the value.
    pub(crate) fn within(
        &mut self,
        types: Types<'_>,
        ty: CheckedType,
        entered: bool,
        first: usize,
    ) -> Vec<(Step, usize)> {
        #[cfg(test)]
        {
            self.visited += 1;
        }
        let mut place = first;
        let mut within = Vec::new();
        for step in steps_below(types, ty, entered) {
            if place >= self.ceiling {
                break;
            }
            let count = self.count_at(types, ty, &step, entered);
            if count > 0 {
                within.push((step, place));
            }
            place += count;
        }
        within
    }

    /// How many integers and measures of `ty` come before what `path` leads
    /// to, and whether a payload is entered above or on it; `None` where the
    /// path is none a part has.
    fn before(
        &mut self,
        types: Types<'_>,
        ty: CheckedType,
        path: &[Step],
        mut entered: bool,
    ) -> Option<(usize, bool)> {
        let mut at = Some(ty);
        let mut place = 0_usize;
        for step in path {
            let ty = at?;
            let steps = steps_below(types, ty, entered);
            let position = steps.iter().position(|other| other == step)?;
            for before in &steps[..position] {
                place = place.saturating_add(self.count_at(types, ty, before, entered));
            }
            entered |= matches!(step, Step::Payload { .. });
            at = type_below(types, ty, step);
        }
        Some((place, entered))
    }

    /// Whether a join bounds what `path` leads to below a joined value of
    /// `ty`.
    pub(crate) fn bounds(&mut self, types: Types<'_>, ty: CheckedType, path: &[Step]) -> bool {
        self.before(types, ty, path, false)
            .is_some_and(|(place, _)| place < self.ceiling)
    }
}

/// Where a value is in a joined value: the integers and measures before it in
/// the joined value's type, whether a payload is entered above it, that type
/// and the path from it.
#[derive(Clone)]
struct Within {
    place: usize,
    entered: bool,
    ty: CheckedType,
    path: Path,
}

impl State<'_> {
    /// The path of the joined integer or measure `value` in the value its
    /// join joins, as the source writes one, where it comes after those a
    /// join bounds [STATE-4]; `None` for any other value. The path is found
    /// from what the state kept as it formed the value, since a type may have
    /// exponentially many.
    pub(crate) fn past_bounded_parts(
        &mut self,
        value: ValueId,
    ) -> Result<Option<String>, StateFailure> {
        let Some(join) = self.join_of(value) else {
            return Ok(None);
        };
        if !matches!(self.type_of(value), Some(CheckedType::Integer(_))) {
            return Ok(None);
        }
        let mut wholes = Vec::new();
        let references = self.parameter_references(join)?;
        for (whole, reference) in self.parameter_values(join)?.into_iter().zip(references) {
            if reference.is_none() {
                wholes.push(whole);
            }
        }
        let found = self.within_joined(value, join, &wholes, &mut HashMap::new())?;
        Ok(found
            .filter(|within| within.place >= self.part_counts.ceiling)
            .map(|within| self.path_text(within.ty, &within.path)))
    }

    /// Where `value` is in a value the join at `join` joins: `wholes`, those
    /// passed along its edges, or a root's content there; at the least place
    /// where it is in several.
    fn within_joined(
        &mut self,
        value: ValueId,
        join: IrBlockId,
        wholes: &[ValueId],
        known: &mut HashMap<ValueId, Option<Within>>,
    ) -> Result<Option<Within>, StateFailure> {
        if let Some(found) = known.get(&value) {
            return Ok(found.clone());
        }
        known.insert(value, None);
        let types = self.types();
        let mut found: Vec<Within> = Vec::new();
        if wholes.contains(&value)
            && let Some(ty) = self.type_of(value)
        {
            found.push(Within {
                place: 0,
                entered: false,
                ty,
                path: Vec::new(),
            });
        }
        let contents = self
            .leaves
            .iter()
            .filter(|(_, held)| **held == value)
            .filter(|((content, _), _)| {
                matches!(
                    self.graph.defs.get(content.index()).copied().flatten(),
                    Some(Def::Parameter { block, .. }) if block == join.index()
                )
            })
            .map(|((content, path), _)| (*content, path.clone()))
            .collect::<Vec<_>>();
        for (content, path) in contents {
            let Some(root) = self.graph.content_roots.get(&content).copied() else {
                continue;
            };
            let Some(ty) = self.root_named(root)?.and_then(super::types::Named::ty) else {
                continue;
            };
            if let Some((place, entered)) = self.part_counts.before(types, ty, &path, false) {
                found.push(Within {
                    place,
                    entered,
                    ty,
                    path,
                });
            }
        }
        let above = self
            .below_joins
            .iter()
            .filter(|((above, _), below)| **below == value && *above != value)
            .map(|((above, path), _)| (*above, path.clone()))
            .collect::<Vec<_>>();
        for (above, path) in above {
            let Some(whole) = self.within_joined(above, join, wholes, known)? else {
                continue;
            };
            let Some(ty) = self.type_of(above) else {
                continue;
            };
            if let Some((before, entered)) =
                self.part_counts.before(types, ty, &path, whole.entered)
            {
                let mut full = whole.path;
                full.extend(path);
                found.push(Within {
                    place: whole.place.saturating_add(before),
                    entered,
                    ty: whole.ty,
                    path: full,
                });
            }
        }
        let first = found
            .into_iter()
            .min_by_key(|within| (within.place, self.path_text(within.ty, &within.path)));
        known.insert(value, first.clone());
        Ok(first)
    }

    /// `path` below a value of `ty`, each step as a read writes it: a field,
    /// a content's `inner` or a measure, and a payload's field after its
    /// variant.
    pub(super) fn path_text(&self, ty: CheckedType, path: &[Step]) -> String {
        let types = self.types();
        let mut at = Some(ty);
        let mut text = String::new();
        for step in path {
            let named = match (at.and_then(|ty| types.nominal(ty)), step) {
                (Some(CheckedNominalKind::Struct { fields }), Step::Field(field)) => {
                    fields.get(*field as usize).map(|field| field.name.clone())
                }
                (Some(CheckedNominalKind::Enum { variants }), Step::Payload { variant, field }) => {
                    variants
                        .iter()
                        .find(|held| held.tag == *variant)
                        .and_then(|held| {
                            Some(format!(
                                "{}.{}",
                                held.name,
                                held.fields.get(*field as usize)?.name
                            ))
                        })
                }
                (_, Step::Deref) => Some("inner".to_owned()),
                (_, Step::Measure(measure)) => Some(measure.spelling().to_owned()),
                _ => None,
            };
            text.push('.');
            text.push_str(named.as_deref().unwrap_or("_"));
            at = at.and_then(|ty| type_below(types, ty, step));
        }
        text
    }
}

#[cfg(test)]
mod tests {
    use super::{PARTS, PartCounts};
    use crate::semantic::kernel::state::Types;
    use crate::semantic::kernel::state::types::Named;
    use crate::semantic::kernel::state::values::Step;
    use crate::semantic::model::{
        CheckedField, CheckedNominal, CheckedNominalKind, CheckedType, IntegerType, NominalId,
    };

    /// `depth` struct declarations, the first of two integers and each other
    /// of two of the one before.
    fn nested(depth: u32) -> Vec<CheckedNominal> {
        (0..depth)
            .map(|level| {
                let ty = match level.checked_sub(1) {
                    Some(below) => CheckedType::Nominal(NominalId(below)),
                    None => CheckedType::Integer(IntegerType::U64),
                };
                let field = |name: &str| CheckedField {
                    name: name.to_owned(),
                    ty,
                    readonly: false,
                };
                CheckedNominal {
                    id: NominalId(level),
                    name: format!("Level{level}"),
                    kind: CheckedNominalKind::Struct {
                        fields: vec![field("left"), field("right")],
                    },
                    linear: false,
                    nocopy: false,
                    result_list: false,
                }
            })
            .collect()
    }

    /// [STATE-4, decision `checking-work-never-grows-exponentially`] finding
    /// the parts within the ceiling visits types and paths that grow at most
    /// five-fold from 20 nested declarations to 40, which have `2^20` and
    /// `2^40` integers; and exactly the first 512 are within it, each at its
    /// place.
    #[test]
    fn finding_the_bounded_parts_grows_at_most_five_fold_when_the_declarations_double() {
        let visited = [20, 40].map(|depth: u32| {
            let nominals = nested(depth);
            let types = Types {
                nominals: &nominals,
                elements: &[],
                derived_consts: &[],
                constants: &[],
            };
            let top = CheckedType::Nominal(NominalId(depth - 1));
            let mut counts = PartCounts::new(PARTS);
            let mut pending = vec![(top, 0, Vec::new())];
            let mut places = Vec::new();
            let mut paths = 0;
            while let Some((ty, first, path)) = pending.pop() {
                paths += 1;
                if ty == CheckedType::Integer(IntegerType::U64) {
                    assert!(counts.bounds(types, top, &path));
                    places.push(first);
                    continue;
                }
                for (step, place) in counts.within(types, ty, false, first).into_iter().rev() {
                    let below = types
                        .step(Named::Value(ty), &step, |_| None)
                        .expect("a field");
                    let mut path: Vec<Step> = path.clone();
                    path.push(step);
                    pending.push((below.ty().expect("a value"), place, path));
                }
            }
            assert_eq!(places, (0..PARTS).collect::<Vec<_>>());
            // The first integer past them: right below nine fields before it.
            let levels = usize::try_from(depth).expect("a depth");
            let mut past = vec![Step::Field(0); levels];
            past[levels - 10] = Step::Field(1);
            assert!(!counts.bounds(types, top, &past));
            paths + counts.visited
        });
        assert!(
            visited[1] <= 5 * visited[0],
            "types and paths visited: {visited:?}"
        );
    }
}
