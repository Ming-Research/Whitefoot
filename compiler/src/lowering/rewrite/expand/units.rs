//! [SHARE-3] the locks a statement takes for the parts of its object's state
//! where maps are ordinary values: one for each map the state holds at a path
//! of struct fields, and one, the object's own, for the rest. They are taken
//! in field order, so no two statements take two of them in opposite orders.

use std::collections::BTreeSet;

use crate::lowering::builder::{Below, Root, field_maps};
use crate::semantic::{
    BindingId, CheckedPlaceRoot, CheckedPlaces, CheckedResolvedStep, CheckedStateParts,
    CheckedTarget, FunctionId,
};
use crate::{IrNominal, IrNominalKind, IrType};

/// The locks of one statement, of which it takes only those it reaches.
pub(super) struct Units {
    binding: BindingId,
    maps: Vec<Vec<u32>>,
    /// The path of the first part of the state, in field order, that no map
    /// covers: the place of the object's own lock in the order.
    rest: Option<Vec<u32>>,
    /// In the order they are taken.
    pub(super) taken: Vec<Unit>,
}

/// One lock a statement takes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Unit {
    /// The map, by its place among the state's; `None` for the rest.
    pub(super) map: Option<u32>,
    /// The key of the one entry of the map every reach names.
    pub(super) key: Option<BindingId>,
    pub(super) written: bool,
    /// Whether a write may change the variant of the part, a map's entry
    /// included, and so add a key.
    pub(super) inserts: bool,
    pub(super) guard: bool,
    pub(super) body: bool,
}

/// What a statement does with one part of its state.
#[derive(Clone, Default)]
struct Use {
    guard: bool,
    body: bool,
    /// Reached otherwise than through one stable key.
    whole: bool,
    key: Option<BindingId>,
    written: bool,
    inserts: bool,
}

/// What decides a statement's locks beside its target.
pub(super) struct Reaches<'r> {
    pub(super) guard: &'r [Root],
    pub(super) body: &'r [Root],
    /// Whether every map reached is held whole, as when a loop of the block
    /// runs in functions of its own, which know no entry lock.
    pub(super) whole: bool,
    /// The maps some reference may name for writing as it names a written
    /// one, by their place: each is held as written.
    pub(super) written_with: &'r [u32],
    /// Whether a function only releases the spare storage of the map it is
    /// given, which no lock guards.
    pub(super) reserve: &'r dyn Fn(FunctionId) -> bool,
}

impl Units {
    pub(super) fn of(
        nominals: &[IrNominal],
        state: IrType,
        target: &CheckedTarget,
        parts: &CheckedStateParts,
        reaches: &Reaches<'_>,
    ) -> Self {
        let mut units = Self {
            binding: target.binding,
            maps: field_maps(nominals, state),
            rest: rest(nominals, state),
            taken: Vec::new(),
        };
        if units.maps.is_empty() {
            units.rest = Some(Vec::new());
        }
        let everything = reaches.whole || parts.invariants || target.rebound.is_some();
        let count = units.maps.len();
        let mut uses = vec![Use::default(); count + 1];
        for (roots, in_guard) in [(reaches.guard, true), (reaches.body, false)] {
            for root in roots.iter().filter(|root| root.binding == target.binding) {
                if !in_guard
                    && matches!(root.below, Below::Argument(function) if (reaches.reserve)(function))
                    && units.maps.contains(&root.fields)
                {
                    continue;
                }
                for part in units.parts(root) {
                    let used = &mut uses[part];
                    if in_guard {
                        used.guard = true;
                    } else {
                        used.body = true;
                    }
                    let key = match root.below {
                        Below::Subscript(Some(key)) if parts.keys.contains(&key) => Some(key),
                        _ => None,
                    };
                    match (key, used.key) {
                        (Some(key), None) => used.key = Some(key),
                        (Some(key), Some(known)) if key == known => {}
                        _ => used.whole = true,
                    }
                }
            }
        }
        for write in &parts.writes {
            let below = if write.whole {
                Below::Whole
            } else {
                Below::Part
            };
            for part in units.parts(&Root {
                binding: target.binding,
                fields: write.fields.clone(),
                below,
            }) {
                let used = &mut uses[part];
                used.written = true;
                used.inserts |= !write.inside_payload;
                // A write that covers the map names more than an entry, and
                // one no reach names is made where no key is known.
                used.whole |= write.whole || !(used.guard || used.body);
            }
        }
        for map in reaches.written_with {
            if let Some(used) = uses.get_mut(*map as usize) {
                used.written = true;
                used.inserts = true;
            }
        }
        let mut taken = uses
            .into_iter()
            .enumerate()
            .filter(|(part, used)| {
                used.guard
                    || used.body
                    || used.written
                    || (parts.invariants && (*part < count || units.rest.is_some()))
            })
            .collect::<Vec<_>>();
        taken.sort_by(|(left, _), (right, _)| units.path(*left).cmp(&units.path(*right)));
        units.taken = taken
            .into_iter()
            .map(|(part, used)| Unit {
                map: (part < count).then(|| u32::try_from(part).unwrap_or(u32::MAX)),
                key: used
                    .key
                    .filter(|_| part < count && !used.whole && !everything),
                written: used.written,
                inserts: used.inserts,
                guard: used.guard,
                body: used.body,
            })
            .collect();
        units
    }

    /// The path that places the part numbered `part` in the order.
    fn path(&self, part: usize) -> Option<&Vec<u32>> {
        self.maps.get(part).or(self.rest.as_ref())
    }

    /// The parts `root` reaches: each map by its place among the state's,
    /// and the rest by their count.
    fn parts(&self, root: &Root) -> Vec<usize> {
        if let Some(map) = self.maps.iter().position(|map| *map == root.fields) {
            return vec![map];
        }
        let mut parts = Vec::new();
        if matches!(root.below, Below::Whole | Below::Argument(_)) {
            parts.extend(
                self.maps
                    .iter()
                    .enumerate()
                    .filter(|(_, map)| map.starts_with(&root.fields))
                    .map(|(map, _)| map),
            );
        }
        if self.rest.is_some() {
            parts.push(self.maps.len());
        }
        parts
    }

    /// The locks `roots` reach, by their place in the order.
    pub(super) fn reached<'r>(&'r self, roots: &'r [Root]) -> impl Iterator<Item = usize> + 'r {
        roots
            .iter()
            .filter(|root| root.binding == self.binding)
            .flat_map(|root| self.parts(root))
            .filter_map(|part| {
                let map = (part < self.maps.len()).then_some(part);
                self.taken
                    .iter()
                    .position(|unit| unit.map.map(|map| map as usize) == map)
            })
    }

    /// The place among the state's maps of the one that `fields`, a place's
    /// leading struct fields, select whole.
    pub(super) fn map(&self, fields: &[u32]) -> Option<u32> {
        self.maps
            .iter()
            .position(|map| map.as_slice() == fields)
            .and_then(|map| u32::try_from(map).ok())
    }

    /// The maps of the state `places` may name an entry of, and whether they
    /// may name something else. An entry of a map inside an entry is in a map
    /// no other statement reaches at the same time, so it is something else.
    pub(super) fn entries_named(&self, places: &CheckedPlaces) -> (BTreeSet<u32>, bool) {
        /// Where a path stands in the state: at the first `fields` fields of
        /// the first map whose path starts with them, at an entry of a map,
        /// or elsewhere.
        #[derive(Clone, Copy, Eq, Hash, PartialEq)]
        enum At {
            Fields { map: usize, fields: usize },
            Entry(u32),
            Elsewhere,
        }
        let state = CheckedPlaceRoot::Binding(self.binding);
        let reached = places.endings(
            &|root| {
                if root == state && !self.maps.is_empty() {
                    At::Fields { map: 0, fields: 0 }
                } else {
                    At::Elsewhere
                }
            },
            &|above, step| {
                let At::Fields { map, fields } = above else {
                    return At::Elsewhere;
                };
                let passed = &self.maps[map][..fields];
                if let CheckedResolvedStep::Field(field) = step {
                    let next = |path: &Vec<u32>| {
                        path.starts_with(passed) && path.get(fields) == Some(&field)
                    };
                    let map = self.maps.iter().position(next);
                    map.map_or(At::Elsewhere, |map| At::Fields {
                        map,
                        fields: fields + 1,
                    })
                } else {
                    self.map(passed).map_or(At::Elsewhere, At::Entry)
                }
            },
        );
        let maps = reached.iter().filter_map(|at| match at {
            At::Entry(map) => Some(*map),
            At::Fields { .. } | At::Elsewhere => None,
        });
        (
            maps.collect(),
            reached.iter().any(|at| !matches!(at, At::Entry(_))),
        )
    }

    /// The lock of the map `map`, if the statement takes it.
    pub(super) fn of_map(&self, map: u32) -> Option<&Unit> {
        self.taken.iter().find(|unit| unit.map == Some(map))
    }
}

/// The path of the first part of `ty`, in field order, that no map at a path
/// of struct fields covers.
fn rest(nominals: &[IrNominal], ty: IrType) -> Option<Vec<u32>> {
    if field_maps(nominals, ty) == [Vec::new()] {
        return None;
    }
    if let IrType::Nominal(nominal) = ty
        && let Some(IrNominalKind::Struct { fields }) =
            nominals.get(nominal.index()).map(|nominal| &nominal.kind)
    {
        return (0_u32..).zip(fields).find_map(|(field, record)| {
            let mut path = rest(nominals, record.ty)?;
            path.insert(0, field);
            Some(path)
        });
    }
    Some(Vec::new())
}
