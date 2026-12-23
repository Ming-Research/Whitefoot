//! The parts of a joined value a join bounds [STATE-4]: the measures reached
//! from it outside a payload, a container's own among them where no binding
//! holds the container.
//!
//! They are found from the inputs: the paths some input's facts name below the
//! value it passes. A measure none of these reach has only its type's range in
//! every input, which records nothing.

use std::collections::{HashMap, HashSet};

use super::super::super::number::Num;
use super::super::super::state::facts::Fact;
use super::super::super::state::values::{Node, Path, Step, ValueId};
use super::super::super::state::{State, StateFailure};
use super::super::problem::{integer_range, range_of};
use super::{Inputs, Place, stated};
use crate::ir::{IrBlockId, IrRootId, IrValueId};
use crate::semantic::model::CheckedType;

/// Whether the path leads to a measure outside a payload.
fn is_part(path: &[Step]) -> bool {
    matches!(path.last(), Some(Step::Measure(_))) && !path.iter().any(|step| matches!(step, Step::Payload { .. }))
}

/// The order of the parts [STATE-4]: step by step, the fields as declared,
/// then a `Box`'s content, then the measures.
fn order(step: &Step) -> (u32, u32, u32) {
    match step {
        Step::Field(field) => (0, *field, 0),
        Step::Payload { variant, field } => (1, *variant, *field),
        Step::Deref => (2, 0, 0),
        Step::Measure(measure) => (3, *measure as u32, 0),
        _ => (4, 0, 0),
    }
}

/// What a value is a path below: a value, or the storage a content or an
/// entry root holds.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Base {
    Value(ValueId),
    Leaf(IrValueId),
    Header(IrValueId),
    Fresh(IrValueId),
    Entry(IrRootId),
}

/// The base of a value and its path below it, `None` for a value another
/// value's parts are not below: a join's, a write's, a construction's.
fn based(node: &Node, value: ValueId) -> Option<(Base, Path)> {
    Some(match node {
        Node::Sub { value, path } => (Base::Value(*value), path.clone()),
        Node::Leaf { content, path } => (Base::Leaf(*content), path.clone()),
        Node::Header { content, path } => (Base::Header(*content), path.clone()),
        Node::Fresh { content, path } => (Base::Fresh(*content), path.clone()),
        Node::Entry { root, path } => (Base::Entry(*root), path.clone()),
        Node::Opaque(_) | Node::Operation { .. } | Node::NamedConst(_) => (Base::Value(value), Vec::new()),
        _ => return None,
    })
}

/// What one input's facts name, arranged to find the parts of a value it
/// passes.
struct Read {
    values: HashSet<ValueId>,
    /// The values a comparison relates to another value.
    related: HashSet<ValueId>,
    /// The paths read below each base.
    below: HashMap<Base, Vec<Path>>,
    /// The joins' values and the writes' values named.
    joined: HashMap<IrBlockId, Vec<ValueId>>,
    written: Vec<ValueId>,
    /// The parts found below a value so far.
    known: HashMap<ValueId, Vec<Path>>,
}

impl Read {
    fn of(state: &State<'_>, facts: &[Fact]) -> Self {
        let mut read = Self {
            values: HashSet::new(),
            related: HashSet::new(),
            below: HashMap::new(),
            joined: HashMap::new(),
            written: Vec::new(),
            known: HashMap::new(),
        };
        for value in facts.iter().flat_map(Fact::values) {
            read.note(state, value);
        }
        for fact in facts {
            let body = match fact {
                Fact::When { fact, .. } => fact.as_ref(),
                other => other,
            };
            for (terms, _) in stated(body) {
                if terms.len() > 1 {
                    read.related.extend(terms.iter().map(|(value, _)| *value));
                }
            }
        }
        read
    }

    fn note(&mut self, state: &State<'_>, mut value: ValueId) {
        while self.values.insert(value) {
            match state.node(value) {
                Node::Offset { value: of, .. } => {
                    value = *of;
                    continue;
                }
                Node::Select { join, .. } => self.joined.entry(*join).or_default().push(value),
                Node::Cond { .. } => self.written.push(value),
                node => {
                    if let Some((base, path)) = based(node, value)
                        && !path.is_empty()
                        && path
                            .iter()
                            .all(|step| matches!(step, Step::Field(_) | Step::Deref | Step::Payload { .. } | Step::Measure(_)))
                    {
                        self.below.entry(base).or_default().push(path);
                    }
                }
            }
            break;
        }
    }

    /// The path below `whole` at which `part` is read, where the two are made
    /// alike. `failed` holds the pairs that gave none.
    fn path_to(state: &State<'_>, whole: ValueId, part: ValueId, failed: &mut HashSet<(ValueId, ValueId)>) -> Option<Path> {
        if !failed.insert((whole, part)) {
            return None;
        }
        match (state.node(whole), state.node(part)) {
            (Node::Select { join, arms }, Node::Select { join: other, arms: parts }) if join == other => {
                arms.iter().zip(parts).find_map(|(whole, part)| Self::path_to(state, *whole, *part, failed))
            }
            (
                Node::Cond { conditions, then, otherwise },
                Node::Cond { conditions: others, then: held, otherwise: kept },
            ) if conditions == others => Self::path_to(state, *then, *held, failed)
                .or_else(|| Self::path_to(state, *otherwise, *kept, failed)),
            (whole_node, part_node) => {
                let (base, prefix) = based(whole_node, whole)?;
                let (other, path) = based(part_node, part)?;
                (base == other && path.len() > prefix.len() && path.starts_with(&prefix)).then(|| path[prefix.len()..].to_vec())
            }
        }
    }

    /// The paths of the parts below `value` that this input's facts name or
    /// that how the value was made gives values to.
    fn parts(&mut self, state: &State<'_>, value: ValueId) -> Vec<Path> {
        if let Some(known) = self.known.get(&value) {
            return known.clone();
        }
        let mut out: Vec<Path> = Vec::new();
        let mut add = |path: Path| {
            if !out.contains(&path) {
                out.push(path);
            }
        };
        let mut failed = HashSet::new();
        match state.node(value).clone() {
            Node::Select { join, arms } => {
                for part in self.joined.get(&join).into_iter().flatten() {
                    Self::path_to(state, value, *part, &mut failed).into_iter().for_each(&mut add);
                }
                for arm in arms {
                    self.parts(state, arm).into_iter().for_each(&mut add);
                }
            }
            Node::Cond { then, otherwise, .. } => {
                for part in &self.written {
                    Self::path_to(state, value, *part, &mut failed).into_iter().for_each(&mut add);
                }
                for arm in [then, otherwise] {
                    self.parts(state, arm).into_iter().for_each(&mut add);
                }
            }
            Node::Construct { variant, fields, .. } => {
                for (ordinal, field) in (0_u32..).zip(fields) {
                    let step = match variant {
                        Some(variant) => Step::Payload { variant, field: ordinal },
                        None => Step::Field(ordinal),
                    };
                    for below in self.parts(state, field) {
                        let mut path = vec![step];
                        path.extend(below);
                        add(path);
                    }
                }
            }
            node => {
                if let Some((base, prefix)) = based(&node, value) {
                    for path in self.below.get(&base).into_iter().flatten() {
                        if path.len() > prefix.len() && path.starts_with(&prefix) {
                            add(path[prefix.len()..].to_vec());
                        }
                    }
                }
            }
        }
        self.known.insert(value, out.clone());
        out
    }

    /// Whether only its type bounds the integer `value` here.
    fn misses(&self, state: &State<'_>, value: ValueId, range: &(Num, Num)) -> bool {
        let unknown = match state.node(value) {
            Node::Sub { value, .. } => !matches!(state.node(*value), Node::Operation { .. } | Node::NamedConst(_)),
            Node::Opaque(_) | Node::Fresh { .. } | Node::Header { .. } | Node::Leaf { .. } | Node::Entry { .. } => true,
            _ => false,
        };
        unknown && !self.values.contains(&value) && range_of(state, value).is_none_or(|known| known == *range)
    }
}

/// Adds the parts of each value of `joined`, given with its value at the fork
/// where it has one, to `places`.
pub(super) fn places(
    state: &mut State<'_>,
    inputs: &Inputs<'_>,
    joined: &[(ValueId, Option<ValueId>)],
    places: &mut Vec<Place>,
) -> Result<(), StateFailure> {
    let mut reads: Vec<Read> = Vec::new();
    let mut seen = HashSet::new();
    for (root, x0) in joined {
        let Node::Select { join: selected, arms } = state.node(*root).clone() else {
            continue;
        };
        if selected != inputs.join || !seen.insert(*root) {
            continue;
        }
        let ty = state.type_of(*root).or_else(|| arms.iter().find_map(|arm| state.type_of(*arm)));
        if matches!(ty, None | Some(CheckedType::Unit | CheckedType::Bool | CheckedType::Integer(_) | CheckedType::Float(_))) {
            continue;
        }
        if reads.is_empty() {
            reads = inputs.facts.iter().map(|facts| Read::of(state, facts)).collect();
        }
        let mut paths: Vec<Path> = Vec::new();
        for arm in inputs.remaining {
            for path in reads[*arm].parts(state, arms[*arm]) {
                if is_part(&path) && !paths.contains(&path) {
                    paths.push(path);
                }
            }
        }
        paths.sort_by_key(|path| path.iter().map(order).collect::<Vec<_>>());
        for path in paths {
            let value = state.sub(*root, path.clone())?;
            let Node::Select { join: selected, arms: passed } = state.node(value).clone() else {
                continue;
            };
            let ty = state.type_of(value).or_else(|| passed.iter().find_map(|arm| state.type_of(*arm)));
            let Some(CheckedType::Integer(ty)) = ty else {
                continue;
            };
            if selected != inputs.join {
                continue;
            }
            if places.iter().any(|place| place.value == value) {
                continue;
            }
            let considered = inputs.remaining;
            if considered.iter().all(|arm| passed[*arm] == passed[considered[0]]) {
                continue;
            }
            // An input in which only its type bounds the part has the ends of
            // that range as the suprema of v and -v, so these record nothing.
            // A form that names another value too comes from an input that
            // relates the part to it, and is wanted wherever one does.
            let range = integer_range(ty);
            if considered.iter().any(|arm| reads[*arm].misses(state, passed[*arm], &range))
                && !considered.iter().any(|arm| reads[*arm].related.contains(&passed[*arm]))
            {
                continue;
            }
            let x0 = match x0 {
                Some(x0) => Some(state.sub(*x0, path)?),
                None => None,
            };
            places.push(Place {
                value,
                arms: passed,
                x0,
                truth: false,
                range: Some(range),
            });
        }
    }
    Ok(())
}
