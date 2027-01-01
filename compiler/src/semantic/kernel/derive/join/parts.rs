//! The parts of a joined value a join bounds, and their forms relative to
//! other values [STATE-4].
//!
//! A part is an integer or a measure reached from a joined value through
//! struct fields, `Box` contents and at most one enum's payload. A payload's
//! part has a holder, the enum value and the variant that has it: its bounds
//! are over the inputs whose holder may be of that variant, and hold where the
//! joined holder is.
//!
//! The parts of a joined value are found by a walk down its type that enters
//! only what can hold a bounded part: where every input the part is over says
//! something of a value below the one it passes, or one relates such a value
//! to another, or some input's facts read a measure below. An input says
//! something of a value its facts name, a constant and the parts of these. Any
//! other part has only its type's range in some input, which records nothing.
//! The walk enters each joined value once and nothing past the parts of the
//! value's type that a join bounds (the state's `type_parts`), so its work
//! grows with what the facts name and the steps to it, and not with the paths
//! a type has.

use std::collections::{HashMap, HashSet};

use super::super::super::number::Num;
use super::super::super::sources::branches;
use super::super::super::state::fact_chain::FactChain;
use super::super::super::state::facts::{Fact, Selected};
use super::super::super::state::type_parts::{MEASURES, steps_below, type_below};
use super::super::super::state::values::{Node, Path, Reading, Step, Taken, Unread, ValueId};
use super::super::super::state::{Point, State, StateFailure};
use super::super::problem::{integer_range, range_of};
use super::{Affine, AtFork, Fork, Inputs, Place, stated};
use crate::ir::{IrBlockId, IrRootId, IrValueId};
use crate::semantic::model::{CheckedType, MeasureCell, NominalId};

/// A joined enum value and one variant of it: the value each input passes,
/// and the remaining inputs whose value may be of the variant.
pub(super) struct Holder {
    whole: ValueId,
    variant: u32,
    arms: Vec<ValueId>,
    pub(super) remaining: Vec<usize>,
}

impl Holder {
    /// `fact` under the condition that the joined value is of the variant.
    pub(super) fn guard(&self, fact: Fact) -> Fact {
        Fact::When {
            guard: Box::new(self.selection(self.whole)),
            fact: Box::new(fact),
        }
    }

    fn selection(&self, value: ValueId) -> Fact {
        Fact::Selection {
            value,
            selected: Selected::Tag(self.variant),
        }
    }

    /// What each input states of the value it passes where that value is of
    /// the variant: a routed postcondition [CALL-6], a checked row's `Ok`
    /// result [OP-17] and a bound an earlier join recorded. An input whose
    /// value cannot be of the variant states nothing.
    pub(super) fn stated(&self, inputs: &[FactChain]) -> Vec<Vec<Fact>> {
        let mut out = vec![Vec::new(); self.arms.len()];
        for arm in &self.remaining {
            let selection = self.selection(self.arms[*arm]);
            out[*arm].extend(inputs[*arm].iter().filter_map(|fact| match fact {
                Fact::When { guard, fact } if **guard == selection => Some((**fact).clone()),
                _ => None,
            }));
        }
        out
    }
}

/// Whether a value an input with `facts` passes may be of `variant`: not one
/// built as another variant, one a fact selects as another, nor a join's value
/// made only of such. A value read back is the written one.
fn may_be(
    state: &mut State<'_>,
    facts: &FactChain,
    value: ValueId,
    variant: u32,
) -> Result<bool, StateFailure> {
    let another = facts
        .iter()
        .filter_map(|fact| match fact {
            Fact::Selection {
                value,
                selected: Selected::Tag(tag),
            } if *tag != variant => Some(*value),
            _ => None,
        })
        .collect::<HashSet<_>>();
    let mut seen = HashSet::new();
    let mut below = vec![value];
    while let Some(value) = below.pop() {
        if another.contains(&value) || !seen.insert(value) {
            continue;
        }
        if let Some((_, arms)) = state.joined_inputs(value)? {
            below.extend(arms);
            continue;
        }
        match state.node(value) {
            Node::ReadBack { written, .. } => below.push(*written),
            Node::Construct {
                variant: Some(built),
                ..
            } if *built != variant => {}
            _ => return Ok(true),
        }
    }
    Ok(false)
}

/// Whether the path below a value leads to a part [STATE-4], a payload
/// `entered` above the value or not: through at most one payload, and below
/// no subscript.
fn is_part(path: &[Step], entered: bool) -> bool {
    let below = |step: &Step| {
        matches!(
            step,
            Step::Field(_) | Step::Deref | Step::Payload { .. } | Step::Measure(_)
        )
    };
    let payloads = path
        .iter()
        .filter(|step| matches!(step, Step::Payload { .. }))
        .count();
    path.iter().all(below) && payloads + usize::from(entered) <= 1
}

/// The order of steps that [STATE-4] compares paths by: a struct's or a
/// variant's fields as declared, a `Box`'s content, a subscript, the measures.
/// Subscripts are not told apart.
pub(super) fn order(step: &Step) -> (u32, u32, u32) {
    match step {
        Step::Field(field) => (0, *field, 0),
        Step::Payload { variant, field } => (1, *variant, *field),
        Step::Deref => (2, 0, 0),
        Step::Measure(measure) => (4, *measure as u32, 0),
        _ => (3, 0, 0),
    }
}

/// What a value is a path below: a value, the storage a content or an entry
/// root holds, or the place a reference names.
#[derive(Clone, Eq, Hash, PartialEq)]
enum Base {
    Value(ValueId),
    Leaf(IrValueId),
    Header(IrValueId),
    Fresh(IrValueId),
    Entry(IrRootId),
    /// The place a reference names, as reads through it find it.
    Read(ValueId),
    /// An element a storage row takes from a window over the atoms' ceiling.
    Element(Box<(Reading, Taken)>),
}

/// The base of a value and its path below it, `None` for a value another
/// value's parts are not below: a join's, a write's, a construction's.
fn based(node: &Node, value: ValueId) -> Option<(Base, Path)> {
    Some(match node {
        Node::Sub { value, path } | Node::OverCeiling(Unread::Below { value, path }) => {
            (Base::Value(*value), path.clone())
        }
        Node::Leaf { content, path } => (Base::Leaf(*content), path.clone()),
        Node::Header { content, path } => (Base::Header(*content), path.clone()),
        Node::Fresh { content, path } => (Base::Fresh(*content), path.clone()),
        Node::Entry { root, path } => (Base::Entry(*root), path.clone()),
        Node::ReadBack { read, .. } | Node::OverCeiling(Unread::Place(read)) => {
            (Base::Read(read.reference), read.path.clone())
        }
        Node::OverCeiling(Unread::Leaf { content, path }) => (Base::Leaf(*content), path.clone()),
        Node::OverCeiling(Unread::Element {
            window,
            taken,
            below,
        }) => (
            Base::Element(Box::new((window.clone(), *taken))),
            below.clone(),
        ),
        Node::Opaque(_) | Node::Operation { .. } | Node::Product(_) | Node::NamedConst(_) => {
            (Base::Value(value), Vec::new())
        }
        _ => return None,
    })
}

/// The values `facts` name, and the terms of a sum among them, such as the
/// length a storage row's last slot is one below.
pub(super) fn named_by<'a>(
    state: &State<'_>,
    facts: impl IntoIterator<Item = &'a Fact>,
) -> HashSet<ValueId> {
    let mut named = HashSet::new();
    let mut pending = facts.into_iter().flat_map(Fact::values).collect::<Vec<_>>();
    while let Some(value) = pending.pop() {
        if named.insert(value)
            && let Node::Sum { terms, .. } = state.node(value)
        {
            pending.extend(terms.iter().map(|(value, _)| *value));
        }
    }
    named
}

/// Whether inputs whose facts name `named` read one of the measures
/// `pending`: a fact names it, or a value it is computed from by a sum, a
/// write's condition or a join.
pub(super) fn reads_measure(
    state: &mut State<'_>,
    named: &HashSet<ValueId>,
    mut pending: Vec<ValueId>,
) -> Result<bool, StateFailure> {
    let mut seen = HashSet::new();
    while let Some(value) = pending.pop() {
        if named.contains(&value) {
            return Ok(true);
        }
        if !seen.insert(value) {
            continue;
        }
        if let Node::Sum { terms, .. } = state.node(value) {
            pending.extend(terms.iter().map(|(value, _)| *value));
        } else if let Some((_, arms)) = state.joined_inputs(value)? {
            pending.extend(arms);
        } else if let Some((then, otherwise)) = state.conditional_inputs(value)? {
            pending.extend([then, otherwise]);
        }
    }
    Ok(false)
}

/// What facts say of the values at or below one, as far as a join's bounds of
/// their parts read it.
#[derive(Clone, Copy, Default)]
struct Below {
    /// An integer is bounded by more than its type.
    says: bool,
    /// An integer is related to another value.
    relates: bool,
    /// A measure is read.
    measures: bool,
    /// An enum value is built or selected as one variant, so an input that
    /// passes it may be left out of a payload's part.
    leaves_out: bool,
}

impl Below {
    /// What is said of the value at `path`: of a measure, that it is read.
    fn at(self, path: &[Step]) -> Self {
        match path.last() {
            Some(Step::Measure(_)) => Self {
                measures: true,
                ..Self::default()
            },
            _ => self,
        }
    }

    fn or(self, other: Self) -> Self {
        Self {
            says: self.says || other.says,
            relates: self.relates || other.relates,
            measures: self.measures || other.measures,
            leaves_out: self.leaves_out || other.leaves_out,
        }
    }

    /// What a value holds that is one of two: a part below it is either
    /// value's own only where both pass one value there.
    fn both(self, other: Self) -> Self {
        Self {
            says: self.says && other.says,
            relates: self.relates && other.relates,
            measures: self.measures || other.measures,
            leaves_out: self.leaves_out && other.leaves_out,
        }
    }
}

/// What the facts of one input, or of all remaining ones, say of values.
struct Said {
    /// The values they name.
    values: HashSet<ValueId>,
    /// The values a comparison relates to another value.
    related: HashSet<ValueId>,
    /// The paths named below each base, with what is said there.
    paths: HashMap<Base, Vec<(Path, Below)>>,
    /// The joins' values and the writes' values named.
    joined: HashMap<IrBlockId, Vec<(ValueId, Below)>>,
    written: Vec<(ValueId, Below)>,
    /// The ends of the named paths, for a value whose parts its own node does
    /// not tell; formed where one is met.
    ends: Option<Vec<Path>>,
    /// What was found so far below a value, and whether a payload was entered
    /// above it.
    known: HashMap<(ValueId, bool), Below>,
    /// Whether the second value may be a part of the first, a payload entered
    /// above it or not, and then whether it is a measure.
    held: HashMap<(ValueId, ValueId, bool), Option<bool>>,
    /// As `within`, for the search that `held` keeps.
    above: Vec<(NominalId, bool)>,
    /// The types the search is below, and whether it had entered a payload
    /// there: a type inside itself with no payload between has no value.
    within: Vec<(NominalId, bool)>,
}

impl Said {
    fn of<'a>(state: &State<'_>, facts: impl Iterator<Item = &'a Fact> + Clone) -> Self {
        let mut related = HashSet::new();
        let mut selected = HashSet::new();
        for fact in facts.clone() {
            let body = match fact {
                Fact::When { fact, .. } => fact.as_ref(),
                other => other,
            };
            if let Fact::Selection {
                value,
                selected: Selected::Tag(_),
            } = fact
            {
                selected.insert(*value);
            }
            for (terms, _) in stated(body) {
                if terms.len() > 1 {
                    related.extend(terms.iter().map(|(value, _)| *value));
                }
            }
        }
        let values = named_by(state, facts);
        let mut said = Self {
            values: HashSet::new(),
            related,
            paths: HashMap::new(),
            joined: HashMap::new(),
            written: Vec::new(),
            ends: None,
            known: HashMap::new(),
            held: HashMap::new(),
            above: Vec::new(),
            within: Vec::new(),
        };
        let mut ordered = values.iter().copied().collect::<Vec<_>>();
        ordered.sort_unstable();
        for value in ordered {
            let integer = matches!(state.type_of(value), None | Some(CheckedType::Integer(_)));
            let below = Below {
                says: integer,
                relates: said.related.contains(&value),
                measures: false,
                leaves_out: selected.contains(&value),
            };
            if !integer && !below.leaves_out {
                continue;
            }
            if let Some(join) = state.join_of(value) {
                said.joined.entry(join).or_default().push((value, below));
            } else if is_chosen(state, value) {
                said.written.push((value, below));
            } else if let Some((base, path)) = based(state.node(value), value) {
                let below = below.at(&path);
                said.paths.entry(base).or_default().push((path, below));
            }
        }
        said.values = values;
        said
    }

    /// Whether a comparison a fact states here relates `value` to another
    /// value.
    fn relates(&self, value: ValueId) -> bool {
        self.related.contains(&value)
    }

    /// Whether only its type bounds the integer `value` here. A value of a
    /// join or a write is none of its cases' to a bound, which opens no
    /// definition; a `measure` of one is computed from theirs. A
    /// measure is at most the one beside it that bounds it [TYPE-12], so it
    /// has more than its type's range where that one has.
    fn misses(
        &self,
        state: &mut State<'_>,
        value: ValueId,
        range: &(Num, Num),
        measure: bool,
    ) -> Result<bool, StateFailure> {
        let unknown = match state.node(value) {
            Node::Sub { value, .. } => !matches!(state.node(*value), Node::NamedConst(_)),
            Node::Opaque(_)
            | Node::Fresh { .. }
            | Node::Header { .. }
            | Node::Leaf { .. }
            | Node::Entry { .. }
            | Node::ReadBack { .. }
            | Node::OverCeiling(Unread::Place(_) | Unread::Element { .. } | Unread::Leaf { .. }) => {
                true
            }
            Node::Select { .. }
            | Node::Cond { .. }
            | Node::OverCeiling(Unread::Below { .. } | Unread::Joined { .. }) => !measure,
            _ => false,
        };
        if !unknown
            || self.values.contains(&value)
            || range_of(state, value).is_some_and(|known| known != *range)
        {
            return Ok(false);
        }
        match state.bound_beside(value)? {
            Some((_, beside)) => self.misses(state, beside, range, measure),
            None => Ok(true),
        }
    }

    /// Whether the joined or written value `part` may be a part of `whole`, and
    /// whether it is a measure then: where `part`'s value in each input, or in
    /// each case of a write, may be a part of the one `whole` has there. The
    /// paths may differ, so this may say so of a value that is none.
    fn holds(
        &mut self,
        state: &mut State<'_>,
        whole: ValueId,
        part: ValueId,
        entered: bool,
    ) -> Result<Option<bool>, StateFailure> {
        if whole == part {
            return Ok(Some(false));
        }
        if let Some(known) = self.held.get(&(whole, part, entered)) {
            return Ok(*known);
        }
        let node = state.node(whole).clone();
        let part_node = state.node(part).clone();
        // A constructed value has a base of its own where it is read as
        // another variant.
        let (base, prefix) = based(&node, whole).unwrap_or((Base::Value(whole), Vec::new()));
        let mut found = based(&part_node, part)
            .filter(|(other, path)| {
                base == *other
                    && path.starts_with(&prefix)
                    && is_part(&path[prefix.len()..], entered)
            })
            .map(|(_, path)| matches!(path.last(), Some(Step::Measure(_))));
        // A measure read alike in two ways, such as an empty container's, is
        // one value whatever the two are below.
        if let Some(measured) = state.type_of(whole).and_then(CheckedType::measured) {
            for measure in MEASURES {
                if found.is_none()
                    && measure.cell(measured) != MeasureCell::Absent
                    && state.sub(whole, vec![Step::Measure(measure)])? == part
                {
                    found = Some(true);
                }
            }
        }
        if found.is_none()
            && let Some((join, arms)) = state.joined_inputs(whole)?
        {
            // Where every input has one value there, that value is the part.
            let parts = match state.joined_inputs(part)? {
                Some((other, parts)) if join == other => parts,
                _ => vec![part; arms.len()],
            };
            found = self.each_holds(state, &arms, &parts, entered)?;
        } else if found.is_none() {
            found = match (&node, &part_node) {
                (
                    Node::Cond {
                        conditions,
                        then,
                        otherwise,
                    },
                    Node::Cond {
                        conditions: others,
                        then: held,
                        otherwise: kept,
                    },
                ) if conditions == others => {
                    self.each_holds(state, &[*then, *otherwise], &[*held, *kept], entered)?
                }
                // Where both cases have one value there, that value is the part.
                (
                    Node::Cond {
                        then, otherwise, ..
                    },
                    _,
                ) => self.each_holds(state, &[*then, *otherwise], &[part, part], entered)?,
                (
                    Node::Construct {
                        variant, fields, ..
                    },
                    _,
                ) if variant.is_none() || !entered => {
                    self.one_holds(state, fields, part, entered || variant.is_some())?
                }
                (Node::Opaque(_), _) if let Some(content) = state.given_content(whole) => {
                    self.holds(state, content, part, entered)?
                }
                (Node::Leaf { .. }, _) => self.computed_holds(state, whole, part, entered)?,
                (Node::Header { content, path }, _)
                    if state.loop_changes_below(*content, path)? =>
                {
                    self.computed_holds(state, whole, part, entered)?
                }
                (Node::OverCeiling(_), _) => {
                    let below = self.within_ceiling(state, whole, entered)?;
                    let mut found = Self::at_own_path(state, whole, &part_node, part, entered)?;
                    for (value, entered) in below {
                        found = found.or(self.holds(state, value, part, entered)?);
                    }
                    found
                }
                _ => None,
            };
        }
        self.held.insert((whole, part, entered), found);
        Ok(found)
    }

    /// Whether `part` is what the value `whole` over the atoms' ceiling has at
    /// an end of `part`'s own path.
    fn at_own_path(
        state: &mut State<'_>,
        whole: ValueId,
        node: &Node,
        part: ValueId,
        entered: bool,
    ) -> Result<Option<bool>, StateFailure> {
        let (Some(ty), Some((_, path))) = (state.type_of(whole), based(node, part)) else {
            return Ok(None);
        };
        for from in 0..path.len() {
            let end = &path[from..];
            if is_part(end, entered)
                && has_path(state, ty, end, entered)
                && state.sub(whole, end.to_vec())? == part
            {
                return Ok(Some(matches!(end.last(), Some(Step::Measure(_)))));
            }
        }
        Ok(None)
    }

    /// Whether each of `parts` may be a part of the one of `wholes` in its
    /// place.
    fn each_holds(
        &mut self,
        state: &mut State<'_>,
        wholes: &[ValueId],
        parts: &[ValueId],
        entered: bool,
    ) -> Result<Option<bool>, StateFailure> {
        let mut measure = false;
        for (whole, part) in wholes.iter().zip(parts) {
            match self.holds(state, *whole, *part, entered)? {
                Some(held) => measure |= held,
                None => return Ok(None),
            }
        }
        Ok(Some(measure))
    }

    /// Whether `part` may be a part of one of `wholes`.
    fn one_holds(
        &mut self,
        state: &mut State<'_>,
        wholes: &[ValueId],
        part: ValueId,
        entered: bool,
    ) -> Result<Option<bool>, StateFailure> {
        for whole in wholes {
            if let Some(measure) = self.holds(state, *whole, part, entered)? {
                return Ok(Some(measure));
            }
        }
        Ok(None)
    }

    /// Whether `part` may be a part of `whole`, found one step down its type
    /// at a time.
    fn computed_holds(
        &mut self,
        state: &mut State<'_>,
        whole: ValueId,
        part: ValueId,
        entered: bool,
    ) -> Result<Option<bool>, StateFailure> {
        let Some(CheckedType::Nominal(nominal)) = state.type_of(whole) else {
            return Ok(None);
        };
        if self.above.contains(&(nominal, entered)) {
            return Ok(None);
        }
        self.above.push((nominal, entered));
        let mut found = None;
        for step in steps_below(state.types(), CheckedType::Nominal(nominal), entered) {
            let below = state.sub(whole, vec![step])?;
            found = self.holds(
                state,
                below,
                part,
                entered || matches!(step, Step::Payload { .. }),
            )?;
            if found.is_some() {
                break;
            }
        }
        self.above.pop();
        Ok(found)
    }

    /// What is said of the named values among `parts` that may be at or below
    /// `value`.
    fn among(
        &mut self,
        state: &mut State<'_>,
        value: ValueId,
        parts: &[(ValueId, Below)],
        entered: bool,
    ) -> Result<Below, StateFailure> {
        let mut found = Below::default();
        for (part, below) in parts {
            found = match self.holds(state, value, *part, entered)? {
                Some(true) => found.or(Below {
                    measures: true,
                    ..Below::default()
                }),
                Some(false) => found.or(*below),
                None => found,
            };
        }
        Ok(found)
    }

    /// What the facts say at or below `value`, a payload `entered` above it or
    /// not: of the parts they name, and of those that how the value was made
    /// gives values to.
    fn below(
        &mut self,
        state: &mut State<'_>,
        value: ValueId,
        entered: bool,
    ) -> Result<Below, StateFailure> {
        if let Some(known) = self.known.get(&(value, entered)) {
            return Ok(*known);
        }
        let ty = state.type_of(value);
        let node = state.node(value).clone();
        // The inputs of a join and the cases of a write that give a value with
        // parts, stopped at the atoms' ceiling or not.
        let (inputs, cases) = match ty {
            Some(
                CheckedType::Integer(_)
                | CheckedType::Unit
                | CheckedType::Bool
                | CheckedType::Float(_),
            ) => (None, None),
            _ => (
                state.joined_inputs(value)?,
                state.conditional_inputs(value)?,
            ),
        };
        let found = match (&node, ty) {
            (_, Some(CheckedType::Integer(ty))) => Below {
                says: !self.misses(state, value, &integer_range(ty), false)?,
                relates: self.relates(value),
                ..Below::default()
            },
            // A constant or a sum is said of whatever type it is noted at.
            (
                Node::Constant(_)
                | Node::ConstGeneric(_)
                | Node::Identity { .. }
                | Node::DerivedConst(_)
                | Node::Sum { .. }
                | Node::Product(_)
                | Node::Iteration(_)
                | Node::InIteration { .. }
                | Node::Binder(_),
                _,
            ) => Below {
                says: true,
                ..Below::default()
            },
            (_, Some(CheckedType::Unit | CheckedType::Bool | CheckedType::Float(_))) => {
                Below::default()
            }
            _ if inputs.is_some() || cases.is_some() => {
                let named = match &inputs {
                    Some((join, _)) => self.joined.get(join).cloned().unwrap_or_default(),
                    None => self.written.clone(),
                };
                let cases = cases.map(|(then, otherwise)| vec![then, otherwise]);
                let each = inputs.map(|(_, arms)| arms).or(cases).unwrap_or_default();
                let mut found: Option<Below> = None;
                for case in each {
                    let below = self.below(state, case, entered)?;
                    found = Some(found.map_or(below, |found| found.both(below)));
                }
                self.among(state, value, &named, entered)?
                    .or(found.unwrap_or_default())
            }
            (
                Node::Construct {
                    variant, fields, ..
                },
                _,
            ) => {
                let mut found = Below {
                    leaves_out: variant.is_some(),
                    ..Below::default()
                };
                if variant.is_none() || !entered {
                    for field in fields {
                        found =
                            found.or(self.below(state, *field, entered || variant.is_some())?);
                    }
                }
                found
            }
            (Node::Opaque(_), _) if let Some(content) = state.given_content(value) => self
                .named(&node, value, entered)
                .or(self.below(state, content, entered)?),
            // A named constant's parts have the bounds of its declaration,
            // which no fact names.
            (Node::NamedConst(_), _) => Below {
                says: true,
                ..self.named(&node, value, entered)
            },
            (Node::Sub { value: whole, .. }, _)
                if matches!(state.node(*whole), Node::NamedConst(_)) =>
            {
                Below {
                    says: true,
                    ..self.named(&node, value, entered)
                }
            }
            // The parts of a value a write or a loop changed at a place below
            // it are each computed on their own; one the loop changes whole is
            // one iteration's, of which only the facts speak.
            (Node::Leaf { .. }, _) => self
                .named(&node, value, entered)
                .or(self.computed(state, value, entered)?),
            (Node::Header { content, path }, _) => {
                let named = self.named(&node, value, entered);
                if state.loop_changes_below(*content, path)? {
                    named.or(self.computed(state, value, entered)?)
                } else {
                    named
                }
            }
            (Node::OverCeiling(_), _) => self
                .named(&node, value, entered)
                .or(self.over(state, value, entered)?),
            // A value read back is the written one's equal, which a bound does
            // not open; only the variant it may hold is the written one's.
            (Node::ReadBack { written, .. }, _) => Below {
                leaves_out: self.below(state, *written, entered)?.leaves_out,
                ..self.named(&node, value, entered)
            },
            _ => self.named(&node, value, entered),
        };
        self.known.insert((value, entered), found);
        Ok(found)
    }

    /// What is said of the paths named at or below a value of its own.
    fn named(&self, node: &Node, value: ValueId, entered: bool) -> Below {
        let Some((base, prefix)) = based(node, value) else {
            return Below::default();
        };
        self.paths
            .get(&base)
            .into_iter()
            .flatten()
            .filter(|(path, _)| {
                path.starts_with(&prefix) && is_part(&path[prefix.len()..], entered)
            })
            .fold(Below::default(), |found, (_, below)| found.or(*below))
    }

    /// What is said below `value`, found one step down its type at a time.
    fn computed(
        &mut self,
        state: &mut State<'_>,
        value: ValueId,
        entered: bool,
    ) -> Result<Below, StateFailure> {
        let mut found = Below::default();
        let Some(ty) = state.type_of(value) else {
            return Ok(found);
        };
        let nominal = match ty {
            CheckedType::Nominal(nominal) => Some((nominal, entered)),
            _ => None,
        };
        if nominal.is_some_and(|nominal| self.within.contains(&nominal)) {
            return Ok(found);
        }
        self.within.extend(nominal);
        for step in steps_below(state.types(), ty, entered) {
            let part = state.sub(value, vec![step])?;
            found = found.or(match step {
                Step::Measure(_) => Below {
                    measures: reads_measure(state, &self.values, vec![part])?,
                    ..Below::default()
                },
                _ => self.below(state, part, entered || matches!(step, Step::Payload { .. }))?,
            });
        }
        if nominal.is_some() {
            self.within.pop();
        }
        Ok(found)
    }

    /// What is said below a value over the atoms' ceiling, whose parts may be
    /// within it: at each end of a path the facts name that its type has.
    fn over(
        &mut self,
        state: &mut State<'_>,
        value: ValueId,
        entered: bool,
    ) -> Result<Below, StateFailure> {
        let mut found = Below::default();
        for (part, end, entered) in self.at_ends(state, value, entered)? {
            let node = state.node(part).clone();
            found = found.or(match (end, &node) {
                (Some(Step::Measure(_)), _) => Below {
                    measures: reads_measure(state, &self.values, vec![part])?,
                    ..Below::default()
                },
                (_, Node::OverCeiling(_)) if !is_chosen(state, part) => {
                    self.named(&node, part, entered)
                }
                _ => self.below(state, part, entered)?,
            });
        }
        Ok(found)
    }

    /// The parts of a value over the atoms' ceiling that are within it, at
    /// the ends of the paths the facts name, and whether a payload is entered
    /// above each.
    fn within_ceiling(
        &mut self,
        state: &mut State<'_>,
        value: ValueId,
        entered: bool,
    ) -> Result<Vec<(ValueId, bool)>, StateFailure> {
        let parts = self.at_ends(state, value, entered)?;
        let within = |(part, _, entered): (ValueId, _, bool)| {
            (!matches!(state.node(part), Node::OverCeiling(_)) || is_chosen(state, part))
                .then_some((part, entered))
        };
        Ok(parts.into_iter().filter_map(within).collect())
    }

    /// The parts of `value` at each end of a path the facts name that its type
    /// has, each with its last step and whether a payload is entered above it.
    fn at_ends(
        &mut self,
        state: &mut State<'_>,
        value: ValueId,
        entered: bool,
    ) -> Result<Vec<(ValueId, Option<Step>, bool)>, StateFailure> {
        let mut found = Vec::new();
        let Some(ty) = state.type_of(value) else {
            return Ok(found);
        };
        let ends = self.ends.take().unwrap_or_else(|| {
            let paths = self.paths.values().flatten();
            let ends =
                paths.flat_map(|(path, _)| (0..path.len()).map(|from| path[from..].to_vec()));
            let mut ends = ends.collect::<HashSet<_>>().into_iter().collect::<Vec<_>>();
            ends.sort_unstable_by_key(|path| path.iter().map(order).collect::<Vec<_>>());
            ends
        });
        for end in &ends {
            if is_part(end, entered) && has_path(state, ty, end, entered) {
                let part = state.sub(value, end.clone())?;
                if part != value {
                    let entered =
                        entered || end.iter().any(|step| matches!(step, Step::Payload { .. }));
                    found.push((part, end.last().copied(), entered));
                }
            }
        }
        self.ends = Some(ends);
        Ok(found)
    }
}

/// Whether a join or a write's condition gives `value`, whose parts are then
/// found from its inputs or cases, stopped at the atoms' ceiling or not.
fn is_chosen(state: &State<'_>, value: ValueId) -> bool {
    state.join_of(value).is_some()
        || match state.node(value) {
            Node::OverCeiling(Unread::Below { value, .. }) => {
                matches!(state.node(*value), Node::Cond { .. })
            }
            node => matches!(node, Node::Cond { .. }),
        }
}

/// Whether a value of `ty` has the parts' path `path` below it.
fn has_path(state: &State<'_>, ty: CheckedType, path: &[Step], mut entered: bool) -> bool {
    let mut ty = Some(ty);
    for step in path {
        let Some(above) = ty else {
            return false;
        };
        if !steps_below(state.types(), above, entered).contains(step) {
            return false;
        }
        entered |= matches!(step, Step::Payload { .. });
        ty = type_below(state.types(), above, step);
    }
    true
}

/// What the inputs of a join say, to find the parts of a joined value.
struct Search {
    /// What each input's facts say.
    each: Vec<Said>,
    /// What the remaining inputs' facts say together: an input's facts may
    /// read a measure of the value another input passes, such as a length at
    /// the fork that one input tests before it replaces the container.
    all: Said,
}

impl Search {
    fn of(state: &State<'_>, inputs: &Inputs<'_>) -> Self {
        Self {
            each: inputs
                .facts
                .iter()
                .map(|facts| Said::of(state, facts.iter()))
                .collect(),
            all: Said::of(
                state,
                inputs.remaining.iter().flat_map(|arm| &inputs.facts[*arm]),
            ),
        }
    }

    /// Whether a part at or below a joined value may have a bound, `arms`
    /// being the values the inputs pass and `considered` the inputs the part
    /// is over.
    fn enters(
        &mut self,
        state: &mut State<'_>,
        arms: &[ValueId],
        considered: &[usize],
        entered: bool,
    ) -> Result<bool, StateFailure> {
        let mut any = false;
        let mut each = true;
        for arm in considered {
            if self.all.below(state, arms[*arm], entered)?.measures {
                return Ok(true);
            }
            let below = self.each[*arm].below(state, arms[*arm], entered)?;
            if below.relates {
                return Ok(true);
            }
            any |= below.says;
            each &= below.says || below.leaves_out;
        }
        Ok(any && each)
    }

    /// The paths of the parts below the joined value `root` that may have a
    /// bound, in their order, each joined value entered once. None is past
    /// those of its type that a join bounds.
    fn paths(
        &mut self,
        state: &mut State<'_>,
        inputs: &Inputs<'_>,
        root: ValueId,
    ) -> Result<Vec<Path>, StateFailure> {
        let mut out = Vec::new();
        let mut holders: Vec<Holder> = Vec::new();
        let mut entered = HashSet::new();
        // Each with the place of the first integer or measure at or below it.
        let mut pending: Vec<(Path, ValueId, Option<usize>, usize)> =
            vec![(Vec::new(), root, None, 0)];
        while let Some((path, value, holder, first)) = pending.pop() {
            if !entered.insert((value, holder)) {
                continue;
            }
            let Some((_, arms)) = state.joined_inputs(value)? else {
                continue;
            };
            let ty = state
                .type_of(value)
                .or_else(|| arms.iter().find_map(|arm| state.type_of(*arm)));
            if matches!(ty, Some(CheckedType::Integer(_))) {
                out.push(path);
                continue;
            }
            let considered = holder.map_or_else(
                || inputs.remaining.to_vec(),
                |holder: usize| holders[holder].remaining.clone(),
            );
            let Some(ty) = ty else {
                continue;
            };
            if !self.enters(state, &arms, &considered, holder.is_some())? {
                continue;
            }
            let types = state.types();
            let steps = state
                .part_counts()
                .within(types, ty, holder.is_some(), first);
            let above = pending.len();
            for (step, first) in steps {
                let mut full = path.clone();
                full.push(step);
                let holder = match step {
                    Step::Payload { .. } => {
                        match holder_at(state, inputs, root, &full, path.len(), &mut holders)? {
                            Some(holder) => Some(holder),
                            None => continue,
                        }
                    }
                    _ => holder,
                };
                let part = state.sub(root, full.clone())?;
                if state.join_of(part) != Some(inputs.join) {
                    continue;
                }
                if matches!(step, Step::Measure(_))
                    && let Some((_, arms)) = state.joined_inputs(part)?
                {
                    let passed = inputs.remaining.iter().map(|arm| arms[*arm]).collect();
                    if !reads_measure(state, &self.all.values, passed)? {
                        continue;
                    }
                }
                pending.push((full, part, holder, first));
            }
            pending[above..].reverse();
        }
        Ok(out)
    }
}

/// Adds the parts of each value of `joined`, given with its value at the fork
/// and the root it is the content of, where it has them, to `places`, and
/// gives their holders.
pub(super) fn places(
    state: &mut State<'_>,
    inputs: &Inputs<'_>,
    joined: &[(ValueId, Option<ValueId>, Option<IrRootId>)],
    at_fork: &AtFork,
    places: &mut Vec<Place>,
) -> Result<Vec<Holder>, StateFailure> {
    let mut holders: Vec<Holder> = Vec::new();
    let mut affine = Affine::new(at_fork);
    let mut searched: Option<Search> = None;
    let mut seen = HashSet::new();
    // What each binding with one joined value held at the fork.
    let mut held: HashMap<ValueId, Vec<(ValueId, IrRootId)>> = HashMap::new();
    for (root, x0, binding) in joined {
        held.entry(*root).or_default().extend(x0.zip(*binding));
    }
    for (root, _, binding) in joined {
        if state.join_of(*root) != Some(inputs.join) || !seen.insert(*root) {
            continue;
        }
        let ty = match state.type_of(*root) {
            None => {
                let arms = state
                    .joined_inputs(*root)?
                    .map(|(_, arms)| arms)
                    .unwrap_or_default();
                arms.iter().find_map(|arm| state.type_of(*arm))
            }
            ty => ty,
        };
        if matches!(
            ty,
            None | Some(
                CheckedType::Unit
                    | CheckedType::Bool
                    | CheckedType::Integer(_)
                    | CheckedType::Float(_)
            )
        ) {
            continue;
        }
        let search = searched.get_or_insert_with(|| Search::of(state, inputs));
        let paths = search.paths(state, inputs, *root)?;
        let said = &search.each;
        let mut parts = Vec::with_capacity(paths.len());
        for path in paths {
            let value = state.sub(*root, path.clone())?;
            // Past the atoms' ceiling a part read from the binding is another
            // value than the same part of the binding's whole value.
            let read = match binding {
                Some(binding) if matches!(state.node(value), Node::OverCeiling(_)) => {
                    let entry = Point {
                        block: inputs.join,
                        index: 0,
                    };
                    state
                        .value_at(entry, *binding, &path)?
                        .filter(|read| *read != value)
                }
                _ => None,
            };
            parts.extend(read.map(|read| (path.clone(), read)));
            parts.push((path, value));
        }
        for (path, value) in parts {
            let Some((selected, passed)) = state.joined_inputs(value)? else {
                continue;
            };
            let ty = state
                .type_of(value)
                .or_else(|| passed.iter().find_map(|arm| state.type_of(*arm)));
            let Some(CheckedType::Integer(ty)) = ty else {
                continue;
            };
            if selected != inputs.join {
                continue;
            }
            let holder = match path
                .iter()
                .position(|step| matches!(step, Step::Payload { .. }))
            {
                Some(at) => match holder_at(state, inputs, *root, &path, at, &mut holders)? {
                    Some(holder) => Some(holder),
                    None => continue,
                },
                None => None,
            };
            let measure = matches!(path.last(), Some(Step::Measure(_)));
            let known = |place: &Place| {
                place.value == value && place.root == Some(*root) && place.holder == holder
            };
            if places.iter().any(known) {
                continue;
            }
            // A part's remaining inputs pass different values of it, the
            // inputs that its holder leaves out among them.
            if inputs
                .remaining
                .iter()
                .all(|arm| passed[*arm] == passed[inputs.remaining[0]])
            {
                continue;
            }
            let considered = holder.map_or(inputs.remaining, |holder| {
                holders[holder].remaining.as_slice()
            });
            let mut place = Place {
                value,
                arms: passed,
                forks: Vec::new(),
                truth: false,
                range: Some(integer_range(ty)),
                holder,
                root: Some(*root),
            };
            if measure && holder.is_none() {
                for (whole, binding) in &held[root] {
                    let x0 = state.sub(*whole, path.clone())?;
                    place.hold(Fork::new(state, x0, *binding, &path));
                }
            }
            let Place {
                arms: passed,
                forks,
                ..
            } = &place;
            // An input in which only its type bounds the part has the ends of
            // that range as the suprema of v and -v, so these record nothing.
            // A relative form comes from an input that relates the part to
            // another value. A state or transition form names x0, and records
            // nothing either where x0 is another value that only its type
            // bounds there, no carried form names it and no input's value is
            // an expression over it.
            let range = integer_range(ty);
            let moves = forks.iter().any(|Fork { x0, .. }| {
                let x0 = *x0;
                !state.carried_at(&[x0], state.fork(inputs.join)).is_empty()
                    || considered.iter().any(|arm| {
                        passed[*arm] != x0
                            && affine
                                .terms(state, passed[*arm])
                                .is_some_and(|terms| terms.iter().any(|(value, _)| *value == x0))
                    })
            });
            if !moves
                && !considered
                    .iter()
                    .any(|arm| said[*arm].relates(passed[*arm]))
            {
                let mut free = false;
                for arm in considered {
                    free = said[*arm].misses(state, passed[*arm], &range, measure)?;
                    for Fork { x0, .. } in forks {
                        free = free
                            && *x0 != passed[*arm]
                            && said[*arm].misses(state, *x0, &range, measure)?;
                    }
                    if free {
                        break;
                    }
                }
                if free {
                    continue;
                }
            }
            places.push(place);
        }
    }
    Ok(holders)
}

/// The holder of the part at `path` below `root`, whose step `at` enters a
/// payload, by its place in `holders`; `None` where no remaining input's value
/// may be of the variant.
fn holder_at(
    state: &mut State<'_>,
    inputs: &Inputs<'_>,
    root: ValueId,
    path: &[Step],
    at: usize,
    holders: &mut Vec<Holder>,
) -> Result<Option<usize>, StateFailure> {
    let Step::Payload { variant, .. } = path[at] else {
        return Ok(None);
    };
    let whole = state.sub(root, path[..at].to_vec())?;
    if let Some(known) = holders
        .iter()
        .position(|holder| holder.whole == whole && holder.variant == variant)
    {
        return Ok(Some(known));
    }
    let Some((selected, arms)) = state.joined_inputs(whole)? else {
        return Ok(None);
    };
    if selected != inputs.join {
        return Ok(None);
    }
    let mut remaining = Vec::with_capacity(inputs.remaining.len());
    for arm in inputs.remaining {
        if may_be(state, &inputs.facts[*arm], arms[*arm], variant)? {
            remaining.push(*arm);
        }
    }
    if remaining.is_empty() {
        return Ok(None);
    }
    holders.push(Holder {
        whole,
        variant,
        arms,
        remaining,
    });
    Ok(Some(holders.len() - 1))
}

/// A comparison's terms and constant, `terms + constant <= 0`.
type Terms = [(ValueId, Num)];

/// Whether `value` exists at the fork and is no join's joined value, nor one
/// read back.
fn plain_at_fork(state: &State<'_>, value: ValueId, at_fork: &AtFork) -> bool {
    state.join_of(branches::written(state, value)).is_none() && at_fork.has(state, value)
}

/// The form a comparison an input states gives a part where every other value
/// it names exists at the fork and is no join's: the part's joined value in
/// place of the one the input passes.
pub(super) fn fork_form(
    state: &State<'_>,
    place: &Place,
    arm: usize,
    terms: &Terms,
    at_fork: &AtFork,
) -> Option<Vec<(ValueId, Num)>> {
    let passed = own_value(place, arm, terms)?;
    let alone = terms.iter().all(|(value, _)| *value == passed);
    if alone
        || !terms
            .iter()
            .all(|(value, _)| *value == passed || plain_at_fork(state, *value, at_fork))
    {
        return None;
    }
    Some(
        terms
            .iter()
            .map(|(value, coefficient)| {
                (
                    if *value == passed {
                        place.value
                    } else {
                        *value
                    },
                    coefficient.clone(),
                )
            })
            .collect(),
    )
}

/// The form a comparison an input states gives a part where it names values
/// that other parts of the same joined value pass there: each of these in
/// place of the value it passes, the first part in order where several pass
/// one, and the part itself in place of its own.
pub(super) fn pair_form(
    state: &State<'_>,
    places: &[Place],
    place: &Place,
    arm: usize,
    terms: &Terms,
    at_fork: &AtFork,
) -> Option<Vec<(ValueId, Num)>> {
    let passed = own_value(place, arm, terms)?;
    let mut others = 0;
    let mut form = Vec::with_capacity(terms.len());
    for (value, coefficient) in terms {
        let other = (*value != passed).then(|| {
            places.iter().find(|other| {
                other.root == place.root
                    && (other.holder.is_none() || other.holder == place.holder)
                    && other.arms.get(arm) == Some(value)
            })
        });
        let named = match other {
            None => place.value,
            Some(Some(other)) => {
                others += 1;
                other.value
            }
            Some(None) if plain_at_fork(state, *value, at_fork) => *value,
            Some(None) => return None,
        };
        form.push((named, coefficient.clone()));
    }
    (others > 0).then_some(form)
}

/// The value the input `arm` passes for the part, where the comparison names
/// it with the coefficient 1 or -1.
fn own_value(place: &Place, arm: usize, terms: &Terms) -> Option<ValueId> {
    let passed = *place.arms.get(arm)?;
    terms
        .iter()
        .any(|(value, coefficient)| *value == passed && coefficient.is_one_or_minus_one())
        .then_some(passed)
}
