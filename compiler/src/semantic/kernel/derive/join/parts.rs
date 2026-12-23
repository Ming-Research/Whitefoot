//! The parts of a joined value a join bounds, and their forms relative to
//! other values [STATE-4].
//!
//! A part is an integer or a measure reached from a joined value through
//! struct fields, `Box` contents and at most one enum's payload. A payload's
//! part has a holder, the enum value and the variant that has it: its bounds
//! are over the inputs whose holder may be of that variant, and hold where the
//! joined holder is.
//!
//! The parts of a joined value are found from the inputs: the paths some
//! input's facts name, below the value it passes or below the one another
//! input does, and the paths the inputs' constructions, writes, loop headers,
//! reads through references, checked rows and named constants give values to.
//! A part none of these reach has only its type's range in every input, which
//! records nothing.

use std::collections::{HashMap, HashSet};

use super::super::super::number::Num;
use super::super::super::sources::branches;
use super::super::super::state::facts::{Fact, Selected};
use super::super::super::state::values::{Node, Path, Step, ValueId};
use super::super::super::state::{State, StateFailure};
use super::super::problem::{integer_range, range_of};
use super::{AtFork, Inputs, MEASURES, Place, affine, stated};
use crate::ir::{IrBlockId, IrRootId, IrValueId};
use crate::semantic::model::{CheckedNominalKind, CheckedType, MeasureCell, NominalId};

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
    /// the variant: a routed postcondition [CALL-6], a bound an earlier join
    /// recorded, and a checked row's `Ok` result [OP-17]. An input whose value
    /// cannot be of the variant states nothing.
    pub(super) fn stated(&self, state: &mut State<'_>, inputs: &[Vec<Fact>]) -> Result<Vec<Vec<Fact>>, StateFailure> {
        let mut out = Vec::with_capacity(self.arms.len());
        for (arm, passed) in self.arms.iter().enumerate() {
            let mut facts = Vec::new();
            if self.remaining.contains(&arm) {
                let selection = self.selection(*passed);
                facts.extend(inputs[arm].iter().filter_map(|fact| match fact {
                    Fact::When { guard, fact } if **guard == selection => Some((**fact).clone()),
                    _ => None,
                }));
                facts.extend(branches::row_ok(None, state, *passed, self.variant)?);
            }
            out.push(facts);
        }
        Ok(out)
    }
}

/// Whether a value an input with `facts` passes may be of `variant`: not one
/// built as another variant, one a fact selects as another, nor a join's value
/// made only of such. A value read back is the written one.
fn may_be(state: &State<'_>, facts: &[Fact], value: ValueId, variant: u32) -> bool {
    let another = facts
        .iter()
        .filter_map(|fact| match fact {
            Fact::Selection { value, selected: Selected::Tag(tag) } if *tag != variant => Some(*value),
            _ => None,
        })
        .collect::<HashSet<_>>();
    let mut seen = HashSet::new();
    let mut below = vec![value];
    while let Some(value) = below.pop() {
        if another.contains(&value) {
            continue;
        }
        match state.node(value) {
            Node::ReadBack { written, .. } => below.push(*written),
            Node::Construct { variant: Some(built), .. } if *built != variant => {}
            Node::Select { arms, .. } => {
                if seen.insert(value) {
                    below.extend(arms.iter().copied());
                }
            }
            _ => return true,
        }
    }
    false
}

/// Whether the path below a value leads to a part [STATE-4], a payload
/// `entered` above the value or not: through at most one payload, and below
/// no subscript.
fn is_part(path: &[Step], entered: bool) -> bool {
    let below = |step: &Step| matches!(step, Step::Field(_) | Step::Deref | Step::Payload { .. } | Step::Measure(_));
    let payloads = path.iter().filter(|step| matches!(step, Step::Payload { .. })).count();
    path.iter().all(below) && payloads + usize::from(entered) <= 1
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

/// The path of each integer below a value of `ty`, through struct fields.
fn integers_in(state: &State<'_>, ty: CheckedType, path: &[Step], out: &mut Vec<Path>) {
    match ty {
        CheckedType::Integer(_) => out.push(path.to_vec()),
        CheckedType::Nominal(nominal) => {
            if let Some(CheckedNominalKind::Struct { fields }) =
                state.types().nominals.get(nominal.0 as usize).map(|nominal| &nominal.kind)
            {
                for (ordinal, field) in (0_u32..).zip(fields) {
                    let mut below = path.to_vec();
                    below.push(Step::Field(ordinal));
                    integers_in(state, field.ty, &below, out);
                }
            }
        }
        _ => {}
    }
}

/// The steps to the parts one step below a value of `ty`: a struct's fields,
/// a `Box`'s content, the measures the type has and, where no payload is
/// `entered` yet, each variant's fields.
fn steps_below(state: &State<'_>, ty: CheckedType, entered: bool) -> Vec<Step> {
    let mut steps = Vec::new();
    if let Some(measured) = ty.measured() {
        steps.extend(
            MEASURES
                .into_iter()
                .filter(|measure| measure.cell(measured) != MeasureCell::Absent)
                .map(Step::Measure),
        );
    }
    if let CheckedType::Nominal(nominal) = ty {
        match state.types().nominals.get(nominal.0 as usize).map(|nominal| &nominal.kind) {
            Some(CheckedNominalKind::Struct { fields }) => {
                steps.extend((0_u32..).zip(fields).map(|(field, _)| Step::Field(field)));
            }
            Some(CheckedNominalKind::Enum { variants }) if !entered => {
                for variant in variants {
                    let fields = (0_u32..).zip(&variant.fields);
                    steps.extend(fields.map(|(field, _)| Step::Payload { variant: variant.tag, field }));
                }
            }
            Some(CheckedNominalKind::Box { .. }) => steps.push(Step::Deref),
            _ => {}
        }
    }
    steps
}

/// The values `facts` name, and of a value a storage row's offset gives, the
/// one it moves.
pub(super) fn named_by<'a>(state: &State<'_>, facts: impl IntoIterator<Item = &'a Fact>) -> HashSet<ValueId> {
    let mut named = HashSet::new();
    for mut value in facts.into_iter().flat_map(Fact::values) {
        while named.insert(value) {
            let Node::Offset { value: moved, .. } = state.node(value) else {
                break;
            };
            value = *moved;
        }
    }
    named
}

/// Whether inputs whose facts name `named` read the measure `value`: a fact
/// names it, or a value it is computed from by a storage row's offset, a
/// write's condition or a join.
pub(super) fn reads_measure(state: &State<'_>, named: &HashSet<ValueId>, value: ValueId) -> bool {
    let mut seen = HashSet::new();
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        if named.contains(&value) {
            return true;
        }
        if !seen.insert(value) {
            continue;
        }
        match state.node(value) {
            Node::Offset { value, .. } => pending.push(*value),
            Node::Cond { then, otherwise, .. } => pending.extend([*then, *otherwise]),
            Node::Select { arms, .. } => pending.extend(arms),
            _ => {}
        }
    }
    false
}

/// What one input's facts say of values.
struct Said {
    /// The values they name.
    values: HashSet<ValueId>,
    /// The values a comparison relates to another value.
    related: HashSet<ValueId>,
}

impl Said {
    fn of(state: &State<'_>, facts: &[Fact]) -> Self {
        let mut related = HashSet::new();
        for fact in facts {
            let body = match fact {
                Fact::When { fact, .. } => fact.as_ref(),
                other => other,
            };
            for (terms, _) in stated(body) {
                if terms.len() > 1 {
                    related.extend(terms.iter().map(|(value, _)| *value));
                }
            }
        }
        Self {
            values: named_by(state, facts),
            related,
        }
    }

    /// Whether a comparison here relates `value` to another value: one a fact
    /// states, or a row's result to its operands, which no fact names.
    fn relates(&self, state: &State<'_>, value: ValueId) -> bool {
        self.related.contains(&value)
            || matches!(state.node(value), Node::Sub { value, .. } if matches!(state.node(*value), Node::Operation { .. }))
    }

    /// Whether only its type bounds the integer `value` here.
    fn misses(&self, state: &State<'_>, value: ValueId, range: &(Num, Num)) -> bool {
        let unknown = match state.node(value) {
            Node::Sub { value, .. } => !matches!(state.node(*value), Node::Operation { .. } | Node::NamedConst(_)),
            Node::Opaque(_)
            | Node::Fresh { .. }
            | Node::Header { .. }
            | Node::Leaf { .. }
            | Node::Entry { .. }
            | Node::ReadBack { .. }
            | Node::OverCeiling(_) => true,
            _ => false,
        };
        unknown && !self.values.contains(&value) && range_of(state, value).is_none_or(|known| known == *range)
    }
}

/// The values the remaining inputs' facts name, arranged to find the parts of
/// a value an input passes. An input's facts may name a part of the value
/// another input passes, such as a length at the fork that one input tests
/// before it replaces the container.
struct Search {
    values: HashSet<ValueId>,
    /// The paths read below each base.
    below: HashMap<Base, Vec<Path>>,
    /// The joins' values and the writes' values named.
    joined: HashMap<IrBlockId, Vec<ValueId>>,
    written: Vec<ValueId>,
    /// The parts found so far below a value, and whether a payload was entered
    /// above it.
    known: HashMap<(ValueId, bool), Vec<Path>>,
    /// The types the search is below, and whether it had entered a payload
    /// there: a type inside itself with no payload between has no value.
    within: Vec<(NominalId, bool)>,
}

impl Search {
    fn of(state: &State<'_>, inputs: &Inputs<'_>) -> Self {
        let mut below: HashMap<Base, Vec<Path>> = HashMap::new();
        let mut joined: HashMap<IrBlockId, Vec<ValueId>> = HashMap::new();
        let mut written = Vec::new();
        let values = named_by(state, inputs.remaining.iter().flat_map(|arm| &inputs.facts[*arm]));
        let mut ordered = values.iter().copied().collect::<Vec<_>>();
        ordered.sort_unstable();
        for value in ordered {
            match state.node(value) {
                Node::Select { join, .. } => joined.entry(*join).or_default().push(value),
                Node::Cond { .. } => written.push(value),
                node => {
                    if let Some((base, path)) = based(node, value)
                        && !path.is_empty()
                    {
                        below.entry(base).or_default().push(path);
                    }
                }
            }
        }
        Self {
            values,
            below,
            joined,
            written,
            known: HashMap::new(),
            within: Vec::new(),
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

    /// The paths of the parts below `value` that the inputs' facts name or
    /// that how the value was made gives values to, through at most one
    /// payload, `entered` above the value or below it.
    fn parts(&mut self, state: &mut State<'_>, value: ValueId, entered: bool) -> Result<Vec<Path>, StateFailure> {
        if let Some(known) = self.known.get(&(value, entered)) {
            return Ok(known.clone());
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
                    self.parts(state, arm, entered)?.into_iter().for_each(&mut add);
                }
            }
            Node::Cond { then, otherwise, .. } => {
                for part in &self.written {
                    Self::path_to(state, value, *part, &mut failed).into_iter().for_each(&mut add);
                }
                for arm in [then, otherwise] {
                    self.parts(state, arm, entered)?.into_iter().for_each(&mut add);
                }
            }
            Node::Construct { variant, fields, .. } => {
                let below_payload = entered || variant.is_some();
                for (ordinal, field) in (0_u32..).zip(fields) {
                    let step = match variant {
                        Some(variant) => Step::Payload { variant, field: ordinal },
                        None => Step::Field(ordinal),
                    };
                    if matches!(state.type_of(field), None | Some(CheckedType::Integer(_))) {
                        add(vec![step]);
                    }
                    for below in self.parts(state, field, below_payload)? {
                        let mut path = vec![step];
                        path.extend(below);
                        add(path);
                    }
                }
            }
            node => {
                // A checked row's payload has the bounds of its `Ok` result,
                // which no fact names.
                if let Node::Operation { .. } = &node
                    && let Some(CheckedType::Nominal(nominal)) = state.type_of(value)
                    && let Some(CheckedNominalKind::Enum { variants }) =
                        state.types().nominals.get(nominal.0 as usize).map(|nominal| &nominal.kind)
                {
                    for variant in variants {
                        let mut leaves = Vec::new();
                        for (field, declared) in (0_u32..).zip(&variant.fields) {
                            integers_in(state, declared.ty, &[Step::Payload { variant: variant.tag, field }], &mut leaves);
                        }
                        leaves.into_iter().for_each(&mut add);
                    }
                }
                // A named constant's parts have its declaration's bounds,
                // which no fact names.
                let constant = match &node {
                    Node::NamedConst(_) => true,
                    Node::Sub { value, .. } => matches!(state.node(*value), Node::NamedConst(_)),
                    _ => false,
                };
                if constant && let Some(ty) = state.type_of(value) {
                    let mut leaves = Vec::new();
                    integers_in(state, ty, &[], &mut leaves);
                    leaves.into_iter().filter(|path| !path.is_empty()).for_each(&mut add);
                }
                // The parts of a value a write changed, a loop header gives
                // or a read through a reference finds are each computed on
                // their own: what was written, what stood there before, a
                // length a storage row moved, a read of the part.
                if matches!(
                    node,
                    Node::Leaf { .. } | Node::Header { .. } | Node::ReadBack { .. } | Node::OverCeiling(_)
                ) {
                    self.computed(state, value, entered)?.into_iter().for_each(&mut add);
                }
                if let Some((base, prefix)) = based(&node, value) {
                    for path in self.below.get(&base).into_iter().flatten() {
                        if path.len() > prefix.len() && path.starts_with(&prefix) {
                            add(path[prefix.len()..].to_vec());
                        }
                    }
                }
            }
        }
        out.retain(|path| is_part(path, entered));
        self.known.insert((value, entered), out.clone());
        Ok(out)
    }

    /// The paths of the parts below `value`, whose parts are computed one by
    /// one, found through its type.
    fn computed(&mut self, state: &mut State<'_>, value: ValueId, entered: bool) -> Result<Vec<Path>, StateFailure> {
        let mut out = Vec::new();
        let Some(ty) = state.type_of(value) else {
            return Ok(out);
        };
        let nominal = match ty {
            CheckedType::Nominal(nominal) => Some((nominal, entered)),
            _ => None,
        };
        if nominal.is_some_and(|nominal| self.within.contains(&nominal)) {
            return Ok(out);
        }
        self.within.extend(nominal);
        for step in steps_below(state, ty, entered) {
            let below = state.sub(value, vec![step])?;
            match (step, state.type_of(below)) {
                (Step::Measure(_), _) if !reads_measure(state, &self.values, below) => {}
                (_, Some(CheckedType::Integer(_))) => out.push(vec![step]),
                _ => {
                    for path in self.parts(state, below, entered || matches!(step, Step::Payload { .. }))? {
                        let mut full = vec![step];
                        full.extend(path);
                        out.push(full);
                    }
                }
            }
        }
        if nominal.is_some() {
            self.within.pop();
        }
        Ok(out)
    }
}

/// Adds the parts of each value of `joined`, given with its value at the fork
/// where it has one, to `places`, and gives their holders.
pub(super) fn places(
    state: &mut State<'_>,
    inputs: &Inputs<'_>,
    joined: &[(ValueId, Option<ValueId>)],
    at_fork: &AtFork,
    places: &mut Vec<Place>,
) -> Result<Vec<Holder>, StateFailure> {
    let mut holders: Vec<Holder> = Vec::new();
    let mut searched: Option<(Search, Vec<Said>)> = None;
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
        let (search, said) = searched.get_or_insert_with(|| {
            let said = inputs.facts.iter().map(|facts| Said::of(state, facts)).collect();
            (Search::of(state, inputs), said)
        });
        let mut paths: Vec<Path> = Vec::new();
        for arm in inputs.remaining {
            for path in search.parts(state, arms[*arm], false)? {
                if !paths.contains(&path) {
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
            let holder = match path.iter().position(|step| matches!(step, Step::Payload { .. })) {
                Some(at) => match holder_at(state, inputs, *root, &path, at, &mut holders)? {
                    Some(holder) => Some(holder),
                    None => continue,
                },
                None => None,
            };
            let measure = matches!(path.last(), Some(Step::Measure(_)));
            let known = |place: &Place| place.value == value && place.root == Some(*root) && place.holder == holder;
            if places.iter().any(known) {
                continue;
            }
            // A part's remaining inputs pass different values of it, the
            // inputs that its holder leaves out among them.
            if inputs.remaining.iter().all(|arm| passed[*arm] == passed[inputs.remaining[0]]) {
                continue;
            }
            let considered = holder.map_or(inputs.remaining, |holder| holders[holder].remaining.as_slice());
            let x0 = match x0 {
                Some(x0) if measure && holder.is_none() => Some(state.sub(*x0, path)?),
                _ => None,
            };
            // An input in which only its type bounds the part has the ends of
            // that range as the suprema of v and -v, so these record nothing.
            // A relative form comes from an input that relates the part to
            // another value. A state or transition form names x0, and records
            // nothing either where x0 is another value that only its type
            // bounds there, no carried form names it and no input's value is
            // an expression over it.
            let range = integer_range(ty);
            let moves = x0.is_some_and(|x0| {
                !state.carried_at(&[x0], state.fork(inputs.join)).is_empty()
                    || considered.iter().any(|arm| {
                        passed[*arm] != x0
                            && affine(state, passed[*arm], at_fork)
                                .is_some_and(|terms| terms.iter().any(|(value, _)| *value == x0))
                    })
            });
            let free = |arm: &usize| {
                said[*arm].misses(state, passed[*arm], &range)
                    && x0.is_none_or(|x0| x0 != passed[*arm] && said[*arm].misses(state, x0, &range))
            };
            if !moves
                && considered.iter().any(free)
                && !considered.iter().any(|arm| said[*arm].relates(state, passed[*arm]))
            {
                continue;
            }
            places.push(Place {
                value,
                arms: passed,
                x0,
                truth: false,
                range: Some(range),
                holder,
                root: Some(*root),
            });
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
    if let Some(known) = holders.iter().position(|holder| holder.whole == whole && holder.variant == variant) {
        return Ok(Some(known));
    }
    let Node::Select { join: selected, arms } = state.node(whole).clone() else {
        return Ok(None);
    };
    if selected != inputs.join {
        return Ok(None);
    }
    let remaining = inputs
        .remaining
        .iter()
        .copied()
        .filter(|arm| may_be(state, &inputs.facts[*arm], arms[*arm], variant))
        .collect::<Vec<_>>();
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
    !matches!(state.node(branches::written(state, value)), Node::Select { .. }) && at_fork.has(state, value)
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
    if alone || !terms.iter().all(|(value, _)| *value == passed || plain_at_fork(state, *value, at_fork)) {
        return None;
    }
    Some(
        terms
            .iter()
            .map(|(value, coefficient)| (if *value == passed { place.value } else { *value }, coefficient.clone()))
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
