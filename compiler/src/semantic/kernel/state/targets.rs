//! The places a reference names [REF-1], from the reference's own value: a
//! parameter's storage, the place a formation borrows, a join's arms, each
//! under the arm it comes from, and a loop header's described places.
//!
//! What a place holds, or what a write through a reference leaves, is folded
//! over that value ([`State::fold`]), so it is one value per join of the
//! reference, however many paths of the function lead there. Where a rule
//! compares places, a reference's are one node of the one graph this state
//! keeps, which holds what their paths share once ([`State::named_node`]);
//! only a header's description lists the paths themselves.
//!
//! A header's description is the loop-header summary of [REF-1]: for each
//! ultimate root, the entering path shapes, or a known prefix with unknown
//! steps below it. The descriptions of all headers are solved together, from
//! the references alone: no value a place holds is read for them, so a value
//! of a loop never waits on a description that reads it.

use std::collections::{HashMap, HashSet};

use super::graph::Def;
use super::table::{Subscripts, Targets};
use super::types::Named;
use super::values::{Condition, Node, Path, Step, StepKind, TargetPart, ValueId};
use super::{Point, State, StateFailure};
use crate::IrOperation;
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrBlockId, IrConstant, IrInstruction, IrParameterOf, IrPlaceId,
    IrRootId, IrRootKey, IrStep, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedMeasure, CheckedType, IntegerType};
use crate::semantic::place_graph::PlaceId;
use crate::semantic::places::WindowPart;

/// A subscript before it is a value of the state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Offset {
    Ir(IrValueId),
    /// The subscript a loop-carried reference names in one iteration, a
    /// [`TargetPart::Offset`] of its header.
    Carried(ValueId),
}

/// One step of a path before its subscripts are values of the state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Raw {
    Field(u32),
    Payload { variant: u32, field: u32 },
    Deref,
    Index(Offset),
    Page(Offset),
    Range { start: Offset, end: Offset },
    All,
    Measure(CheckedMeasure),
    Part(WindowPart),
    /// The unknown steps of a described place, by their identity.
    Tail(ValueId),
}

impl Raw {
    /// The step of a path below a root; `None` for a referent step, which a
    /// resolution replaces.
    pub(super) const fn of(step: IrStep) -> Option<Self> {
        Some(match step {
            IrStep::Referent => return None,
            IrStep::Field(field) => Self::Field(field),
            IrStep::Payload { variant, field } => Self::Payload { variant, field },
            IrStep::Deref => Self::Deref,
            IrStep::Index { offset, .. } => Self::Index(Offset::Ir(offset)),
            IrStep::Page(offset) => Self::Page(Offset::Ir(offset)),
            IrStep::Range { start, end } => Self::Range {
                start: Offset::Ir(start),
                end: Offset::Ir(end),
            },
            IrStep::All => Self::All,
            IrStep::Measure(measure) => Self::Measure(measure),
        })
    }

    const fn kind(self) -> StepKind {
        match self {
            Self::Field(field) => StepKind::Field(field),
            Self::Payload { variant, field } => StepKind::Payload { variant, field },
            Self::Deref => StepKind::Deref,
            Self::Index(_) => StepKind::Index,
            Self::Page(_) => StepKind::Page,
            Self::Range { .. } => StepKind::Range,
            Self::All => StepKind::All,
            Self::Measure(measure) => StepKind::Measure(measure),
            Self::Part(part) => StepKind::Part(part),
            Self::Tail(_) => StepKind::Tail,
        }
    }

    /// The step's subscripts.
    fn offsets(self) -> Vec<Offset> {
        match self {
            Self::Index(offset) | Self::Page(offset) => vec![offset],
            Self::Range { start, end } => vec![start, end],
            Self::Field(_)
            | Self::Payload { .. }
            | Self::Deref
            | Self::All
            | Self::Measure(_)
            | Self::Part(_)
            | Self::Tail(_) => Vec::new(),
        }
    }

    /// The step of kind `kind` with the subscripts `offsets` gives in order;
    /// `None` for unknown steps, which no shape is rebuilt with.
    fn from_kind(kind: StepKind, offsets: &mut impl Iterator<Item = Offset>) -> Option<Self> {
        Some(match kind {
            StepKind::Field(field) => Self::Field(field),
            StepKind::Payload { variant, field } => Self::Payload { variant, field },
            StepKind::Deref => Self::Deref,
            StepKind::Index => Self::Index(offsets.next()?),
            StepKind::Page => Self::Page(offsets.next()?),
            StepKind::Range => Self::Range {
                start: offsets.next()?,
                end: offsets.next()?,
            },
            StepKind::All => Self::All,
            StepKind::Measure(measure) => Self::Measure(measure),
            StepKind::Part(part) => Self::Part(part),
            StepKind::Tail => return None,
        })
    }
}

pub(super) type RawPath = Vec<Raw>;

/// One place: a root and the path below it.
pub(super) type Target = (IrRootId, RawPath);

/// Where a named place begins.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum From {
    Root(IrRootId),
    /// The place the reference of this value names.
    Reference(ValueId),
}

/// The place, or the places one of which, a construct names: the steps
/// `below` where it begins.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Naming {
    from: From,
    below: RawPath,
}

/// What selects one of several places.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Selector {
    /// The arm the join at this block was reached by.
    Join(usize),
    /// Which described place the header content names.
    Header(IrValueId),
}

/// A naming resolved up to its first selection.
enum Head {
    Place(Target),
    Split { by: Selector, arms: Vec<Naming> },
}

/// What a reference's own value says of the place it names, one step back.
enum Origin {
    Storage(IrRootId),
    /// The place it was formed from, or that of the variable it was read
    /// from.
    Formed(Naming),
    /// The reference each arm of a join gives.
    Joined { block: usize, arms: Vec<ValueId> },
    /// A loop header's described places.
    Described { content: IrValueId, places: Vec<Target> },
}

/// The places a construct names in the state's graph.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Placed {
    /// The places with a path, with what the first of them names; the others
    /// name the same to every step below ([`super::types::Types::one_referent`]).
    pub(super) node: Option<(PlaceId, Named)>,
    /// The roots of the places with none.
    pub(super) unresolved: Vec<IrRootId>,
}

/// How the values at the places of a reference become one value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Folded {
    /// What the place a join's arm names holds: a selection by arm.
    Read,
    /// What a write leaves at a path: a value under the condition that the
    /// write's place is the one that arm names [STATE-3]. Where some arm
    /// gives this value, the new content's own aggregate, it is the whole
    /// write's, since each part below it is looked up on its own.
    Write(ValueId),
}

/// What a reader does with the places of one arm, one for each naming.
type Each<'e, S> = &'e mut dyn FnMut(&mut S, &[Target]) -> Result<Option<ValueId>, StateFailure>;

/// Every loop header's described places, by its content; `None` for one
/// whose places are not known.
pub(super) type Descriptions = HashMap<IrValueId, Option<Vec<Target>>>;

/// One subscript of a shape: the one every path of the shape gives, where
/// the loop keeps it.
#[derive(Clone, Copy, Debug)]
struct Slot {
    offset: Option<Offset>,
    named: Option<Named>,
}

/// The shapes of a set of paths, in the order they were first given, each
/// with its subscripts.
#[derive(Default)]
struct Shapes {
    order: Vec<(IrRootId, Vec<StepKind>)>,
    slots: HashMap<(IrRootId, Vec<StepKind>), Vec<Slot>>,
}

/// One loop header's reference while the descriptions are solved.
struct Carried {
    content: IrValueId,
    header: usize,
    entering: Vec<ValueId>,
    continuing: Vec<ValueId>,
    /// What the backedges gave in any round, `None` once one gave a place
    /// not known.
    added: Option<Shapes>,
}

impl State<'_> {
    /// The place the first `keep` steps of `place` name at `point`; `None`
    /// where they name none known.
    pub(super) fn place_naming(&mut self, place: IrPlaceId, point: Point, keep: usize) -> Result<Option<Naming>, StateFailure> {
        let form = self.form;
        let ir_place = form
            .analysis
            .places
            .get(place.index())
            .ok_or_else(|| StateFailure(format!("place {} is outside the table", place.0)))?;
        let key = form
            .analysis
            .roots
            .get(ir_place.base.index())
            .ok_or_else(|| StateFailure(format!("root {} is outside the table", ir_place.base.0)))?
            .key;
        let steps = &ir_place.steps[..keep.min(ir_place.steps.len())];
        let (from, steps) = match key {
            // A storage base reaches itself; no value selects among others.
            IrRootKey::Storage(_) => {
                if ir_place.possible_roots.iter().any(|root| *root != ir_place.base) {
                    return Ok(None);
                }
                (From::Root(ir_place.base), steps)
            }
            IrRootKey::Holder(_) => match steps.split_first() {
                None => (From::Root(ir_place.base), steps),
                Some((IrStep::Referent, below)) => {
                    let Some(content) = self.content_at(ir_place.base, point) else {
                        return Ok(None);
                    };
                    (From::Reference(self.class(content)?), below)
                }
                Some(_) => return Ok(None),
            },
        };
        Ok(steps
            .iter()
            .map(|step| Raw::of(*step))
            .collect::<Option<RawPath>>()
            .map(|below| Naming { from, below }))
    }

    /// The place the path value `value` names, or the place a read gave the
    /// value from.
    pub(super) fn naming_of(&mut self, value: IrValueId) -> Result<Option<Naming>, StateFailure> {
        let form = self.form;
        let named = match self.graph.defs.get(value.index()).copied().flatten() {
            Some(Def::Instruction { block, index }) => match &form.blocks[block].instructions[index] {
                IrInstruction::Analysis(
                    IrAnalysisInstruction::Borrow { place, .. }
                    | IrAnalysisInstruction::Read { place, .. }
                    | IrAnalysisInstruction::Take { place, .. },
                ) => {
                    let ir_place = &form.analysis.places[place.index()];
                    let holder = matches!(form.analysis.roots[ir_place.base.index()].key, IrRootKey::Holder(_));
                    let point = Point::at(block, index)?;
                    if !holder || !ir_place.steps.is_empty() {
                        return self.place_naming(*place, point, usize::MAX);
                    }
                    self.content_at(ir_place.base, point)
                }
                _ => None,
            },
            Some(Def::Parameter { .. }) => Some(value),
            None => None,
        };
        Ok(match named {
            Some(named) => Some(self.naming_by(named)?),
            None => None,
        })
    }

    /// The place the reference `reference` carries, a reference variable's
    /// content or a path value, names.
    pub(super) fn naming_by(&mut self, reference: IrValueId) -> Result<Naming, StateFailure> {
        Ok(Naming {
            from: From::Reference(self.class(reference)?),
            below: Vec::new(),
        })
    }

    /// The place the argument at `position` names.
    pub(super) fn argument_naming(&mut self, call: &IrAnalysisCall, position: usize) -> Result<Option<Naming>, StateFailure> {
        match call.arguments.get(position) {
            Some(argument) => self.naming_of(argument.value),
            None => Ok(None),
        }
    }

    /// `naming` resolved up to its first selection; `None` where its place
    /// is not known.
    fn head(&mut self, naming: &Naming) -> Result<Option<Head>, StateFailure> {
        let mut naming = naming.clone();
        loop {
            let value = match naming.from {
                From::Root(root) => return Ok(Some(Head::Place((root, naming.below)))),
                From::Reference(value) => value,
            };
            match self.origin(value)? {
                None => return Ok(None),
                Some(Origin::Storage(root)) => return Ok(Some(Head::Place((root, naming.below)))),
                Some(Origin::Formed(mut above)) => {
                    above.below.append(&mut naming.below);
                    naming = above;
                }
                Some(Origin::Joined { block, arms }) => {
                    return Ok(Some(Head::Split {
                        by: Selector::Join(block),
                        arms: arms
                            .into_iter()
                            .map(|arm| Naming {
                                from: From::Reference(arm),
                                below: naming.below.clone(),
                            })
                            .collect(),
                    }));
                }
                Some(Origin::Described { content, places }) => {
                    let mut arms = places
                        .into_iter()
                        .map(|(root, mut below)| {
                            below.extend_from_slice(&naming.below);
                            Naming {
                                from: From::Root(root),
                                below,
                            }
                        })
                        .collect::<Vec<_>>();
                    if arms.len() == 1
                        && let Some(only) = arms.pop()
                    {
                        naming = only;
                        continue;
                    }
                    return Ok(Some(Head::Split {
                        by: Selector::Header(content),
                        arms,
                    }));
                }
            }
        }
    }

    /// Where the place the reference of value `value` names comes from;
    /// `None` where nothing says.
    fn origin(&mut self, value: ValueId) -> Result<Option<Origin>, StateFailure> {
        self.parts += 1;
        Ok(match self.values.node(value).clone() {
            // An incoming reference names the storage its parameter root
            // stands for.
            Node::Entry { root, path } if path.is_empty() => {
                let IrRootKey::Holder(binding) = self.form.analysis.roots[root.index()].key else {
                    return Ok(None);
                };
                self.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
                    .map(Origin::Storage)
            }
            // A formation names its place as it stood there, and a copy
            // what the variable it reads named there.
            Node::Opaque(formed) => self.formed_naming(formed)?.map(Origin::Formed),
            Node::Select { join, arms } => Some(Origin::Joined {
                block: join.index(),
                arms,
            }),
            Node::Header { content, path } if path.is_empty() => {
                self.described(content)?.map(|places| Origin::Described { content, places })
            }
            _ => None,
        })
    }

    /// The places `naming` names as one node, its subscripts as `subscripts`
    /// gives them; `None` where one is not known.
    pub(super) fn named_node(&mut self, naming: &Naming, subscripts: Subscripts) -> Result<Option<Placed>, StateFailure> {
        let from = match naming.from {
            From::Root(root) => Some(self.root_node(root)?),
            From::Reference(value) => self.reference_node(value, subscripts)?,
        };
        let Some(from) = from.filter(|from| from.node.is_some() || !from.unresolved.is_empty()) else {
            return Ok(None);
        };
        self.below_node(from, &naming.below, subscripts).map(Some)
    }

    /// The storage of `root`, which has no path where the root is a
    /// reference variable.
    fn root_node(&mut self, root: IrRootId) -> Result<Placed, StateFailure> {
        Ok(match self.root_named(root)? {
            Some(named) => Placed {
                node: Some((self.places.root(root), named)),
                unresolved: Vec::new(),
            },
            None => Placed {
                node: None,
                unresolved: vec![root],
            },
        })
    }

    /// The places the reference of value `value` names: a node per value,
    /// so the arms of a join share the node each was formed from.
    fn reference_node(&mut self, value: ValueId, subscripts: Subscripts) -> Result<Option<Placed>, StateFailure> {
        if let Some(known) = self.reference_nodes.get(&(value, subscripts)) {
            return Ok(known.clone());
        }
        let placed = match self.origin(value)? {
            None => None,
            Some(Origin::Storage(root)) => Some(self.root_node(root)?),
            Some(Origin::Formed(above)) => self.named_node(&above, subscripts)?,
            Some(Origin::Joined { arms, .. }) => {
                let mut placed = Vec::with_capacity(arms.len());
                for arm in arms {
                    placed.push(self.reference_node(arm, subscripts)?);
                }
                self.joined_node(placed)?
            }
            Some(Origin::Described { places, .. }) => {
                let mut placed = Vec::with_capacity(places.len());
                for (root, below) in places {
                    let root = self.root_node(root)?;
                    placed.push(Some(self.below_node(root, &below, subscripts)?));
                }
                self.joined_node(placed)?
            }
        };
        self.reference_nodes.insert((value, subscripts), placed.clone());
        Ok(placed)
    }

    /// The places of each of `arms`; `None` where one is not known. Every arm
    /// names what the reference's one type says.
    fn joined_node(&mut self, arms: Vec<Option<Placed>>) -> Result<Option<Placed>, StateFailure> {
        let Some(arms) = arms.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        let mut nodes = Vec::with_capacity(arms.len());
        let mut unresolved = Vec::new();
        let mut names = None;
        for arm in arms {
            for root in arm.unresolved {
                if !unresolved.contains(&root) {
                    unresolved.push(root);
                }
            }
            let Some((node, named)) = arm.node else {
                continue;
            };
            if !self.types.one_referent(*names.get_or_insert(named), named) {
                return Err(StateFailure(format!(
                    "a joined reference names {names:?} in one arm and {named:?} in another"
                )));
            }
            nodes.push(node);
        }
        Ok(Some(Placed {
            node: self.places.join(nodes).zip(names),
            unresolved,
        }))
    }

    /// The places at `below` those of `from`.
    pub(super) fn below_node(&mut self, mut from: Placed, below: &[Raw], subscripts: Subscripts) -> Result<Placed, StateFailure> {
        if let Some((node, named)) = &mut from.node {
            for raw in below {
                let (step, under) = self.convert_step(*named, *raw, subscripts, None)?;
                (*node, *named) = (self.places.step(*node, step), under);
            }
        }
        Ok(from)
    }

    /// The place a formation or a copy of a reference variable names.
    fn formed_naming(&mut self, formed: IrValueId) -> Result<Option<Naming>, StateFailure> {
        match self.graph.defs.get(formed.index()).copied().flatten() {
            Some(Def::Instruction { block, index }) => {
                match &self.form.blocks[block].instructions[index] {
                    IrInstruction::Analysis(
                        IrAnalysisInstruction::Borrow { .. }
                        | IrAnalysisInstruction::Read { .. }
                        | IrAnalysisInstruction::Take { .. },
                    ) => self.naming_of(formed),
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// Every distinct place `naming` may name, `None` where one is not known.
    #[cfg(test)]
    pub(super) fn targets(&mut self, naming: &Naming) -> Result<Targets, StateFailure> {
        Ok(self
            .named_places(naming.clone(), None)?
            .filter(|targets| !targets.is_empty()))
    }

    /// Every distinct place `naming` may name, the ones the header content
    /// `own` itself names left out.
    fn named_places(&mut self, naming: Naming, own: Option<IrValueId>) -> Result<Targets, StateFailure> {
        let mut found = Vec::new();
        let mut kept = HashSet::new();
        let mut visited = HashSet::new();
        let mut pending = vec![naming];
        while let Some(naming) = pending.pop() {
            if !visited.insert(naming.clone()) {
                continue;
            }
            if let From::Reference(value) = naming.from
                && naming.below.is_empty()
                && let Node::Header { content, path } = self.values.node(value)
                && path.is_empty()
                && own == Some(*content)
            {
                continue;
            }
            match self.head(&naming)? {
                None => return Ok(None),
                Some(Head::Place(target)) => {
                    if kept.insert(target.clone()) {
                        found.push(target);
                    }
                }
                Some(Head::Split { arms, .. }) => pending.extend(arms.into_iter().rev()),
            }
        }
        Ok(Some(found))
    }

    /// The one place `naming` names; `None` where it names several, or none
    /// known.
    #[cfg(test)]
    pub(super) fn single_target(&mut self, naming: &Naming) -> Result<Option<Target>, StateFailure> {
        let Some(targets) = self.targets(naming)? else {
            return Ok(None);
        };
        let mut targets = targets.into_iter();
        Ok(targets.next().filter(|_| targets.next().is_none()))
    }

    /// The place each of `namings` names, where no selection decides one.
    pub(super) fn placed(&mut self, namings: &[Naming]) -> Result<Option<Vec<Target>>, StateFailure> {
        let mut targets = Vec::with_capacity(namings.len());
        for naming in namings {
            match self.head(naming)? {
                Some(Head::Place(target)) => targets.push(target),
                _ => return Ok(None),
            }
        }
        Ok(Some(targets))
    }

    /// The value `each` gives at the places `namings` name, by what selects
    /// them: two namings a join or a header selects among name the places of
    /// one arm. `None` where `each` gives none at one of them, or one is not
    /// known.
    pub(super) fn fold(
        &mut self,
        namings: Vec<Naming>,
        folded: Folded,
        each: Each<'_, Self>,
    ) -> Result<Option<ValueId>, StateFailure> {
        self.fold_within(namings, folded, each, &mut HashMap::new())
    }

    fn fold_within(
        &mut self,
        namings: Vec<Naming>,
        folded: Folded,
        each: Each<'_, Self>,
        known: &mut HashMap<Vec<Naming>, Option<ValueId>>,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Some(value) = known.get(&namings) {
            return Ok(*value);
        }
        let mut heads = Vec::with_capacity(namings.len());
        for naming in &namings {
            match self.head(naming)? {
                Some(head) => heads.push(head),
                None => return Ok(None),
            }
        }
        // The latest selection is decided first: an arm of it may name an
        // earlier one, and never the other way round.
        let latest = heads
            .iter()
            .filter_map(|head| match head {
                Head::Split { by, arms } => Some((*by, arms.len())),
                Head::Place(_) => None,
            })
            .max_by_key(|(by, _)| self.selected_at(*by));
        let value = match latest {
            None => {
                let targets = heads
                    .into_iter()
                    .filter_map(|head| match head {
                        Head::Place(target) => Some(target),
                        Head::Split { .. } => None,
                    })
                    .collect::<Vec<_>>();
                each(self, &targets)?
            }
            Some((selector, arms)) => {
                let mut values = Vec::with_capacity(arms);
                for arm in 0..arms {
                    let chosen = namings
                        .iter()
                        .zip(&heads)
                        .map(|(naming, head)| match head {
                            Head::Split { by, arms } if *by == selector => arms[arm].clone(),
                            _ => naming.clone(),
                        })
                        .collect();
                    match self.fold_within(chosen, folded, &mut *each, known)? {
                        Some(value) => values.push(value),
                        None => break,
                    }
                }
                if values.len() == arms && arms != 0 {
                    Some(self.chosen(selector, values, folded)?)
                } else {
                    None
                }
            }
        };
        known.insert(namings, value);
        Ok(value)
    }

    /// Where a selection is made, a later one greater.
    fn selected_at(&self, selector: Selector) -> (usize, u32) {
        let (block, content) = match selector {
            Selector::Join(block) => (Some(block), 0),
            Selector::Header(content) => (
                self.definition_block(content).map(IrBlockId::index),
                content.0,
            ),
        };
        (block.and_then(|block| self.graph.rank(block)).unwrap_or(0), content)
    }

    /// The value of the arm `selector` selects.
    fn chosen(&mut self, selector: Selector, values: Vec<ValueId>, folded: Folded) -> Result<ValueId, StateFailure> {
        if let Folded::Write(aggregate) = folded
            && values.contains(&aggregate)
        {
            return Ok(aggregate);
        }
        let named = values.iter().find_map(|value| self.values.named(*value));
        if let (Selector::Join(block), Folded::Read) = (selector, folded) {
            let value = self.select(block, values.clone())?;
            self.note_chosen(value, &values, named)?;
            return Ok(value);
        }
        let mut arms = values.iter().copied().enumerate().rev();
        let Some((_, mut value)) = arms.next() else {
            return Err(StateFailure("a selection has no arm".to_owned()));
        };
        for (arm, then) in arms {
            let condition = match selector {
                Selector::Join(block) => Condition::Taken {
                    join: IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?),
                    arm,
                },
                Selector::Header(content) => {
                    let choice = self.values.intern(Node::Target {
                        content,
                        part: TargetPart::Choice,
                    });
                    let number = self.values.intern(Node::Constant(arm as i128));
                    for value in [choice, number] {
                        self.values.note_type(value, CheckedType::Integer(IntegerType::U64))?;
                    }
                    Condition::Equal(choice, number)
                }
            };
            value = self.cond(vec![condition], then, value);
            self.note_chosen(value, &values, named)?;
        }
        Ok(value)
    }

    /// Records what a value formed of `arms` is read at.
    fn note_chosen(&mut self, value: ValueId, arms: &[ValueId], named: Option<Named>) -> Result<(), StateFailure> {
        match named {
            Some(named) if !arms.contains(&value) => self.values.note_named(value, named),
            _ => Ok(()),
        }
    }

    /// The path of the place `target` with its subscripts' values.
    pub(super) fn target_path(&mut self, (root, raw): &Target) -> Result<Option<Path>, StateFailure> {
        let start = self.root_named(*root)?;
        self.convert(start, raw, None)
    }

    /// The value at `below` the place `naming` names, as the place's root
    /// stands at `at`.
    pub(super) fn held(&mut self, naming: Naming, at: Point, below: &[Step]) -> Result<Option<ValueId>, StateFailure> {
        self.fold(vec![naming], Folded::Read, &mut |state, targets| {
            let [target] = targets else {
                return Ok(None);
            };
            let Some(mut path) = state.target_path(target)? else {
                return Ok(None);
            };
            path.extend_from_slice(below);
            state.value_at(at, target.0, &path)
        })
    }

    /// The checked type of the value at the place `naming` names, the same
    /// at each place a reference may name.
    pub(super) fn naming_type(&mut self, naming: &Naming) -> Result<Option<CheckedType>, StateFailure> {
        Ok(self
            .named_node(naming, Subscripts::Unspecified)?
            .and_then(|placed| placed.node)
            .and_then(|(_, named)| named.ty()))
    }

    /// The places the reference whose loop-header content is `content` may
    /// name in one iteration, one of which it names.
    fn described(&mut self, content: IrValueId) -> Result<Option<Vec<Target>>, StateFailure> {
        if self.descriptions.is_none() {
            self.describe_headers()?;
        }
        Ok(self
            .descriptions
            .as_ref()
            .and_then(|descriptions| descriptions.get(&content))
            .cloned()
            .flatten())
    }

    /// Solves every loop header's description together [REF-1]: each round
    /// reads what the headers' backedges and entering edges give under the
    /// descriptions of the round before, until none changes. A header keeps
    /// what its backedges gave, which only grows, and reads what enters it
    /// anew, so an inner loop follows its outer loop's description without
    /// being solved again from its start.
    fn describe_headers(&mut self) -> Result<(), StateFailure> {
        let mut carried = self.carried_references()?;
        self.descriptions = Some(
            carried
                .iter()
                .map(|carried| (carried.content, Some(Vec::new())))
                .collect(),
        );
        loop {
            #[cfg(test)]
            {
                self.description_rounds += 1;
            }
            let mut next = Descriptions::new();
            for reference in &mut carried {
                let described = self.describe(reference)?;
                next.insert(reference.content, described);
            }
            if self.descriptions.as_ref() == Some(&next) {
                return Ok(());
            }
            self.descriptions = Some(next);
        }
    }

    /// Each reference variable a loop may rebind, at the loop's header, in
    /// reverse postorder.
    fn carried_references(&mut self) -> Result<Vec<Carried>, StateFailure> {
        let form = self.form;
        let mut carried = Vec::new();
        for header in self.graph.order.clone() {
            if !self.graph.is_header(header) {
                continue;
            }
            for (slot, (content, _)) in form.blocks[header].parameters.iter().enumerate() {
                let Some(IrParameterOf::Content(root)) = form.blocks[header].parameter_roles.get(slot).map(|role| role.of) else {
                    continue;
                };
                if !matches!(form.analysis.roots[root.index()].key, IrRootKey::Holder(_)) {
                    continue;
                }
                let class = self.class(*content)?;
                if !matches!(self.values.node(class), Node::Header { content: own, path } if own == content && path.is_empty()) {
                    continue;
                }
                let mut entering = Vec::new();
                let mut continuing = Vec::new();
                for edge in self.graph.incoming[header].clone() {
                    if !self.graph.reachable(edge.from) {
                        continue;
                    }
                    let argument = *edge.arguments.get(slot).ok_or_else(|| {
                        StateFailure(format!("a jump to block {header} lacks an argument"))
                    })?;
                    let argument = self.class(argument)?;
                    if edge.back {
                        continuing.push(argument);
                    } else {
                        entering.push(argument);
                    }
                }
                carried.push(Carried {
                    content: *content,
                    header,
                    entering,
                    continuing,
                    added: Some(Shapes::default()),
                });
            }
        }
        Ok(carried)
    }

    /// One round's description of `reference`.
    fn describe(&mut self, reference: &mut Carried) -> Result<Option<Vec<Target>>, StateFailure> {
        let mut entering = Shapes::default();
        #[cfg(test)]
        let mut entered = HashSet::new();
        for value in reference.entering.clone() {
            let Some(targets) = self.contributed(value, reference.content)? else {
                return Ok(None);
            };
            for target in targets {
                #[cfg(test)]
                entered.insert(target.clone());
                self.shape(reference.header, target, &mut entering);
            }
        }
        for value in reference.continuing.clone() {
            let Some(targets) = self.contributed(value, reference.content)? else {
                reference.added = None;
                break;
            };
            if let Some(added) = &mut reference.added {
                for target in targets {
                    self.shape(reference.header, target, added);
                }
            }
        }
        let Some(added) = &reference.added else {
            return Ok(None);
        };
        let mut roots: Vec<IrRootId> = Vec::new();
        for (root, _) in entering.order.iter().chain(&added.order) {
            if !roots.contains(root) {
                roots.push(*root);
            }
        }
        let mut described = Vec::new();
        for root in roots {
            match self.describe_root(reference.content, root, &entering, added)? {
                Some(places) => described.extend(places.into_iter().map(|path| (root, path))),
                None => return Ok(None),
            }
        }
        #[cfg(test)]
        for root in described.iter().map(|(root, _)| *root).collect::<HashSet<_>>() {
            let count = |shapes: &Shapes| shapes.order.iter().filter(|(at, _)| *at == root).count();
            let seeds = if count(&entering) > 0 { &entering } else { added };
            crate::semantic::kernel::derive::census::header(
                (reference.content.0, root.index()),
                crate::semantic::kernel::derive::census::HeaderPaths {
                    shapes: count(seeds),
                    entering: entered.iter().filter(|(at, _)| *at == root).count(),
                    described: described.iter().filter(|(at, _)| *at == root).count(),
                },
            );
        }
        Ok(Some(described))
    }

    /// Counts the distinct places each reference holder names at each of its
    /// loop headers, through their descriptions, and at each ordinary join
    /// (#1751).
    #[cfg(test)]
    pub(crate) fn census_paths(&mut self) -> Result<(), StateFailure> {
        use crate::semantic::kernel::derive::census;
        if self.descriptions.is_none() {
            self.describe_headers()?;
        }
        let form = self.form;
        for block in self.graph.order.clone() {
            if self.graph.is_header(block) || self.graph.incoming[block].len() < 2 {
                continue;
            }
            for (slot, (content, _)) in form.blocks[block].parameters.iter().enumerate() {
                let Some(IrParameterOf::Content(root)) = form.blocks[block].parameter_roles.get(slot).map(|role| role.of) else {
                    continue;
                };
                if !matches!(form.analysis.roots[root.index()].key, IrRootKey::Holder(_)) {
                    continue;
                }
                let value = self.class(*content)?;
                let naming = Naming {
                    from: From::Reference(value),
                    below: Vec::new(),
                };
                if let Some(targets) = self.named_places(naming, None)? {
                    let mut per_root = HashMap::new();
                    for (root, _) in targets {
                        *per_root.entry(root).or_insert(0_usize) += 1;
                    }
                    per_root.into_values().for_each(census::join);
                }
            }
        }
        Ok(())
    }

    /// The places an edge into the header of `own` gives its reference; a
    /// reference the iteration kept gives none.
    fn contributed(&mut self, value: ValueId, own: IrValueId) -> Result<Targets, StateFailure> {
        self.named_places(
            Naming {
                from: From::Reference(value),
                below: Vec::new(),
            },
            Some(own),
        )
    }

    /// Adds `target`'s shape to `shapes`, unknown steps ending it.
    fn shape(&self, header: usize, (root, mut raw): Target, shapes: &mut Shapes) {
        if let Some(tail) = raw.iter().position(|step| matches!(step, Raw::Tail(_))) {
            raw.truncate(tail + 1);
        }
        let kinds = raw.iter().map(|step| step.kind()).collect::<Vec<_>>();
        let slots = raw
            .iter()
            .flat_map(|step| step.offsets())
            .map(|offset| self.captured(offset))
            .map(|offset| Slot {
                offset: (!self.offset_varies(header, offset)).then_some(offset),
                named: match offset {
                    Offset::Ir(value) => self.value_type(value).map(Named::Value),
                    Offset::Carried(value) => self.values.named(value),
                },
            })
            .collect::<Vec<_>>();
        let key = (root, kinds);
        match shapes.slots.get_mut(&key) {
            Some(known) => {
                for (known, new) in known.iter_mut().zip(slots) {
                    *known = self.common(*known, new);
                }
            }
            None => {
                shapes.order.push(key.clone());
                shapes.slots.insert(key, slots);
            }
        }
    }

    /// `offset`, a read of a whole variable given as the content it reads:
    /// each read of a variable the loop leaves alone is one subscript, and
    /// a content the loop gives is defined in it [REF-1].
    fn captured(&self, offset: Offset) -> Offset {
        let form = self.form;
        let Offset::Ir(value) = offset else {
            return offset;
        };
        let Some(Def::Instruction { block, index }) = self.graph.defs.get(value.index()).copied().flatten() else {
            return offset;
        };
        let IrInstruction::Analysis(IrAnalysisInstruction::Read { place, .. }) = &form.blocks[block].instructions[index] else {
            return offset;
        };
        let place = &form.analysis.places[place.index()];
        let whole = place.steps.is_empty()
            && matches!(form.analysis.roots[place.base.index()].key, IrRootKey::Storage(_))
            && place.possible_roots.iter().all(|root| *root == place.base);
        if !whole {
            return offset;
        }
        self.graph
            .content_at(form, place.base, block, index)
            .map_or(offset, Offset::Ir)
    }

    /// The one subscript both slots give, where they give one.
    fn common(&self, left: Slot, right: Slot) -> Slot {
        let same = match (left.offset, right.offset) {
            (Some(Offset::Ir(one)), Some(Offset::Ir(other))) => {
                one == other || self.literal(one).is_some_and(|literal| self.literal(other) == Some(literal))
            }
            (Some(one), Some(other)) => one == other,
            _ => false,
        };
        Slot {
            offset: left.offset.filter(|_| same),
            named: left.named.or(right.named),
        }
    }

    /// The integer literal that defines `value`: one value wherever the
    /// function writes it.
    fn literal(&self, value: IrValueId) -> Option<&IrConstant> {
        let Some(Def::Instruction { block, index }) = self.graph.defs.get(value.index()).copied().flatten() else {
            return None;
        };
        match &self.form.blocks[block].instructions[index] {
            IrInstruction::Define {
                operation: IrOperation::Constant(constant @ IrConstant::Integer { .. }),
                ..
            } => Some(constant),
            _ => None,
        }
    }

    /// Whether `offset` may differ between two iterations of `header`'s loop:
    /// a block of the loop defines it.
    fn offset_varies(&self, header: usize, offset: Offset) -> bool {
        let value = match offset {
            Offset::Ir(value) => {
                if self.literal(value).is_some() {
                    return false;
                }
                value
            }
            Offset::Carried(identity) => match self.values.node(identity) {
                Node::Target { content, .. } => *content,
                _ => return true,
            },
        };
        self.definition_block(value)
            .is_none_or(|block| self.graph.bodies[header].contains(&block.index()))
    }

    /// The places below `root` a header's reference may name: the entering
    /// shapes while the backedges give no other, and otherwise their longest
    /// common prefix with unknown steps below it. A root only the backedges
    /// give takes its one shape as the entering one. `None` where nothing
    /// says what the unknown steps end at.
    fn describe_root(
        &mut self,
        content: IrValueId,
        root: IrRootId,
        entering: &Shapes,
        added: &Shapes,
    ) -> Result<Option<Vec<RawPath>>, StateFailure> {
        let seeds = if entering.order.iter().any(|(at, _)| *at == root) {
            entering
        } else {
            added
        };
        let mut shapes = seeds
            .order
            .iter()
            .filter(|(at, _)| *at == root)
            .map(|key| (key.1.clone(), seeds.slots[key].clone()))
            .collect::<Vec<_>>();
        let mut fixed = std::ptr::eq(seeds, entering) || shapes.len() == 1;
        for key in added.order.iter().filter(|(at, _)| *at == root) {
            let slots = &added.slots[key];
            match shapes.iter_mut().find(|(kinds, _)| *kinds == key.1) {
                Some((_, known)) => {
                    for (known, new) in known.iter_mut().zip(slots) {
                        *known = self.common(*known, *new);
                    }
                }
                None => {
                    fixed = false;
                    shapes.push((key.1.clone(), slots.clone()));
                }
            }
        }
        // Another reference's unknown steps are absorbed by this one's.
        fixed &= shapes.iter().all(|(kinds, _)| !kinds.contains(&StepKind::Tail));
        if fixed {
            let mut places = Vec::with_capacity(shapes.len());
            for (kinds, slots) in shapes {
                let mut offsets = Vec::with_capacity(slots.len());
                // Where each subscript stands: the step that holds it, and
                // which of that step's it is.
                let held = kinds
                    .iter()
                    .enumerate()
                    .flat_map(|(step, kind)| (0..endpoints(*kind)).map(move |endpoint| (step, endpoint)));
                for ((step, endpoint), slot) in held.zip(&slots) {
                    offsets.push(match slot.offset {
                        Some(offset) => offset,
                        None => {
                            let identity = self.values.intern(Node::Target {
                                content,
                                part: TargetPart::Offset {
                                    root,
                                    kinds: kinds[..=step].to_vec(),
                                    endpoint,
                                },
                            });
                            if let Some(named) = slot.named {
                                self.values.note_named(identity, named)?;
                            }
                            Offset::Carried(identity)
                        }
                    });
                }
                places.push(rebuilt(&kinds, offsets)?);
            }
            return Ok(Some(places));
        }
        let Some(named) = self.reference_named(content, &mut HashMap::new())? else {
            return Ok(None);
        };
        let mut prefix: Option<(Vec<StepKind>, Vec<Slot>)> = None;
        for (kinds, slots) in &shapes {
            let (known_kinds, known_slots) = prefix.get_or_insert_with(|| (kinds.clone(), slots.clone()));
            let mut length = 0;
            let mut read = 0;
            while let (Some(known), Some(kind)) = (known_kinds.get(length), kinds.get(length)) {
                let end = read + endpoints(*kind);
                let one = known == kind
                    && *kind != StepKind::Tail
                    && known_slots[read..end]
                        .iter()
                        .zip(&slots[read..end])
                        .all(|(known, slot)| self.common(*known, *slot).offset.is_some());
                if !one {
                    break;
                }
                length += 1;
                read = end;
            }
            known_kinds.truncate(length);
            known_slots.truncate(read);
        }
        let (kinds, slots) = prefix.unwrap_or_default();
        let mut path = rebuilt(&kinds, slots.iter().filter_map(|slot| slot.offset).collect())?;
        let identity = self.values.intern(Node::Target {
            content,
            part: TargetPart::Tail,
        });
        self.values.note_named(identity, named)?;
        path.push(Raw::Tail(identity));
        Ok(Some(vec![path]))
    }
}

/// How many subscripts a step of this kind has.
const fn endpoints(kind: StepKind) -> usize {
    match kind {
        StepKind::Index | StepKind::Page => 1,
        StepKind::Range => 2,
        StepKind::Field(_)
        | StepKind::Payload { .. }
        | StepKind::Deref
        | StepKind::All
        | StepKind::Measure(_)
        | StepKind::Part(_)
        | StepKind::Tail => 0,
    }
}

/// The path of the shape `kinds` with the subscripts `offsets`.
fn rebuilt(kinds: &[StepKind], offsets: Vec<Offset>) -> Result<RawPath, StateFailure> {
    let mut offsets = offsets.into_iter();
    kinds
        .iter()
        .map(|kind| Raw::from_kind(*kind, &mut offsets))
        .collect::<Option<RawPath>>()
        .ok_or_else(|| StateFailure("a described place lacks a subscript".to_owned()))
}
