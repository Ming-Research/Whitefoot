//! The places a reference names [REF-1], from the reference's own value: a
//! parameter's storage, the place a formation borrows, a join's arms, each
//! under the arm it comes from, and a loop header's described places.
//!
//! What a write through a reference leaves is folded over that value
//! ([`State::fold`]), so it is one value per join of the reference, however
//! many paths of the function lead there, and the arms that cannot meet the
//! path asked for are left out. What a place holds is read the same way
//! (`reading`). Where a rule compares places, a reference's are one node of
//! the one graph this state keeps, which holds what their paths share once
//! ([`State::named_node`]).
//!
//! A header's description is the loop-header summary of [REF-1]: for each
//! ultimate root, the one path shape of the places the header's edges give,
//! or a known prefix with unknown steps below it. It is found on a graph of
//! its own ([`PlaceGraph::shared`]), so it lists no path. The descriptions of
//! all headers are solved together, from the references alone: no value a
//! place holds is read for them, so a value of a loop never waits on a
//! description that reads it. The key sets a header's reference depends on are
//! described by the same rule, apart from its places.

use std::collections::{HashMap, HashSet};

use super::graph::Def;
use super::table::Subscripts;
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
use crate::semantic::place_graph::{PlaceGraph, PlaceId};
use crate::semantic::places::WindowPart;

/// A subscript before it is a value of the state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Offset {
    Ir(IrValueId),
    /// A subscript that is a value already: the one a loop-carried reference
    /// names in one iteration, a [`TargetPart::Offset`] of its header, or one
    /// given as the value it captures ([`State::settled`]).
    Value(ValueId),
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
    /// The number of the variant a value holds, which only a read names.
    Tag,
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

    /// The step a read takes, its subscripts values.
    pub(super) const fn given(step: Step) -> Self {
        match step {
            Step::Field(field) => Self::Field(field),
            Step::Payload { variant, field } => Self::Payload { variant, field },
            Step::Deref => Self::Deref,
            Step::Index(value) | Step::Key(value) | Step::Entries(value) => Self::Index(Offset::Value(value)),
            Step::Page(value) => Self::Page(Offset::Value(value)),
            Step::Range { start, end } => Self::Range {
                start: Offset::Value(start),
                end: Offset::Value(end),
            },
            Step::All => Self::All,
            Step::Measure(measure) => Self::Measure(measure),
            Step::Part { part, .. } => Self::Part(part),
            Step::Tag => Self::Tag,
            Step::Tail(identity) => Self::Tail(identity),
        }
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
            Self::Tag => StepKind::Tag,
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
            | Self::Tag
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
            StepKind::Tag => Self::Tag,
            StepKind::Tail => return None,
        })
    }
}

pub(super) type RawPath = Vec<Raw>;

/// One place: a root and the path below it.
pub(super) type Target = (IrRootId, RawPath);

/// Where a named place begins.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum From {
    Root(IrRootId),
    /// The place the reference of this value names.
    Reference(ValueId),
}

/// The place, or the places one of which, a construct names: the steps
/// `below` where it begins.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Naming {
    pub(super) from: From,
    pub(super) below: RawPath,
}

impl Naming {
    /// The place the reference of value `reference` names, the steps `path`
    /// below it.
    pub(super) fn below_reference<'p>(reference: ValueId, path: impl IntoIterator<Item = &'p Step>) -> Self {
        let mut naming = Self {
            from: From::Reference(reference),
            below: Vec::new(),
        };
        naming.extend(path);
        naming
    }

    /// Adds the steps `path` below the place.
    pub(super) fn extend<'p>(&mut self, path: impl IntoIterator<Item = &'p Step>) {
        self.below.extend(path.into_iter().map(|step| Raw::given(*step)));
    }
}

/// What a naming names once its formations are followed.
pub(super) enum Sought {
    Place(Target),
    Several(Asked),
}

/// The places a naming selects one of, below the reference whose value makes
/// the selection.
#[derive(Clone, Debug)]
pub(super) struct Asked {
    /// The selecting reference, and the steps below it as `path` gives them.
    pub(super) naming: Naming,
    pub(super) reference: ValueId,
    /// What the reference names.
    pub(super) start: Named,
    pub(super) path: Path,
    /// The places, and what each of them names.
    pub(super) node: PlaceId,
    pub(super) named: Named,
}

/// What selects one of several places.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Selector {
    /// The arm the join at this block was reached by.
    Join(usize),
    /// Which described place the header content names.
    Header(IrValueId),
}

/// A naming resolved up to its first selection.
pub(super) enum Head {
    Place(Target),
    Split { by: Selector, arms: Vec<Naming> },
}

/// What a reference's own value says of the place it names, one step back.
pub(super) enum Origin {
    Storage(IrRootId),
    /// The place it was formed from, or that of the variable it was read
    /// from.
    Formed(Naming),
    /// The reference each arm of a join gives.
    Joined { block: usize, arms: Vec<ValueId> },
    /// A loop header's described places.
    Described { content: IrValueId, places: Vec<Target> },
}

/// The key sets a reference follows [SHARE-2].
#[derive(Clone, Debug, Default)]
pub(super) struct KeySets {
    /// Where each may lie.
    pub(super) nodes: Vec<PlaceId>,
    /// The subscripts that name them, by which the pages on the way to them
    /// are found.
    pub(super) keys: Vec<IrValueId>,
    /// Those of `nodes` a loop header's description gave, which no subscript
    /// names.
    pub(super) described: Vec<PlaceId>,
}

impl KeySets {
    fn extend(&mut self, other: Self) {
        self.nodes.extend(other.nodes);
        self.keys.extend(other.keys);
        self.described.extend(other.described);
    }

    /// Keeps each once, in the order found.
    fn distinct(&mut self) {
        for nodes in [&mut self.nodes, &mut self.described] {
            let mut kept = HashSet::new();
            nodes.retain(|node| kept.insert(*node));
        }
        let mut kept = HashSet::new();
        self.keys.retain(|key| kept.insert(*key));
    }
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

/// What a write through references leaves at one path of its new content,
/// folded over the places the references name [STATE-3].
pub(super) struct WriteFold<'e> {
    /// The path, as a place.
    pub(super) path: PlaceId,
    /// The new content's own aggregate at the path. Where some arm gives it,
    /// it is the whole write's, since each part below it is looked up on its
    /// own.
    pub(super) aggregate: ValueId,
    /// Whether the path lies above a place the write may write. An arm is
    /// then left out only where no value of its subscripts makes it meet the
    /// path, since the aggregate is named where one does.
    pub(super) above: bool,
    /// The paths written below each place, or none for the place itself.
    pub(super) entries: &'e [RawPath],
}

/// The places of one choice of arms.
pub(super) enum Arm<'a> {
    /// None of them can meet the path.
    Apart,
    /// One for each naming.
    Places(&'a [Target]),
}

/// What a write does with the places of one arm.
type Each<'e, S> = &'e mut dyn FnMut(&mut S, Arm<'_>) -> Result<Option<ValueId>, StateFailure>;

/// Every loop header's described places, by its content; `None` for one
/// whose places are not known.
pub(super) type Descriptions = HashMap<IrValueId, Option<Vec<Target>>>;

/// One subscript of a description: the one every path gives, where the loop
/// keeps it.
#[derive(Clone, Copy, Debug)]
struct Slot {
    offset: Option<Offset>,
    named: Option<Named>,
}

/// What places below one root have in common [REF-1]: their one path shape
/// where `whole`, and otherwise the known prefix of their cover, with the
/// subscripts of its steps in order.
#[derive(Clone, Debug)]
struct Common {
    root: IrRootId,
    kinds: Vec<StepKind>,
    slots: Vec<Slot>,
    whole: bool,
}

/// The static shape of a place: its root and the kinds of its steps [REF-1],
/// unknown steps ending it.
#[cfg(test)]
type Shape = (IrRootId, Vec<StepKind>);

#[cfg(test)]
fn shapes(places: &HashSet<Target>) -> HashSet<Shape> {
    places
        .iter()
        .map(|(root, path)| {
            let known = path.iter().position(|step| matches!(step, Raw::Tail(_)));
            let steps = known.map_or(path.as_slice(), |tail| &path[..=tail]);
            (*root, steps.iter().map(|step| step.kind()).collect())
        })
        .collect()
}

/// What of a loop header's reference a description says.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Of {
    /// The places it may name.
    Places,
    /// The key sets it depends on [SHARE-2].
    KeySets,
}

impl Of {
    /// The identity of a value the description leaves unknown.
    fn part(self, part: TargetPart) -> TargetPart {
        match self {
            Self::Places => part,
            Self::KeySets => TargetPart::KeySet(Box::new(part)),
        }
    }
}

/// One loop header's reference while the descriptions are solved.
struct Carried {
    content: IrValueId,
    header: usize,
    entering: Vec<ValueId>,
    continuing: Vec<ValueId>,
    /// What the backedges gave in any round, `None` once one gave a place
    /// not known.
    added: Option<Vec<Common>>,
    /// The reference variable's root, which the census names.
    #[cfg(test)]
    holder: usize,
    /// The shapes the back edges gave in any round, which the census counts.
    #[cfg(test)]
    carried: HashSet<Shape>,
}

/// The places references name while the description of the header content
/// `own` is formed in one round, their steps as the function gives them. The
/// next round reads other descriptions, so it forms them anew.
struct Formed {
    own: IrValueId,
    graph: PlaceGraph<IrRootId, Raw>,
    /// The places of each reference value, where the reference is taken as it
    /// is and where steps are taken below it: the header's own reference
    /// gives none as it is, since the iteration kept it.
    known: HashMap<(ValueId, bool), Formation>,
}

/// The places a reference value gives a header.
#[derive(Clone, Copy)]
enum Formation {
    /// One of them is not known.
    Unknown,
    /// The header's own reference, or one whose description has no place
    /// yet.
    Nothing,
    Places(PlaceId),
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
    pub(super) fn head(&mut self, naming: &Naming) -> Result<Option<Head>, StateFailure> {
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
    pub(super) fn origin(&mut self, value: ValueId) -> Result<Option<Origin>, StateFailure> {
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
    pub(super) fn root_node(&mut self, root: IrRootId) -> Result<Placed, StateFailure> {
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
    pub(super) fn reference_node(&mut self, value: ValueId, subscripts: Subscripts) -> Result<Option<Placed>, StateFailure> {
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
    pub(super) fn targets(&mut self, naming: &Naming) -> Result<Option<Vec<Target>>, StateFailure> {
        let mut found = Vec::new();
        let mut visited = std::collections::HashSet::new();
        let mut pending = vec![naming.clone()];
        while let Some(naming) = pending.pop() {
            if !visited.insert(naming.clone()) {
                continue;
            }
            match self.head(&naming)? {
                None => return Ok(None),
                Some(Head::Place(target)) => {
                    if !found.contains(&target) {
                        found.push(target);
                    }
                }
                Some(Head::Split { arms, .. }) => pending.extend(arms.into_iter().rev()),
            }
        }
        Ok(Some(found).filter(|targets| !targets.is_empty()))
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

    /// `naming` followed back to the first value that selects among several
    /// places, or to its one place, every subscript given as the value it
    /// captures: two namings of one place through one selection are then
    /// alike, by two keys over one content too. `None` where its place is not
    /// known.
    pub(super) fn settled(&mut self, naming: &Naming) -> Result<Option<Naming>, StateFailure> {
        let mut from = naming.from;
        let mut below = self.by_classes(&naming.below)?;
        loop {
            let From::Reference(value) = from else {
                return Ok(Some(Naming { from, below }));
            };
            let (above, mut steps) = match self.origin(value)? {
                None => return Ok(None),
                Some(Origin::Storage(root)) => (From::Root(root), Vec::new()),
                Some(Origin::Formed(above)) => (above.from, self.by_classes(&above.below)?),
                Some(Origin::Described { mut places, .. }) if places.len() == 1 => match places.pop() {
                    Some((root, steps)) => (From::Root(root), self.by_classes(&steps)?),
                    None => return Ok(None),
                },
                Some(Origin::Joined { .. } | Origin::Described { .. }) => return Ok(Some(Naming { from, below })),
            };
            steps.append(&mut below);
            from = above;
            below = steps;
        }
    }

    /// `steps` with each subscript the value it captures.
    fn by_classes(&mut self, steps: &[Raw]) -> Result<RawPath, StateFailure> {
        let mut class = |offset| match offset {
            Offset::Ir(value) => self.subscript_value(value).map(Offset::Value),
            Offset::Value(_) => Ok(offset),
        };
        steps
            .iter()
            .map(|step| -> Result<Raw, StateFailure> {
                Ok(match *step {
                    Raw::Index(offset) => Raw::Index(class(offset)?),
                    Raw::Page(offset) => Raw::Page(class(offset)?),
                    Raw::Range { start, end } => Raw::Range {
                        start: class(start)?,
                        end: class(end)?,
                    },
                    other => other,
                })
            })
            .collect()
    }

    /// The place, or the places one of which, `naming` names; `None` where
    /// one is not known.
    pub(super) fn sought(&mut self, naming: &Naming) -> Result<Option<Sought>, StateFailure> {
        let Some(naming) = self.settled(naming)? else {
            return Ok(None);
        };
        let reference = match naming.from {
            From::Root(root) => return Ok(Some(Sought::Place((root, naming.below)))),
            From::Reference(value) => value,
        };
        let Some(top) = self.reference_node(reference, Subscripts::Classes)? else {
            return Ok(None);
        };
        let Some((_, start)) = top.node.filter(|_| top.unresolved.is_empty()) else {
            return Ok(None);
        };
        let Some(path) = self.convert(Some(start), &naming.below, None)? else {
            return Ok(None);
        };
        let placed = self.below_node(top, &naming.below, Subscripts::Classes)?;
        Ok(placed.node.map(|(node, named)| {
            Sought::Several(Asked {
                naming,
                reference,
                start,
                path,
                node,
                named,
            })
        }))
    }

    /// The places a write at `entries` below each place of `namings` writes,
    /// or at those places where there is no entry; `None` where one of them
    /// may lie in `root` and is not known, or none lies there.
    pub(super) fn written_nodes(
        &mut self,
        root: IrRootId,
        namings: &[Naming],
        entries: &[RawPath],
    ) -> Result<Option<Vec<PlaceId>>, StateFailure> {
        let mut nodes = Vec::with_capacity(namings.len());
        let mut reached = false;
        for naming in namings {
            let Some(placed) = self.named_node(naming, Subscripts::Classes)? else {
                return Ok(None);
            };
            if placed.unresolved.contains(&root) {
                return Ok(None);
            }
            let Some((node, _)) = placed.node else {
                continue;
            };
            reached |= self.places.roots(node).contains(&root);
            nodes.extend(self.entry_nodes(placed, entries)?);
        }
        Ok(reached.then_some(nodes))
    }

    /// The places at each of `entries` below those of `placed`, or its own
    /// where there is no entry.
    fn entry_nodes(&mut self, placed: Placed, entries: &[RawPath]) -> Result<Vec<PlaceId>, StateFailure> {
        if entries.is_empty() {
            return Ok(placed.node.map(|(node, _)| node).into_iter().collect());
        }
        let mut nodes = Vec::with_capacity(entries.len());
        for entry in entries {
            let below = self.below_node(placed.clone(), entry, Subscripts::Classes)?;
            nodes.extend(below.node.map(|(node, _)| node));
        }
        Ok(nodes)
    }

    /// The value `each` gives at the places `namings` name, by what selects
    /// them: two namings a join or a header selects among name the places of
    /// one arm. `None` where `each` gives none at one of them, one is not
    /// known, or more conditional values are formed than a problem holds
    /// atoms ([`State::over`]).
    ///
    /// A selection none of whose arms can meet the path is decided whole, so
    /// the work grows with the arms that can.
    pub(super) fn fold(
        &mut self,
        namings: Vec<Naming>,
        fold: &WriteFold<'_>,
        each: Each<'_, Self>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut settled = Vec::with_capacity(namings.len());
        for naming in &namings {
            match self.settled(naming)? {
                Some(naming) => settled.push(naming),
                None => return Ok(None),
            }
        }
        self.fold_within(settled, fold, each, &mut HashMap::new())
    }

    fn fold_within(
        &mut self,
        namings: Vec<Naming>,
        fold: &WriteFold<'_>,
        each: Each<'_, Self>,
        known: &mut HashMap<Vec<Naming>, Option<ValueId>>,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Some(value) = known.get(&namings) {
            return Ok(*value);
        }
        let value = if self.apart(&namings, fold)? {
            each(self, Arm::Apart)?
        } else {
            self.fold_arms(&namings, fold, each, known)?
        };
        known.insert(namings, value);
        Ok(value)
    }

    fn fold_arms(
        &mut self,
        namings: &[Naming],
        fold: &WriteFold<'_>,
        each: Each<'_, Self>,
        known: &mut HashMap<Vec<Naming>, Option<ValueId>>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut heads = Vec::with_capacity(namings.len());
        for naming in namings {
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
        let Some((selector, arms)) = latest else {
            let targets = heads
                .into_iter()
                .filter_map(|head| match head {
                    Head::Place(target) => Some(target),
                    Head::Split { .. } => None,
                })
                .collect::<Vec<_>>();
            return each(self, Arm::Places(&targets));
        };
        let mut values = Vec::with_capacity(arms);
        for arm in 0..arms {
            let mut chosen = Vec::with_capacity(namings.len());
            for (naming, head) in namings.iter().zip(&heads) {
                let naming = match head {
                    Head::Split { by, arms } if *by == selector => &arms[arm],
                    _ => naming,
                };
                match self.settled(naming)? {
                    Some(naming) => chosen.push(naming),
                    None => return Ok(None),
                }
            }
            match self.fold_within(chosen, fold, &mut *each, known)? {
                Some(value) if value == fold.aggregate => return Ok(Some(value)),
                Some(value) => values.push(value),
                None => return Ok(None),
            }
            if self.over() {
                return Ok(None);
            }
        }
        if values.is_empty() {
            return Ok(None);
        }
        self.by_conditions(selector, &values, true).map(Some)
    }

    /// Whether no place of `namings` can meet the path of `fold`.
    pub(super) fn apart(&mut self, namings: &[Naming], fold: &WriteFold<'_>) -> Result<bool, StateFailure> {
        if self.lists() {
            return Ok(false);
        }
        let conditions = self.pruned_by(fold.above);
        for naming in namings {
            let Some(placed) = self.named_node(naming, Subscripts::Classes)? else {
                return Ok(false);
            };
            for node in self.entry_nodes(placed, fold.entries)? {
                if self.meets(fold.path, node, conditions) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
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

    /// The value the place of the arm `selector` selects holds.
    pub(super) fn chosen(&mut self, selector: Selector, values: &[ValueId]) -> Result<ValueId, StateFailure> {
        let Selector::Join(block) = selector else {
            return self.by_conditions(selector, values, false);
        };
        let named = values.iter().find_map(|value| self.values.named(*value));
        let value = self.select(block, values.to_vec())?;
        self.note_chosen(value, values, named)?;
        Ok(value)
    }

    /// Each value under the condition that `selector` selects its arm;
    /// `counted` for a write's, which count against the ceiling of the value
    /// they are formed for.
    fn by_conditions(&mut self, selector: Selector, values: &[ValueId], counted: bool) -> Result<ValueId, StateFailure> {
        let named = values.iter().find_map(|value| self.values.named(*value));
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
            value = if counted {
                self.conditional(vec![condition], then, value)
            } else {
                self.cond(vec![condition], then, value)
            };
            self.note_chosen(value, values, named)?;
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
            self.describe_headers(Of::Places)?;
        }
        Ok(self
            .descriptions
            .as_ref()
            .and_then(|descriptions| descriptions.get(&content))
            .cloned()
            .flatten())
    }

    /// The key sets the reference of value `value` follows [SHARE-2]:
    /// those a subscript of the place it was formed from selects entries by,
    /// those of the reference it was formed through, and those each of these
    /// sets was itself reached by. `None` where one is not known.
    pub(super) fn key_sets(&mut self, value: ValueId) -> Result<Option<KeySets>, StateFailure> {
        if let Some(known) = self.key_sets.get(&value) {
            return Ok(known.clone());
        }
        let found = self.key_sets_of(value)?;
        self.key_sets.insert(value, found.clone());
        Ok(found)
    }

    fn key_sets_of(&mut self, value: ValueId) -> Result<Option<KeySets>, StateFailure> {
        let mut found = KeySets::default();
        match self.origin(value)? {
            None => return Ok(None),
            Some(Origin::Storage(_)) => {}
            Some(Origin::Joined { arms, .. }) => {
                for arm in arms {
                    match self.key_sets(arm)? {
                        Some(arm) => found.extend(arm),
                        None => return Ok(None),
                    }
                }
            }
            Some(Origin::Formed(naming)) => {
                let Some((sets, above)) = self.selecting_sets(&naming)? else {
                    return Ok(None);
                };
                for (key, set) in sets {
                    found.keys.push(key);
                    match self.named_node(&set, Subscripts::Classes)? {
                        Some(Placed { node: Some((node, _)), unresolved }) if unresolved.is_empty() => found.nodes.push(node),
                        _ => return Ok(None),
                    }
                }
                for value in above {
                    match self.key_sets(value)? {
                        Some(above) => found.extend(above),
                        None => return Ok(None),
                    }
                }
            }
            Some(Origin::Described { content, .. }) => {
                let Some(described) = self.described_key_sets(content)? else {
                    return Ok(None);
                };
                for (root, below) in described {
                    let root = self.root_node(root)?;
                    match self.below_node(root, &below, Subscripts::Classes)?.node {
                        Some((node, _)) => {
                            found.nodes.push(node);
                            found.described.push(node);
                        }
                        None => return Ok(None),
                    }
                }
            }
        }
        found.distinct();
        Ok(Some(found))
    }

    /// The key sets the place `naming` names was selected by, with those each
    /// was itself reached by, each under the subscript that names it, and the
    /// references whose own sets the place depends on as well: every one it or
    /// a set of it begins at. `None` where a set is not named.
    #[allow(clippy::type_complexity)]
    fn selecting_sets(&mut self, naming: &Naming) -> Result<Option<(Vec<(IrValueId, Naming)>, Vec<ValueId>)>, StateFailure> {
        let (mut sets, mut above) = (Vec::new(), Vec::new());
        let (mut pending, mut noted) = (vec![naming.clone()], HashSet::new());
        while let Some(naming) = pending.pop() {
            let mut keys = Vec::new();
            for raw in &naming.below {
                match raw {
                    Raw::Index(Offset::Ir(key)) => keys.push(*key),
                    // A subscript given as a value names no set the function
                    // defines. The content of a key's bytes is a run, and
                    // selects by none.
                    Raw::Index(Offset::Value(key))
                        if matches!(self.values.named(*key), None | Some(Named::Value(CheckedType::KeySet))) =>
                    {
                        return Ok(None);
                    }
                    _ => {}
                }
            }
            match naming.from {
                From::Reference(value) => above.push(value),
                // The state an atomic statement holds was selected by the
                // key its target names, if any.
                From::Root(root) => keys.extend(self.graph.held_keys.get(&root)),
            }
            for key in keys {
                match self.value_type(key) {
                    Some(CheckedType::KeySet) => {}
                    Some(_) => continue,
                    None => return Ok(None),
                }
                if !noted.insert(key) {
                    continue;
                }
                let Some(set) = self.naming_of(key)? else {
                    return Ok(None);
                };
                sets.push((key, set.clone()));
                pending.push(set);
            }
        }
        Ok(Some((sets, above)))
    }

    /// The key sets the reference whose loop-header content is `content` may
    /// follow in one iteration.
    fn described_key_sets(&mut self, content: IrValueId) -> Result<Option<Vec<Target>>, StateFailure> {
        if self.key_set_descriptions.is_none() {
            self.describe_headers(Of::KeySets)?;
        }
        Ok(self
            .key_set_descriptions
            .as_ref()
            .and_then(|descriptions| descriptions.get(&content))
            .cloned()
            .flatten())
    }

    /// The key sets the references `values` depend on, those the header's own
    /// reference already did left out.
    fn formed_key_sets(&mut self, values: &[ValueId], formed: &mut Formed) -> Result<Formation, StateFailure> {
        let mut nodes = Vec::new();
        let (mut pending, mut visited) = (values.to_vec(), HashSet::new());
        while let Some(value) = pending.pop() {
            if !visited.insert(value)
                || matches!(self.values.node(value), Node::Header { content, path } if *content == formed.own && path.is_empty())
            {
                continue;
            }
            match self.origin(value)? {
                None => return Ok(Formation::Unknown),
                Some(Origin::Storage(_)) => {}
                Some(Origin::Joined { arms, .. }) => pending.extend(arms),
                Some(Origin::Formed(naming)) => {
                    let Some((sets, above)) = self.selecting_sets(&naming)? else {
                        return Ok(Formation::Unknown);
                    };
                    for (_, set) in sets {
                        match self.formed_place(&set, false, formed)? {
                            Formation::Unknown => return Ok(Formation::Unknown),
                            Formation::Nothing => {}
                            Formation::Places(node) => nodes.push(node),
                        }
                    }
                    pending.extend(above);
                }
                Some(Origin::Described { content, .. }) => {
                    let Some(sets) = self.described_key_sets(content)? else {
                        return Ok(Formation::Unknown);
                    };
                    nodes.extend(sets.iter().map(|(root, below)| formed.graph.path(*root, below)));
                }
            }
        }
        Ok(formed.graph.join(nodes).map_or(Formation::Nothing, Formation::Places))
    }

    /// The descriptions of `of` as the last round left them.
    const fn descriptions_of(&mut self, of: Of) -> &mut Option<Descriptions> {
        match of {
            Of::Places => &mut self.descriptions,
            Of::KeySets => &mut self.key_set_descriptions,
        }
    }

    /// Solves every loop header's description together [REF-1]: each round
    /// reads what the headers' backedges and entering edges give under the
    /// descriptions of the round before, until none changes. A header keeps
    /// what its backedges gave, which only grows, and reads what enters it
    /// anew, so an inner loop follows its outer loop's description without
    /// being solved again from its start.
    fn describe_headers(&mut self, of: Of) -> Result<(), StateFailure> {
        let mut carried = self.carried_references()?;
        *self.descriptions_of(of) = Some(
            carried
                .iter()
                .map(|carried| (carried.content, Some(Vec::new())))
                .collect(),
        );
        loop {
            #[cfg(test)]
            {
                self.description_rounds += usize::from(of == Of::Places);
            }
            let mut next = Descriptions::new();
            for reference in &mut carried {
                let described = self.describe(reference, of)?;
                next.insert(reference.content, described);
            }
            let known = self.descriptions_of(of);
            if known.as_ref() == Some(&next) {
                return Ok(());
            }
            *known = Some(next);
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
                    added: Some(Vec::new()),
                    #[cfg(test)]
                    holder: root.index(),
                    #[cfg(test)]
                    carried: HashSet::new(),
                });
            }
        }
        Ok(carried)
    }

    /// One round's description of `reference`: what its entering edges give
    /// and what its backedges gave so far, joined by one rule.
    fn describe(&mut self, reference: &mut Carried, of: Of) -> Result<Option<Vec<Target>>, StateFailure> {
        let mut formed = Formed {
            own: reference.content,
            graph: PlaceGraph::default(),
            known: HashMap::new(),
        };
        let entering = self.given((reference.header, of), &reference.entering, &mut formed)?;
        if entering.is_some()
            && let Some(added) = reference.added.take()
        {
            reference.added = self
                .given((reference.header, of), &reference.continuing, &mut formed)?
                .map(|given| self.common_places(added, given));
        }
        #[cfg(test)]
        {
            self.description_places += formed.known.len() + formed.graph.len();
        }
        let described = match (entering, reference.added.clone()) {
            (Some(entering), Some(added)) => self
                .common_places(entering, added)
                .into_iter()
                .map(|common| self.described_place((reference.content, of), common))
                .collect::<Result<Option<Vec<_>>, _>>()?,
            _ => None,
        };
        #[cfg(test)]
        if of == Of::Places {
            self.census_header(reference, described.as_deref(), &mut formed)?;
        }
        Ok(described)
    }

    /// Counts what enters a header and what its back edges carry before the
    /// header's rule joins them (#1751), or names what it leaves undescribed.
    /// It lists every path, which doubles with each two-way choice, so it
    /// does so only while a census is taken.
    #[cfg(test)]
    fn census_header(
        &mut self,
        reference: &mut Carried,
        described: Option<&[Target]>,
        formed: &mut Formed,
    ) -> Result<(), StateFailure> {
        use crate::semantic::kernel::derive::census;
        if !census::active() {
            return Ok(());
        }
        let (entered, all_enter) = self.listed(&reference.entering, formed)?;
        let entering = shapes(&entered);
        let (carried, _) = self.listed(&reference.continuing, formed)?;
        reference.carried.extend(shapes(&carried));
        let count = |shapes: &HashSet<Shape>, root: IrRootId| shapes.iter().filter(|(at, _)| *at == root).count();
        let content = reference.content.0;
        let Some(described) = described else {
            let why = if !all_enter {
                "entering place unknown"
            } else if reference.added.is_none() {
                "back-edge place unknown"
            } else {
                "root not described"
            };
            let holder = reference.holder;
            let mut roots = entering.iter().map(|(root, _)| *root).collect::<Vec<_>>();
            if reference.added.is_some() {
                roots.extend(reference.carried.iter().map(|(root, _)| *root));
            }
            roots.sort_by_key(|root| root.index());
            roots.dedup();
            let mut unknown = Vec::new();
            for root in roots {
                let carried = match &reference.added {
                    Some(_) if all_enter => count(&reference.carried, root).to_string(),
                    _ => "?".to_owned(),
                };
                unknown.push(format!(
                    "{why}: holder={holder} root={} entering={} carried={carried}",
                    root.index(),
                    count(&entering, root)
                ));
            }
            if unknown.is_empty() {
                unknown.push(format!("{why}: holder={holder} root=?"));
            }
            census::undescribed(content, unknown);
            return Ok(());
        };
        census::undescribed(content, Vec::new());
        for root in described.iter().map(|(root, _)| *root).collect::<HashSet<_>>() {
            let places = |(at, _): &&Target| *at == root;
            census::header(
                (content, root.index()),
                census::HeaderPaths {
                    entering: entered.iter().filter(places).count(),
                    described: described.iter().filter(places).count(),
                    entering_shapes: count(&entering, root),
                    added_shapes: count(&reference.carried, root),
                },
            );
        }
        Ok(())
    }

    /// The places the references `values` name, listed, up to the first that
    /// is not known, and whether all are known.
    #[cfg(test)]
    fn listed(&mut self, values: &[ValueId], formed: &mut Formed) -> Result<(HashSet<Target>, bool), StateFailure> {
        let mut places = HashSet::new();
        for value in values {
            match self.formed_node(*value, true, formed)? {
                Formation::Places(node) => places.extend(formed.graph.paths(node)),
                Formation::Nothing => {}
                Formation::Unknown => return Ok((places, false)),
            }
        }
        Ok((places, true))
    }

    /// Counts the distinct places each reference holder names at each
    /// ordinary join, and has the loop headers described, which counts theirs
    /// (#1751).
    #[cfg(test)]
    pub(crate) fn census_paths(&mut self) -> Result<(), StateFailure> {
        use crate::semantic::kernel::derive::census;
        if self.descriptions.is_none() {
            self.describe_headers(Of::Places)?;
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
                let mut formed = Formed {
                    own: *content,
                    graph: PlaceGraph::default(),
                    known: HashMap::new(),
                };
                let (places, true) = self.listed(&[value], &mut formed)? else {
                    census::unknown_join(root.index());
                    continue;
                };
                let mut per_root = HashMap::new();
                for (root, _) in places {
                    *per_root.entry(root).or_insert(0_usize) += 1;
                }
                per_root.into_values().for_each(census::join);
            }
        }
        Ok(())
    }

    /// What the places the references `values` give the header `header`, or
    /// those of the key sets they depend on, have in common below each root;
    /// `None` where one is not known.
    fn given(
        &mut self,
        (header, of): (usize, Of),
        values: &[ValueId],
        formed: &mut Formed,
    ) -> Result<Option<Vec<Common>>, StateFailure> {
        let found = match of {
            Of::Places => self.all_formed(values, true, formed)?,
            Of::KeySets => self.formed_key_sets(values, formed)?,
        };
        let node = match found {
            Formation::Unknown => return Ok(None),
            Formation::Nothing => return Ok(Some(Vec::new())),
            Formation::Places(node) => node,
        };
        let known = |step: Raw| (!matches!(step, Raw::Tail(_))).then(|| step.kind());
        Ok(Some(
            formed
                .graph
                .shared(node, known)
                .into_iter()
                .map(|shared| {
                    let slots = |step: &Raw| {
                        step.offsets()
                            .into_iter()
                            .map(|offset| self.header_slot(header, offset))
                            .collect::<Vec<_>>()
                    };
                    Common {
                        root: shared.root,
                        kinds: shared.steps.iter().filter_map(|steps| steps.first()).map(|step| step.kind()).collect(),
                        slots: shared
                            .steps
                            .iter()
                            .filter_map(|steps| {
                                steps.iter().map(slots).reduce(|known, new| {
                                    known.into_iter().zip(new).map(|(known, new)| self.common(known, new)).collect()
                                })
                            })
                            .flatten()
                            .collect(),
                        whole: shared.whole,
                    }
                })
                .collect(),
        ))
    }

    /// The places the reference `value` gives the header `formed` is for;
    /// `bare` where no step is taken below it.
    fn formed_node(&mut self, value: ValueId, bare: bool, formed: &mut Formed) -> Result<Formation, StateFailure> {
        if let Some(known) = formed.known.get(&(value, bare)) {
            return Ok(*known);
        }
        let own = matches!(self.values.node(value), Node::Header { content, path } if *content == formed.own && path.is_empty());
        let found = if own && bare {
            Formation::Nothing
        } else {
            match self.origin(value)? {
                None => Formation::Unknown,
                Some(Origin::Storage(root)) => Formation::Places(formed.graph.root(root)),
                Some(Origin::Formed(above)) => self.formed_place(&above, bare, formed)?,
                Some(Origin::Joined { arms, .. }) => self.all_formed(&arms, bare, formed)?,
                Some(Origin::Described { places, .. }) => {
                    let graph = &mut formed.graph;
                    let places = places
                        .iter()
                        .map(|(root, below)| graph.path(*root, below))
                        .collect::<Vec<_>>();
                    graph.join(places).map_or(Formation::Nothing, Formation::Places)
                }
            }
        };
        formed.known.insert((value, bare), found);
        Ok(found)
    }

    /// The places `naming` names, `bare` where no step is taken below them.
    fn formed_place(&mut self, naming: &Naming, bare: bool, formed: &mut Formed) -> Result<Formation, StateFailure> {
        let from = match naming.from {
            From::Root(root) => Formation::Places(formed.graph.root(root)),
            From::Reference(value) => self.formed_node(value, bare && naming.below.is_empty(), formed)?,
        };
        Ok(match from {
            Formation::Places(node) => {
                let graph = &mut formed.graph;
                Formation::Places(naming.below.iter().fold(node, |at, step| graph.step(at, *step)))
            }
            Formation::Unknown | Formation::Nothing => from,
        })
    }

    /// The places of every one of the references `values`.
    fn all_formed(&mut self, values: &[ValueId], bare: bool, formed: &mut Formed) -> Result<Formation, StateFailure> {
        let mut nodes = Vec::with_capacity(values.len());
        for value in values {
            match self.formed_node(*value, bare, formed)? {
                Formation::Unknown => return Ok(Formation::Unknown),
                Formation::Nothing => {}
                Formation::Places(node) => nodes.push(node),
            }
        }
        Ok(formed.graph.join(nodes).map_or(Formation::Nothing, Formation::Places))
    }

    /// What the places of both have in common below each root [REF-1]: one
    /// shape where each has it, and otherwise the longest common prefix of
    /// their steps' kinds.
    fn common_places(&self, mut known: Vec<Common>, given: Vec<Common>) -> Vec<Common> {
        for new in given {
            let Some(old) = known.iter_mut().find(|old| old.root == new.root) else {
                known.push(new);
                continue;
            };
            let length = old.kinds.iter().zip(&new.kinds).take_while(|(old, new)| old == new).count();
            old.whole &= new.whole && length == old.kinds.len() && length == new.kinds.len();
            old.kinds.truncate(length);
            old.slots.truncate(old.kinds.iter().map(|kind| endpoints(*kind)).sum());
            for (old, new) in old.slots.iter_mut().zip(&new.slots) {
                *old = self.common(*old, *new);
            }
        }
        known
    }

    /// The subscript `offset` of a place that reaches `header`.
    fn header_slot(&self, header: usize, offset: Offset) -> Slot {
        let offset = self.captured(offset);
        Slot {
            offset: (!self.offset_varies(header, offset)).then_some(offset),
            named: match offset {
                Offset::Ir(value) => self.value_type(value).map(Named::Value),
                Offset::Value(value) => self.values.named(value),
            },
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
            Offset::Value(identity) => match self.values.node(identity) {
                Node::Target { content, .. } => *content,
                _ => return true,
            },
        };
        self.definition_block(value)
            .is_none_or(|block| self.graph.bodies[header].contains(&block.index()))
    }

    /// The place a header's description `common` gives its reference `content`:
    /// the one shape, or the known prefix with unknown steps below it. A
    /// subscript the loop may change is the header's own identity for its
    /// position. `None` where nothing says what the unknown steps end at.
    fn described_place(&mut self, (content, of): (IrValueId, Of), common: Common) -> Result<Option<Target>, StateFailure> {
        let Common {
            root,
            kinds,
            slots,
            whole,
        } = common;
        // Where each subscript stands: the step that holds it, and which of
        // that step's it is.
        let held = kinds
            .iter()
            .enumerate()
            .flat_map(|(step, kind)| (0..endpoints(*kind)).map(move |endpoint| (step, endpoint)));
        let mut offsets = Vec::with_capacity(slots.len());
        for ((step, endpoint), slot) in held.zip(&slots) {
            offsets.push(match slot.offset {
                Some(offset) => offset,
                None => {
                    let identity = self.values.intern(Node::Target {
                        content,
                        part: of.part(TargetPart::Offset {
                            root,
                            kinds: kinds[..=step].to_vec(),
                            endpoint,
                        }),
                    });
                    if let Some(named) = slot.named {
                        self.values.note_named(identity, named)?;
                    }
                    Offset::Value(identity)
                }
            });
        }
        let mut path = rebuilt(&kinds, offsets)?;
        if !whole {
            let named = match of {
                Of::Places => self.reference_named(content, &mut HashMap::new())?,
                Of::KeySets => Some(Named::Value(CheckedType::KeySet)),
            };
            let Some(named) = named else {
                return Ok(None);
            };
            let identity = self.values.intern(Node::Target {
                content,
                part: of.part(TargetPart::Tail),
            });
            self.values.note_named(identity, named)?;
            path.push(Raw::Tail(identity));
        }
        Ok(Some((root, path)))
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
        | StepKind::Tag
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
