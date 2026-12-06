//! The symbolic world of one function's range judgment: atoms, storage
//! containers and their versions, joins, and the state one path carries.
//!
//! A *container* is one run of elements an index tuple addresses: the content
//! of a `Box<Array<T>>`, the run a range parameter names, a constant-capacity
//! `Array`, or a `Segments` addressed by segment and element. Containers are
//! identified by the storage location that holds them, so two spellings that
//! reach one storage, through a move into a struct or out of a payload,
//! reach one container. Every write makes a new *version* of its container
//! defined by the old one, which is what lets a fact stated about an old
//! version answer a question about a newer one: a read of the newer version
//! is the written value's projection at the written index, and the old
//! version's projection at other indices or at a disjoint sibling field.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::super::model::{BindingId, CheckedMeasure, IntegerType};
use super::super::range_facts::CheckedRangeProjection;
use super::solver::{AtomId, Linear, Literal, Relation};

/// What owns a location's storage.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Origin {
    /// A binding at one execution of the statement that binds it.
    Binding(BindingId, u32),
    /// The referent of a reference parameter, or a by-value parameter.
    Parameter(BindingId),
    /// One call's result at one execution of the call.
    CallResult(u32),
    /// One construction at one execution.
    Constructed(u32),
}

/// One step below a location's origin.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Step {
    Field(u32),
    BoxContent,
    Payload {
        variant: u32,
        field: u32,
        variants: u32,
    },
    Tag(u32),
}

/// One storage location: an origin and the steps below it.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Location {
    pub(super) origin: Origin,
    pub(super) steps: Vec<Step>,
}

impl Location {
    pub(super) fn root(origin: Origin) -> Self {
        Self {
            origin,
            steps: Vec::new(),
        }
    }

    pub(super) fn child(&self, step: Step) -> Self {
        let mut steps = self.steps.clone();
        steps.push(step);
        Self {
            origin: self.origin.clone(),
            steps,
        }
    }

    pub(super) fn starts_with(&self, prefix: &Self) -> bool {
        self.origin == prefix.origin && self.steps.starts_with(&prefix.steps)
    }
}

pub(super) type ContainerId = u32;
pub(super) type VersionId = u32;
pub(super) type JoinId = u32;
pub(super) type FactId = u32;

/// One container: its location and how many indices select an element.
#[derive(Clone, Debug)]
pub(super) struct Container {
    pub(super) location: Location,
    pub(super) arity: usize,
}

/// One call-entry element selection in a write footprint [OWN-7, WIN-2].
#[derive(Clone, Debug)]
pub(super) enum WriteIndex {
    Point(Linear),
    Range { start: Linear, end: Linear },
    From(Linear),
    Any,
}

impl WriteIndex {
    /// Whether a selector retains a marked unresolved formal-row offset.
    pub(super) fn has_offset_in(&self, atoms: &BTreeSet<AtomId>) -> bool {
        let contains = |value: &Linear| value.terms.iter().any(|(atom, _)| atoms.contains(atom));
        match self {
            Self::Point(value) | Self::From(value) => contains(value),
            Self::Range { start, end } => contains(start) || contains(end),
            Self::Any => false,
        }
    }

    /// Exactly OWN-7's index/range separation questions, plus WIN-2's live
    /// index question. A range's emptiness separates every descendant.
    pub(super) fn separations(&self, index: Option<&Linear>) -> Vec<Literal> {
        match (self, index) {
            (Self::Point(at), Some(index)) => {
                vec![Literal::new(index.clone(), Relation::NotEqual, at.clone())]
            }
            (Self::Range { start, end }, index) => {
                let mut out = vec![Literal::new(
                    end.clone(),
                    Relation::LessEqual,
                    start.clone(),
                )];
                if let Some(index) = index {
                    out.push(Literal::new(index.clone(), Relation::Less, start.clone()));
                    out.push(Literal::new(
                        end.clone(),
                        Relation::LessEqual,
                        index.clone(),
                    ));
                }
                out
            }
            (Self::From(start), Some(index)) => {
                vec![Literal::new(index.clone(), Relation::Less, start.clone())]
            }
            _ => Vec::new(),
        }
    }
}

/// How one version of a container was made.
#[derive(Clone, Debug)]
pub(super) enum VersionDef {
    /// The contents the container held when the judgment first saw it.
    Initial,
    /// A copied collection's value projections retain the immutable source;
    /// its whole-element identities are new [RANGE-2]. `arity` adds the
    /// subscripts into a collection reached below an aggregate source; zero
    /// copies an already materialized container's version directly.
    Copied { source: ReadSource, arity: usize },
    /// Contents nothing here describes.
    Fresh,
    /// A located write, with the scalar projections of its value that the
    /// walk can name. Missing projections are unknown at the written tuple.
    Write {
        previous: VersionId,
        indices: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
        values: BTreeMap<Vec<CheckedRangeProjection>, Stored>,
    },
    /// A call forgets every tuple its captured footprint may overlap,
    /// keeping all tuples separated under OWN-7 and disjoint projections.
    Havoc {
        previous: VersionId,
        indices: Vec<WriteIndex>,
        projection: Vec<CheckedRangeProjection>,
    },
    /// Unknown writes at any tuple, retaining disjoint projections.
    Forget {
        previous: VersionId,
        projections: BTreeSet<Vec<CheckedRangeProjection>>,
    },
    /// One of the versions of a join's arms, by the arm taken.
    Join {
        join: JoinId,
        versions: Vec<VersionId>,
    },
}

#[derive(Clone, Debug)]
pub(super) struct Version {
    pub(super) def: VersionDef,
}

/// What one atom stands for.
#[derive(Clone, Debug)]
pub(super) enum AtomDef {
    /// An integer nothing here defines.
    Opaque,
    /// One element of one version.
    Read {
        version: VersionId,
        indices: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
    },
    /// A measure of a container in one generation of its descriptor; the
    /// world interns one atom per container, generation and measure.
    Measure,
    /// The length of one segment of a `Segments` container.
    SegmentLength {
        container: ContainerId,
        generation: u32,
        row: Linear,
    },
    /// One of a join's arm values, by the arm taken.
    Joined { join: JoinId, values: Vec<Linear> },
    /// The arm a join took, numbered from zero; one of `arms` [RANGE-2].
    Selector { arms: u32 },
}

#[derive(Clone, Debug)]
pub(super) struct Atom {
    pub(super) def: AtomDef,
    /// The atom's integer type, whose range bounds it; `None` for a
    /// mathematical integer such as a bound variable.
    pub(super) ty: Option<IntegerType>,
}

/// Every atom, container, version and join of one function's judgment.
#[derive(Debug, Default)]
pub(super) struct World {
    pub(super) atoms: Vec<Atom>,
    const_generics: HashMap<crate::DeclarationId, AtomId>,
    reads: HashMap<(VersionId, Vec<Linear>, Vec<CheckedRangeProjection>), AtomId>,
    measures: HashMap<(ContainerId, u32, CheckedMeasure), AtomId>,
    segment_lengths: HashMap<(ContainerId, u32, Linear), AtomId>,
    pub(super) containers: Vec<Container>,
    container_index: HashMap<Location, ContainerId>,
    pub(super) versions: Vec<Version>,
    pub(super) call_footprint_losses: HashMap<VersionId, CallFootprintLoss>,
    /// Opaque formal-row positions, used only to identify diagnostic losses
    /// when an actual storage-version write retains one of these terms.
    pub(super) unresolved_call_offsets: BTreeSet<AtomId>,
    initial: HashMap<ContainerId, VersionId>,
    copies: HashMap<(ContainerId, ReadSource), (VersionId, u32)>,
    descriptor_copies: HashMap<(ContainerId, u32), ReadSource>,
    /// Descriptor generations selected by a join, indexed lazily by measure.
    descriptor_joins: HashMap<(ContainerId, u32), (JoinId, Vec<u32>)>,
    /// Each join's arms: the literals each arm added since the fork.
    pub(super) joins: Vec<Vec<Vec<Literal>>>,
    /// Each join's selector, the atom its arms' literals fix.
    selectors: Vec<Linear>,
    /// Each join's bypasses: a later join and one of its arms that did not
    /// pass through this join, recorded where that later join dropped it.
    bypasses: Vec<Vec<(JoinId, usize)>>,
    next_origin: u32,
    next_generation: u32,
    /// What a dry walk records as written.
    pub(super) log: Option<Modified>,
    /// E1 chosen rule: the state at the fork of the join about to form.
    pub(super) e1_entry: Option<E1Entry>,
    /// E1 chosen rule: every join bound recorded, and those offered to a
    /// later join's state forms.
    pub(super) e1_bounds: BTreeSet<Literal>,
    pub(super) e1_offered: BTreeSet<Literal>,
    e1_selector_joins: HashMap<AtomId, JoinId>,
}

/// E1 chosen rule: what a join needs of the state at its fork.
#[derive(Clone, Debug)]
pub(super) struct E1Entry {
    /// Atoms below this number exist at the fork.
    pub(super) mark: usize,
    pub(super) values: BTreeMap<BindingId, Value>,
    pub(super) generations: BTreeMap<ContainerId, u32>,
}

/// What a walk wrote: the summary a loop header havocs.
#[derive(Clone, Debug, Default)]
pub(super) struct Modified {
    pub(super) containers: BTreeSet<ContainerId>,
    pub(super) descriptors: BTreeSet<ContainerId>,
    /// Individual descriptor words written by projected call effects.
    pub(super) measures: BTreeMap<ContainerId, BTreeSet<CheckedMeasure>>,
    /// Relocations change capacity alone; loop headers retain logical length.
    pub(super) capacities: BTreeSet<ContainerId>,
    pub(super) projections: BTreeMap<ContainerId, BTreeSet<Vec<CheckedRangeProjection>>>,
    pub(super) bindings: BTreeSet<BindingId>,
    pub(super) slots: BTreeSet<Location>,
    /// Scalar bindings a reference was taken to [`State::exposed`].
    pub(super) exposed: BTreeMap<BindingId, Option<IntegerType>>,
    /// A write whose target the judgment cannot place.
    pub(super) everything: bool,
}

impl World {
    pub(super) fn opaque(&mut self, ty: Option<IntegerType>) -> Linear {
        Linear::atom(self.push(AtomDef::Opaque, ty))
    }

    /// All reads of a symbolic const generic denote the same typed integer
    /// [MSR-6], including reads in a callee's substituted postcondition.
    pub(super) fn const_generic(
        &mut self,
        declaration: crate::DeclarationId,
        ty: IntegerType,
    ) -> Linear {
        if let Some(atom) = self.const_generics.get(&declaration) {
            return Linear::atom(*atom);
        }
        let atom = self.push(AtomDef::Opaque, Some(ty));
        self.const_generics.insert(declaration, atom);
        Linear::atom(atom)
    }

    fn push(&mut self, def: AtomDef, ty: Option<IntegerType>) -> AtomId {
        let id = AtomId::try_from(self.atoms.len()).unwrap_or(AtomId::MAX);
        self.atoms.push(Atom { def, ty });
        id
    }

    pub(super) fn read(
        &mut self,
        version: VersionId,
        indices: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
        ty: Option<IntegerType>,
    ) -> Linear {
        // [RANGE-3] Whole-element identity is a mathematical read, with no
        // source-language integer type or value-equality interpretation.
        let ty = if projection.last() == Some(&CheckedRangeProjection::WholeElement) {
            None
        } else {
            ty
        };
        let key = (version, indices.clone(), projection.clone());
        if let Some(atom) = self.reads.get(&key) {
            return Linear::atom(*atom);
        }
        let atom = self.push(
            AtomDef::Read {
                version,
                indices,
                projection,
            },
            ty,
        );
        self.reads.insert(key, atom);
        Linear::atom(atom)
    }

    pub(super) fn measure(
        &mut self,
        container: ContainerId,
        generation: u32,
        measure: CheckedMeasure,
    ) -> Linear {
        let key = (container, generation, measure);
        if let Some(atom) = self.measures.get(&key) {
            return Linear::atom(*atom);
        }
        if let Some(source) = self
            .descriptor_copies
            .get(&(container, generation))
            .cloned()
        {
            let mut projection = source.projection;
            projection.push(CheckedRangeProjection::Measure(measure));
            return self.read(
                source.version,
                source.indices,
                projection,
                Some(IntegerType::U64),
            );
        }
        let def = if let Some((join, generations)) =
            self.descriptor_joins.get(&(container, generation)).cloned()
        {
            let values = generations
                .into_iter()
                .map(|generation| self.measure(container, generation, measure))
                .collect();
            AtomDef::Joined { join, values }
        } else {
            AtomDef::Measure
        };
        let atom = self.push(def, Some(IntegerType::U64));
        self.measures.insert(key, atom);
        Linear::atom(atom)
    }

    pub(super) fn segment_length(
        &mut self,
        container: ContainerId,
        generation: u32,
        row: Linear,
    ) -> Linear {
        let key = (container, generation, row.clone());
        if let Some(atom) = self.segment_lengths.get(&key) {
            return Linear::atom(*atom);
        }
        if let Some(source) = self
            .descriptor_copies
            .get(&(container, generation))
            .cloned()
        {
            let mut projection = source.projection;
            projection.push(CheckedRangeProjection::Index(source.indices.len() as u32));
            projection.push(CheckedRangeProjection::Measure(CheckedMeasure::Length));
            let mut indices = source.indices;
            indices.push(row);
            return self.read(source.version, indices, projection, Some(IntegerType::U64));
        }
        let def = if let Some((join, generations)) =
            self.descriptor_joins.get(&(container, generation)).cloned()
        {
            let values = generations
                .into_iter()
                .map(|generation| self.segment_length(container, generation, row.clone()))
                .collect();
            AtomDef::Joined { join, values }
        } else {
            AtomDef::SegmentLength {
                container,
                generation,
                row,
            }
        };
        let atom = self.push(def, Some(IntegerType::U64));
        self.segment_lengths.insert(key, atom);
        Linear::atom(atom)
    }

    /// Preserve ordinary branch facts and give the value a stable enum tag.
    /// Only a constant fixes that tag; RANGE-2 leaves other expression values
    /// unknown. Copies retain the tag, while each new value gets its own.
    pub(super) fn boolean(&mut self, condition: Cond) -> Value {
        let tag = match &condition {
            Cond::Constant(truth) => Linear::constant(i128::from(!*truth)),
            _ => self.opaque(Some(IntegerType::U8)),
        };
        Value::Bool(condition, tag)
    }

    pub(super) fn joined(
        &mut self,
        join: JoinId,
        values: Vec<Linear>,
        ty: Option<IntegerType>,
    ) -> Linear {
        Linear::atom(self.push(AtomDef::Joined { join, values }, ty))
    }

    pub(super) fn container(&mut self, location: Location, arity: usize) -> Option<ContainerId> {
        if let Some(id) = self.container_index.get(&location) {
            return (self.containers[*id as usize].arity == arity).then_some(*id);
        }
        let id = ContainerId::try_from(self.containers.len()).ok()?;
        self.containers.push(Container {
            location: location.clone(),
            arity,
        });
        self.container_index.insert(location, id);
        Some(id)
    }

    pub(super) fn containers_under(&self, location: &Location) -> Vec<ContainerId> {
        self.containers
            .iter()
            .enumerate()
            .filter(|(_, container)| container.location.starts_with(location))
            .map(|(id, _)| id as ContainerId)
            .collect()
    }

    pub(super) fn initial_version(&mut self, container: ContainerId) -> VersionId {
        if let Some(version) = self.initial.get(&container) {
            return *version;
        }
        let version = self.new_version(VersionDef::Initial);
        self.initial.insert(container, version);
        version
    }

    fn copied_container(&mut self, container: ContainerId, source: ReadSource) -> (VersionId, u32) {
        let key = (container, source.clone());
        if let Some(snapshot) = self.copies.get(&key) {
            return *snapshot;
        }
        let version = self.new_version(VersionDef::Copied {
            source: source.clone(),
            arity: self.containers[container as usize].arity,
        });
        let generation = self.new_generation();
        self.descriptor_copies
            .insert((container, generation), source);
        self.copies.insert(key, (version, generation));
        (version, generation)
    }

    pub(super) fn new_version(&mut self, def: VersionDef) -> VersionId {
        let id = VersionId::try_from(self.versions.len()).unwrap_or(VersionId::MAX);
        self.versions.push(Version { def });
        id
    }

    /// A join of arms with the given condition deltas. Each arm's literals
    /// begin with `selector == arm`, one fresh selector per join, so every
    /// choice the join defines takes the same arm.
    pub(super) fn new_join(&mut self, arms: Vec<Vec<Literal>>) -> JoinId {
        let id = JoinId::try_from(self.joins.len()).unwrap_or(JoinId::MAX);
        let count = u32::try_from(arms.len()).unwrap_or(u32::MAX);
        let selector_atom = self.push(AtomDef::Selector { arms: count }, None);
        self.e1_selector_joins.insert(selector_atom, id);
        let selector = Linear::atom(selector_atom);
        let arms = arms
            .into_iter()
            .enumerate()
            .map(|(arm, delta)| {
                let mut literals = vec![Literal::new(
                    selector.clone(),
                    Relation::Equal,
                    Linear::constant(arm as i128),
                )];
                literals.extend(delta);
                literals
            })
            .collect();
        self.joins.push(arms);
        self.selectors.push(selector);
        self.bypasses.push(Vec::new());
        id
    }

    /// [RANGE-3] The alternatives that `join` was not reached: one
    /// `selector == arm` literal for each later join and arm that bypassed
    /// it, and, since a later join can itself be bypassed, those of each such
    /// join in turn. A path through `join` takes one of its arms; any other
    /// path reaching a value `join` defines passed a join that dropped it
    /// through an arm that bypassed it.
    pub(super) fn not_reached(&self, join: JoinId) -> Vec<Vec<Literal>> {
        let mut alternatives = Vec::new();
        let mut visited = BTreeSet::from([join]);
        let mut pending = vec![join];
        while let Some(reached) = pending.pop() {
            for (later, arm) in &self.bypasses[reached as usize] {
                alternatives.push(vec![Literal::new(
                    self.selectors[*later as usize].clone(),
                    Relation::Equal,
                    Linear::constant(*arm as i128),
                )]);
                if visited.insert(*later) {
                    pending.push(*later);
                }
            }
        }
        alternatives
    }

    /// `selector != arm`: the join took another arm than `arm`.
    pub(super) fn not_taken(&self, join: JoinId, arm: usize) -> Literal {
        Literal::new(
            self.selectors[join as usize].clone(),
            Relation::NotEqual,
            Linear::constant(arm as i128),
        )
    }

    /// E1: the join whose selector is `atom`.
    pub(super) fn e1_selector_join(&self, atom: AtomId) -> Option<JoinId> {
        self.e1_selector_joins.get(&atom).copied()
    }

    /// E1: the measures of `container` some arm's generation has named.
    pub(super) fn e1_measures_named(
        &self,
        container: ContainerId,
        generations: &[u32],
    ) -> BTreeSet<CheckedMeasure> {
        self.measures
            .keys()
            .filter(|(at, generation, _)| *at == container && generations.contains(generation))
            .map(|(_, _, measure)| *measure)
            .collect()
    }

    pub(super) fn new_origin(&mut self) -> u32 {
        self.next_origin += 1;
        self.next_origin
    }

    pub(super) fn origin_mark(&self) -> u32 {
        self.next_origin
    }

    pub(super) fn new_generation(&mut self) -> u32 {
        self.next_generation += 1;
        self.next_generation
    }
}

/// A boolean condition over literals.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Cond {
    Literal(Literal),
    And(Vec<Cond>),
    Or(Vec<Cond>),
    Not(Box<Cond>),
    Constant(bool),
    Unknown,
}

impl Cond {
    /// The literals that hold when the condition has `truth`, as far as one
    /// conjunction of literals says.
    pub(super) fn literals(&self, truth: bool, out: &mut Vec<Literal>) {
        match (self, truth) {
            (Self::Literal(literal), true) => out.push(literal.clone()),
            (Self::Literal(literal), false) => out.push(negated(literal)),
            (Self::And(parts), true) | (Self::Or(parts), false) => {
                for part in parts {
                    part.literals(truth, out);
                }
            }
            (Self::Not(inner), _) => inner.literals(!truth, out),
            (Self::And(_) | Self::Or(_), _) | (Self::Constant(_) | Self::Unknown, _) => {}
        }
    }

    /// Whether the condition is constantly `!truth`, so the branch taking
    /// `truth` is not reached.
    pub(super) fn excludes(&self, truth: bool) -> bool {
        match self {
            Self::Constant(value) => *value != truth,
            Self::Not(inner) => inner.excludes(!truth),
            _ => false,
        }
    }
}

/// The one-literal negation.
pub(super) fn negated(literal: &Literal) -> Literal {
    let relation = match literal.relation {
        Relation::Equal => Relation::NotEqual,
        Relation::NotEqual => Relation::Equal,
        Relation::Less => Relation::GreaterEqual,
        Relation::LessEqual => Relation::Greater,
        Relation::Greater => Relation::LessEqual,
        Relation::GreaterEqual => Relation::Less,
        Relation::Excluded => Relation::Included,
        Relation::Included => Relation::Excluded,
    };
    let mut result = literal.clone();
    result.relation = relation;
    result
}

/// One captured range in a reference's ordered source path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RangeFrame {
    pub(super) captured: super::super::places::CapturedRange,
    pub(super) prefix: Vec<Linear>,
    pub(super) projection: Vec<CheckedRangeProjection>,
    pub(super) offset: Linear,
    pub(super) start: Linear,
    pub(super) end: Linear,
}

/// Diagnostic-only information about a call whose canonical store write lost
/// a same-range path's suffix precision. It never changes read congruence.
#[derive(Clone, Debug)]
pub(super) struct CallFootprintLoss {
    pub(super) frames: Vec<RangeFrame>,
    pub(super) indices: Vec<WriteIndex>,
    pub(super) projection: Vec<CheckedRangeProjection>,
}

/// The first captured range step that bounds a reference's write footprint.
/// Reads keep their exact selected coordinates; OWN-7 stops a logical-index
/// comparison at this containing range before considering later projections.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RangeBarrier {
    pub(super) frames: Vec<RangeFrame>,
    pub(super) prefix: Vec<Linear>,
    pub(super) projection: Vec<CheckedRangeProjection>,
    pub(super) start: Linear,
    pub(super) end: Linear,
}

/// What a reference names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum View {
    /// An exposed scalar: read its current binding value, never a borrow-time snapshot.
    Scalar(BindingId),
    /// A run: element `k` is the container's element at `prefix ++ [offset + k]`.
    Run {
        container: ContainerId,
        prefix: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
        offset: Linear,
        length: Linear,
        barrier: Option<RangeBarrier>,
    },
    /// One element of a container.
    Element {
        container: ContainerId,
        indices: Vec<Linear>,
        /// None for a descendant outside the range projection vocabulary.
        projection: Option<Vec<CheckedRangeProjection>>,
        barrier: Option<RangeBarrier>,
    },
    /// A page's or otherwise non-logically indexed run's call footprint.
    /// Its logical elements all may overlap under OWN-7; this does not invent
    /// a mapping from page-local reads to the container's logical indices.
    Unindexed {
        container: ContainerId,
        indices: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
        barrier: Option<RangeBarrier>,
    },
    /// A whole place.
    Place(Location),
    /// [REF-1] Any one of these, as a join of arms that delivered different
    /// references names: a read through it is unknown, and a write or a call
    /// through it forgets what it overlaps at each member [RANGE-2].
    Either(Vec<View>),
    Unknown,
}

impl View {
    /// The view naming any one of `views`: nested alternatives flatten,
    /// repeated members count once, and one unknown member leaves nothing
    /// known about where the reference points.
    pub(super) fn either(views: impl IntoIterator<Item = View>) -> View {
        let mut members: Vec<View> = Vec::new();
        for view in views {
            let nested = match view {
                View::Either(nested) => nested,
                View::Unknown => return View::Unknown,
                other => vec![other],
            };
            for member in nested {
                if !members.contains(&member) {
                    members.push(member);
                }
            }
        }
        match members.len() {
            0 => View::Unknown,
            1 => members.pop().unwrap_or(View::Unknown),
            _ => View::Either(members),
        }
    }
}

/// One value a binding holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Value {
    Int(Linear),
    /// Keep the ordinary condition and the declaration-order enum tag.
    /// Bool's prelude order is True = 0, False = 1 [PRE-1, RANGE-2].
    Bool(Cond, Linear),
    Ref(View),
    /// An owned aggregate stored at this location.
    Owned(Location),
    /// A struct being constructed, field by field.
    Struct(Vec<Value>),
    /// An enum value being constructed.
    Variant {
        variant: u32,
        variants: u32,
        fields: Vec<Value>,
    },
    Unknown,
}

/// Immutable contents captured by an aggregate read.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct ReadSource {
    pub(super) version: VersionId,
    pub(super) indices: Vec<Linear>,
    pub(super) projection: Vec<CheckedRangeProjection>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Stored {
    Int(Linear),
    Read(ReadSource),
    Collection {
        container: ContainerId,
        version: VersionId,
        generation: u32,
        arity: usize,
    },
    Unknown,
}

/// What one location below an owned value holds, where the judgment knows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Slot {
    /// The storage moved here from another location.
    Alias(Location),
    Read(ReadSource),
    Unknown,
    Int(Linear),
    Ref(Box<View>),
}

/// A fact active where every one of its guards holds: each guard says one
/// join took another arm than one that did not hold the fact [RANGE-2].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Guarded {
    pub(super) fact: FactId,
    pub(super) guards: Vec<Literal>,
}

/// The state one path carries.
#[derive(Clone, Debug, Default)]
pub(super) struct State {
    pub(super) values: BTreeMap<BindingId, Value>,
    /// Diagnostic provenance follows the current scalar binding, not an interned atom.
    pub(super) binding_reads: BTreeMap<BindingId, Vec<super::facts::ReadProvenance>>,
    pub(super) slots: BTreeMap<Location, Slot>,
    /// Each container's current version; an absent one is at its initial.
    pub(super) versions: BTreeMap<ContainerId, VersionId>,
    /// Each container's descriptor generation; an absent one is 0.
    pub(super) generations: BTreeMap<ContainerId, u32>,
    pub(super) conds: Vec<Literal>,
    pub(super) facts: Vec<FactId>,
    /// Facts active only where the path took certain join arms.
    pub(super) guarded: Vec<Guarded>,
    /// Joins one of whose arms was taken on the way here.
    pub(super) disjunctions: Vec<JoinId>,
    /// Facts that hold once a match finds `location` holding `variant`,
    /// each under its guards, which are empty for an unconditional route.
    pub(super) routed: Vec<(Location, u32, FactId, Vec<Literal>)>,
    pub(super) variants: BTreeMap<Location, u32>,
    /// Scalar bindings a reference has been taken to, with their integer
    /// type. The walk holds a scalar binding's value directly rather than
    /// as storage, so a reference to one is a view it cannot place, and
    /// every write it cannot place may change these values.
    pub(super) exposed: BTreeMap<BindingId, Option<IntegerType>>,
}

impl State {
    /// Materializes a collection only when first reached, retaining a copied
    /// ancestor's immutable contents even if no collection at that path was
    /// named before the copy.
    pub(super) fn container(
        &mut self,
        world: &mut World,
        location: Location,
        arity: usize,
    ) -> Option<ContainerId> {
        let location = self.resolve(&location);
        let container = world.container(location, arity)?;
        let (version, generation) = self.snapshot_container(world, container);
        self.versions.insert(container, version);
        self.generations.insert(container, generation);
        Some(container)
    }

    /// The snapshot belongs to this path: another arm may have forgotten
    /// this location before either arm first materializes the collection.
    pub(super) fn snapshot_container(
        &self,
        world: &mut World,
        container: ContainerId,
    ) -> (VersionId, u32) {
        if let Some(version) = self.versions.get(&container) {
            return (*version, self.generation(container));
        }
        let location = self.resolve(&world.containers[container as usize].location);
        if let Some(source) = self.read_source(&location) {
            let (version, generation) = world.copied_container(container, source);
            return (
                version,
                self.generations
                    .get(&container)
                    .copied()
                    .unwrap_or(generation),
            );
        }
        (world.initial_version(container), self.generation(container))
    }

    /// Nearest stored definition wins, including a write that shadows a
    /// source definition at an ancestor. An alias is resolved before lookup.
    pub(super) fn read_source(&self, location: &Location) -> Option<ReadSource> {
        for length in (0..=location.steps.len()).rev() {
            let prefix = Location {
                origin: location.origin.clone(),
                steps: location.steps[..length].to_vec(),
            };
            if let Some(slot) = self.slots.get(&prefix) {
                return match slot {
                    Slot::Read(source) => {
                        let mut source = source.clone();
                        source
                            .projection
                            .extend(owned_projection(&location.steps[length..])?);
                        Some(source)
                    }
                    _ => None,
                };
            }
        }
        None
    }

    /// The literals and choices every query in this state starts from.
    pub(super) fn premises(&self, world: &World) -> (Vec<Literal>, Vec<Vec<Vec<Literal>>>) {
        let choices = self
            .disjunctions
            .iter()
            .map(|join| world.joins[*join as usize].clone())
            .collect();
        (self.conds.clone(), choices)
    }

    pub(super) fn version(&self, world: &mut World, container: ContainerId) -> VersionId {
        self.snapshot_container(world, container).0
    }

    pub(super) fn generation(&self, container: ContainerId) -> u32 {
        self.generations.get(&container).copied().unwrap_or(0)
    }

    /// Follows aliases from the longest aliased prefix down.
    pub(super) fn resolve(&self, location: &Location) -> Location {
        let mut current = location.clone();
        // Aliases point at storage that existed first, so this terminates;
        // the bound only guards against a malformed alias table.
        for _ in 0..64 {
            let mut rewritten = None;
            for length in (0..=current.steps.len()).rev() {
                let prefix = Location {
                    origin: current.origin.clone(),
                    steps: current.steps[..length].to_vec(),
                };
                if let Some(Slot::Alias(target)) = self.slots.get(&prefix) {
                    let mut steps = target.steps.clone();
                    steps.extend_from_slice(&current.steps[length..]);
                    rewritten = Some(Location {
                        origin: target.origin.clone(),
                        steps,
                    });
                    break;
                }
            }
            match rewritten {
                Some(next) => current = next,
                None => return current,
            }
        }
        current
    }

    /// Records one written element.
    pub(super) fn write_element(
        &mut self,
        world: &mut World,
        container: ContainerId,
        indices: Vec<Linear>,
        projection: Vec<CheckedRangeProjection>,
        values: BTreeMap<Vec<CheckedRangeProjection>, Stored>,
    ) {
        let previous = self.version(world, container);
        let version = world.new_version(VersionDef::Write {
            previous,
            indices,
            projection: projection.clone(),
            values,
        });
        self.versions.insert(container, version);
        if let Some(log) = &mut world.log {
            log.projections
                .entry(container)
                .or_default()
                .insert(projection);
        }
    }

    pub(super) fn havoc_elements(
        &mut self,
        world: &mut World,
        container: ContainerId,
        indices: Vec<WriteIndex>,
        projection: Vec<CheckedRangeProjection>,
    ) {
        let previous = self.version(world, container);
        let version = world.new_version(VersionDef::Havoc {
            previous,
            indices,
            projection: projection.clone(),
        });
        self.versions.insert(container, version);
        if let Some(log) = &mut world.log {
            log.projections
                .entry(container)
                .or_default()
                .insert(projection);
        }
    }

    /// [ENT-5] give a relocated window a fresh capacity observation while
    /// retaining the current logical length and every element version.
    pub(super) fn relocate_container(&mut self, world: &mut World, container: ContainerId) {
        let old_generation = self.generation(container);
        let new_generation = world.new_generation();
        self.generations.insert(container, new_generation);
        for measure in [CheckedMeasure::Length, CheckedMeasure::Head] {
            let old = world.measure(container, old_generation, measure);
            let new = world.measure(container, new_generation, measure);
            self.conds.push(Literal::new(new, Relation::Equal, old));
        }
        if let Some(log) = &mut world.log {
            log.capacities.insert(container);
        }
    }

    /// Forget an observation's descriptor support, retaining disjoint words.
    pub(super) fn havoc_measure(
        &mut self,
        world: &mut World,
        container: ContainerId,
        written: CheckedMeasure,
    ) {
        let old_generation = self.generation(container);
        let new_generation = world.new_generation();
        self.generations.insert(container, new_generation);
        for measure in [
            CheckedMeasure::Length,
            CheckedMeasure::Capacity,
            CheckedMeasure::Head,
            CheckedMeasure::Pages,
            CheckedMeasure::Bytes,
        ] {
            if !measures_overlap(measure, written) {
                let old = world.measure(container, old_generation, measure);
                let new = world.measure(container, new_generation, measure);
                self.conds.push(Literal::new(new, Relation::Equal, old));
            }
        }
        if let Some(log) = &mut world.log {
            log.measures
                .entry(container)
                .or_default()
                .insert(written.support_word());
        }
    }

    /// Forgets the contents of one container, and its descriptor when
    /// `descriptor` says the write can change it.
    pub(super) fn havoc_container(
        &mut self,
        world: &mut World,
        container: ContainerId,
        descriptor: bool,
    ) {
        let version = world.new_version(VersionDef::Fresh);
        self.versions.insert(container, version);
        if descriptor {
            let generation = world.new_generation();
            self.generations.insert(container, generation);
        }
        if let Some(log) = &mut world.log {
            log.containers.insert(container);
            if descriptor {
                log.descriptors.insert(container);
            }
        }
    }

    /// Forgets everything stored at or below `location`.
    pub(super) fn havoc_location(&mut self, world: &mut World, location: &Location) {
        let location = self.resolve(location);
        for container in world.containers_under(&location) {
            self.havoc_container(world, container, true);
        }
        let below: Vec<Location> = self
            .slots
            .keys()
            .filter(|slot| slot.starts_with(&location))
            .cloned()
            .collect();
        for slot in below {
            self.slots.remove(&slot);
            if let Some(log) = &mut world.log {
                log.slots.insert(slot);
            }
        }
        self.slots.insert(location.clone(), Slot::Unknown);
        self.forget_variants(&location);
        if let Some(log) = &mut world.log {
            log.slots.insert(location);
        }
    }

    /// Forgets which variant every enum at or below `location` holds, and
    /// the facts a match on one of them would enable.
    pub(super) fn forget_variants(&mut self, location: &Location) {
        self.variants
            .retain(|known, _| !known.starts_with(location));
        self.routed.retain(|(at, ..)| !at.starts_with(location));
    }

    /// Forgets every container's contents and every exposed scalar
    /// binding's value: a write the judgment cannot place.
    pub(super) fn havoc_everything(&mut self, world: &mut World) {
        for container in 0..world.containers.len() as ContainerId {
            self.havoc_container(world, container, true);
        }
        self.slots.retain(|_, slot| matches!(slot, Slot::Alias(_)));
        self.variants.clear();
        self.routed.clear();
        let exposed: Vec<(BindingId, Option<IntegerType>)> = self
            .exposed
            .iter()
            .map(|(binding, ty)| (*binding, *ty))
            .collect();
        for (binding, ty) in exposed {
            let fresh = match self.values.get(&binding) {
                Some(Value::Int(_)) => Value::Int(world.opaque(ty)),
                Some(Value::Bool(..)) => world.boolean(Cond::Unknown),
                _ => continue,
            };
            // Logged as a written binding, so a loop header forgets it too.
            self.set_value(world, binding, fresh);
        }
        if let Some(log) = &mut world.log {
            log.everything = true;
        }
    }

    /// Records a reference taken to the scalar binding `binding`.
    pub(super) fn expose(
        &mut self,
        world: &mut World,
        binding: BindingId,
        ty: Option<IntegerType>,
    ) {
        self.exposed.insert(binding, ty);
        if let Some(log) = &mut world.log {
            log.exposed.insert(binding, ty);
        }
    }

    pub(super) fn set_value(&mut self, world: &mut World, binding: BindingId, value: Value) {
        self.binding_reads.remove(&binding);
        self.values.insert(binding, value);
        if let Some(log) = &mut world.log {
            log.bindings.insert(binding);
        }
    }

    pub(super) fn set_slot(&mut self, world: &mut World, location: Location, slot: Slot) {
        let location = self.resolve(&location);
        if let Some(log) = &mut world.log {
            log.slots.insert(location.clone());
        }
        self.slots.insert(location, slot);
    }
}

/// Joins the live states of a fork's arms. The fork's conditions are the
/// common prefix every arm extended.
pub(super) fn join(world: &mut World, fork_conds: usize, arms: Vec<State>) -> Option<State> {
    join_states(world, fork_conds, arms).map(|(state, _)| state)
}

/// [`join`], with the join that numbers the arms in the order given, when
/// there is more than one.
pub(super) fn join_states(
    world: &mut World,
    fork_conds: usize,
    arms: Vec<State>,
) -> Option<(State, Option<JoinId>)> {
    let mut arms = arms;
    if arms.len() <= 1 {
        return arms.pop().map(|state| (state, None));
    }
    // A container discovered in only one arm still has the other arm's
    // source or unknown contents, never the discovering arm's initial image.
    let materialized: BTreeSet<_> = arms
        .iter()
        .flat_map(|arm| arm.versions.keys().copied())
        .collect();
    for arm in &mut arms {
        for container in &materialized {
            let (version, generation) = arm.snapshot_container(world, *container);
            arm.versions.insert(*container, version);
            arm.generations.insert(*container, generation);
        }
    }
    let deltas: Vec<Vec<Literal>> = arms
        .iter()
        .map(|arm| arm.conds.get(fork_conds..).unwrap_or_default().to_vec())
        .collect();
    let join = world.new_join(deltas);
    let first = &arms[0];
    let mut out = State {
        conds: first.conds[..fork_conds.min(first.conds.len())].to_vec(),
        ..State::default()
    };
    // Values every arm holds.
    for binding in first.values.keys() {
        let all: Option<Vec<&Value>> = arms.iter().map(|arm| arm.values.get(binding)).collect();
        let Some(all) = all else {
            continue;
        };
        if all.iter().all(|value| *value == all[0])
            && let Some(reads) = first.binding_reads.get(binding)
            && arms
                .iter()
                .all(|arm| arm.binding_reads.get(binding) == Some(reads))
        {
            out.binding_reads.insert(*binding, reads.clone());
        }
        let value = join_values(world, join, &all, &arms, &mut out);
        out.values.insert(*binding, value);
    }
    let locations: BTreeSet<Location> = arms
        .iter()
        .flat_map(|arm| arm.slots.keys().cloned())
        .collect();
    for location in locations {
        let all: Vec<_> = arms.iter().map(|arm| arm.slots.get(&location)).collect();
        if let Some(slot) = all[0]
            && all.iter().all(|other| *other == Some(slot))
        {
            out.slots.insert(location, slot.clone());
            continue;
        }
        // An absent override in one arm means that arm's ancestor source,
        // never permission to discard another arm's write. Unsupported
        // definitions remain unknown and still shadow an ancestor source.
        let versions = arms
            .iter()
            .map(|arm| {
                let mut stored = BTreeMap::new();
                stored_projections(
                    world,
                    arm,
                    &Value::Owned(location.clone()),
                    &mut Vec::new(),
                    &mut stored,
                );
                snapshot_version(world, stored)
            })
            .collect();
        let version = world.new_version(VersionDef::Join { join, versions });
        out.slots.insert(
            location,
            Slot::Read(ReadSource {
                version,
                indices: Vec::new(),
                projection: Vec::new(),
            }),
        );
    }
    let containers: BTreeSet<ContainerId> = arms
        .iter()
        .flat_map(|arm| arm.versions.keys().copied())
        .collect();
    for container in containers {
        let versions: Vec<VersionId> = arms
            .iter()
            .map(|arm| arm.version(world, container))
            .collect();
        let version = if versions.iter().all(|version| *version == versions[0]) {
            versions[0]
        } else {
            world.new_version(VersionDef::Join { join, versions })
        };
        out.versions.insert(container, version);
    }
    let described: BTreeSet<ContainerId> = arms
        .iter()
        .flat_map(|arm| arm.generations.keys().copied())
        .collect();
    for container in described {
        let generations: Vec<u32> = arms.iter().map(|arm| arm.generation(container)).collect();
        let generation = if generations.iter().all(|value| *value == generations[0]) {
            generations[0]
        } else {
            let generation = world.new_generation();
            world
                .descriptor_joins
                .insert((container, generation), (join, generations));
            generation
        };
        out.generations.insert(container, generation);
    }
    join_facts(world, join, &arms, &mut out);
    // [RANGE-3] An earlier join every arm passed through stays reached; one
    // only some arms passed through records the others as its bypasses.
    let mut earlier: Vec<JoinId> = Vec::new();
    for arm in &arms {
        for reached in &arm.disjunctions {
            if !earlier.contains(reached) {
                earlier.push(*reached);
            }
        }
    }
    for reached in earlier {
        let mut all = true;
        for (index, arm) in arms.iter().enumerate() {
            if !arm.disjunctions.contains(&reached) {
                all = false;
                world.bypasses[reached as usize].push((join, index));
            }
        }
        if all {
            out.disjunctions.push(reached);
        }
    }
    out.disjunctions.push(join);
    // A reference one arm took may survive the join through a joined value.
    for arm in &arms {
        out.exposed
            .extend(arm.exposed.iter().map(|(binding, ty)| (*binding, *ty)));
    }
    join_routes(world, join, &arms, &mut out);
    if super::e1::chosen() {
        let entry = world.e1_entry.take();
        e1_join_bounds(world, fork_conds, entry, join, &arms, &mut out, &[]);
    }
    for (location, variant) in &first.variants {
        if arms
            .iter()
            .all(|arm| arm.variants.get(location) == Some(variant))
        {
            out.variants.insert(location.clone(), *variant);
        }
    }
    Some((out, Some(join)))
}

/// [RANGE-2] A fact every arm holds unconditionally stays unconditional. A
/// fact some arms hold, under the same guards in each, stays active under
/// those guards and one more for each arm that does not hold it: that the
/// join took another arm. An arm holding a fact unconditionally holds it
/// under any guards.
fn join_facts(world: &World, join: JoinId, arms: &[State], out: &mut State) {
    let mut entries: Vec<Guarded> = Vec::new();
    for arm in arms {
        let held = arm
            .facts
            .iter()
            .map(|fact| Guarded {
                fact: *fact,
                guards: Vec::new(),
            })
            .chain(arm.guarded.iter().cloned());
        for entry in held {
            if !entries.contains(&entry) {
                entries.push(entry);
            }
        }
    }
    for entry in entries {
        let missing: Vec<usize> = arms
            .iter()
            .enumerate()
            .filter(|(_, arm)| {
                !arm.facts.contains(&entry.fact)
                    && (entry.guards.is_empty() || !arm.guarded.contains(&entry))
            })
            .map(|(index, _)| index)
            .collect();
        if missing.is_empty() && entry.guards.is_empty() {
            out.facts.push(entry.fact);
            continue;
        }
        let mut guards = entry.guards;
        guards.extend(missing.into_iter().map(|arm| world.not_taken(join, arm)));
        let guarded = Guarded {
            fact: entry.fact,
            guards,
        };
        if !out.guarded.contains(&guarded) {
            out.guarded.push(guarded);
        }
    }
}

/// [RANGE-2] Routes join as facts do: one some arms hold stays, guarded by
/// the join taking one of those arms.
fn join_routes(world: &World, join: JoinId, arms: &[State], out: &mut State) {
    let mut entries: Vec<(Location, u32, FactId, Vec<Literal>)> = Vec::new();
    for arm in arms {
        for entry in &arm.routed {
            if !entries.contains(entry) {
                entries.push(entry.clone());
            }
        }
    }
    for (location, variant, fact, mut guards) in entries {
        let holds = |arm: &State| {
            arm.routed.iter().any(|(at, tag, held, by)| {
                *at == location
                    && *tag == variant
                    && *held == fact
                    && (by.is_empty() || *by == guards)
            })
        };
        let missing: Vec<usize> = arms
            .iter()
            .enumerate()
            .filter(|(_, arm)| !holds(arm))
            .map(|(index, _)| index)
            .collect();
        guards.extend(missing.into_iter().map(|arm| world.not_taken(join, arm)));
        let entry = (location, variant, fact, guards);
        if !out.routed.contains(&entry) {
            out.routed.push(entry);
        }
    }
}

/// One value every arm holds, joined.
pub(super) fn join_values(
    world: &mut World,
    join: JoinId,
    all: &[&Value],
    arms: &[State],
    out: &mut State,
) -> Value {
    if all.iter().all(|value| *value == all[0]) {
        return all[0].clone();
    }
    if let Some(values) = all
        .iter()
        .map(|value| match value {
            Value::Int(value) => Some(value.clone()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
    {
        return Value::Int(world.joined(join, values, None));
    }
    if let Some(tags) = all
        .iter()
        .map(|value| match value {
            Value::Bool(_, tag) => Some(tag.clone()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
    {
        // Independently evaluated copies of the same comparison have distinct
        // tags, but still carry the same condition on every incoming arm.
        let condition = match all[0] {
            Value::Bool(condition, _)
                if all
                    .iter()
                    .all(|value| matches!(value, Value::Bool(other, _) if other == condition)) =>
            {
                condition.clone()
            }
            _ => Cond::Unknown,
        };
        return Value::Bool(condition, world.joined(join, tags, Some(IntegerType::U8)));
    }
    // [REF-1] A reference the arms rebound names every place an incoming
    // edge delivered; it is never storage of its own.
    if let Some(views) = all
        .iter()
        .map(|value| match value {
            Value::Ref(view) => Some(view.clone()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
    {
        return Value::Ref(View::either(views));
    }
    if all.iter().any(|value| matches!(value, Value::Ref(_))) {
        return Value::Ref(View::Unknown);
    }
    if all.iter().all(|value| {
        matches!(
            value,
            Value::Owned(_) | Value::Struct(_) | Value::Variant { .. }
        )
    }) {
        let versions = all
            .iter()
            .zip(arms)
            .map(|(value, state)| {
                let mut stored = BTreeMap::new();
                stored_projections(world, state, value, &mut Vec::new(), &mut stored);
                snapshot_version(world, stored)
            })
            .collect();
        let version = world.new_version(VersionDef::Join { join, versions });
        let location = Location::root(Origin::Constructed(world.new_origin()));
        out.slots.insert(
            location.clone(),
            Slot::Read(ReadSource {
                version,
                indices: Vec::new(),
                projection: Vec::new(),
            }),
        );
        return Value::Owned(location);
    }
    Value::Unknown
}

/// Sibling struct fields are disjoint; payload storage of different variants
/// overlaps even when their field ordinals differ. Measures overlap when
/// they read the same descriptor word [MSR-2], so a length write also
/// invalidates a page-count read without identifying their values.
pub(super) fn projections_overlap(
    left: &[CheckedRangeProjection],
    right: &[CheckedRangeProjection],
) -> bool {
    // [OWN-7, RANGE-2] An identity read names all the owned storage below
    // its selection, so every descendant write overlaps it.
    let left = left
        .strip_suffix(&[CheckedRangeProjection::WholeElement])
        .unwrap_or(left);
    let right = right
        .strip_suffix(&[CheckedRangeProjection::WholeElement])
        .unwrap_or(right);
    for (left, right) in left.iter().zip(right) {
        if left == right {
            continue;
        }
        if let (CheckedRangeProjection::Measure(left), CheckedRangeProjection::Measure(right)) =
            (left, right)
        {
            return measures_overlap(*left, *right);
        }
        return matches!((left, right),
            (CheckedRangeProjection::Payload { variant: a, .. }, CheckedRangeProjection::Payload { variant: b, .. }) if a != b);
    }
    true
}

/// Bytes is derived from the complete KeySet descriptor, while Pages is
/// derived from the length word [MSR-2].
fn measures_overlap(left: CheckedMeasure, right: CheckedMeasure) -> bool {
    left == CheckedMeasure::Bytes
        || right == CheckedMeasure::Bytes
        || left.support_word() == right.support_word()
}

/// Owned paths name stored scalar projections, including enum tags.
pub(super) fn owned_projection(steps: &[Step]) -> Option<Vec<CheckedRangeProjection>> {
    steps
        .iter()
        .map(|step| match step {
            Step::Field(field) => Some(CheckedRangeProjection::Field(*field)),
            Step::BoxContent => Some(CheckedRangeProjection::BoxContent),
            Step::Payload {
                variant,
                field,
                variants,
            } => Some(CheckedRangeProjection::Payload {
                variant: *variant,
                field: *field,
                variants: *variants,
            }),
            Step::Tag(variants) => Some(CheckedRangeProjection::Tag(*variants)),
        })
        .collect()
}

pub(super) fn stored_projections(
    world: &mut World,
    state: &State,
    value: &Value,
    path: &mut Vec<CheckedRangeProjection>,
    values: &mut BTreeMap<Vec<CheckedRangeProjection>, Stored>,
) {
    match value {
        Value::Int(value) => {
            values.insert(path.clone(), Stored::Int(value.clone()));
        }
        Value::Bool(_, tag) => {
            path.push(CheckedRangeProjection::Tag(2));
            values.insert(path.clone(), Stored::Int(tag.clone()));
            path.pop();
        }
        Value::Struct(fields) => {
            for (ordinal, field) in fields.iter().enumerate() {
                path.push(CheckedRangeProjection::Field(ordinal as u32));
                stored_projections(world, state, field, path, values);
                path.pop();
            }
        }
        Value::Variant {
            variant,
            variants,
            fields,
        } => {
            path.push(CheckedRangeProjection::Tag(*variants));
            values.insert(
                path.clone(),
                Stored::Int(Linear::constant(*variant as i128)),
            );
            path.pop();
            for (ordinal, field) in fields.iter().enumerate() {
                path.push(CheckedRangeProjection::Payload {
                    variant: *variant,
                    field: ordinal as u32,
                    variants: *variants,
                });
                stored_projections(world, state, field, path, values);
                path.pop();
            }
        }
        Value::Owned(location) => {
            let location = state.resolve(location);
            if let Some(source) = state.read_source(&location) {
                values.insert(path.clone(), Stored::Read(source));
            }
            // Snapshot named scalar contents before the destination write.
            // Sources are immutable versions; later writes cannot change them.
            for (slot, value) in &state.slots {
                if !slot.starts_with(&location) {
                    continue;
                }
                let Some(suffix) = owned_projection(&slot.steps[location.steps.len()..]) else {
                    continue;
                };
                let length = path.len();
                path.extend(suffix);
                match value {
                    Slot::Int(value) => {
                        values.insert(path.clone(), Stored::Int(value.clone()));
                    }
                    Slot::Alias(source) => stored_projections(
                        world,
                        state,
                        &Value::Owned(source.clone()),
                        path,
                        values,
                    ),
                    Slot::Read(source) => {
                        values.insert(path.clone(), Stored::Read(source.clone()));
                    }
                    Slot::Unknown => {
                        values.insert(path.clone(), Stored::Unknown);
                    }
                    Slot::Ref(_) => {}
                }
                path.truncate(length);
            }
            for container in world.containers_under(&location) {
                let at = &world.containers[container as usize].location;
                let Some(suffix) = owned_projection(&at.steps[location.steps.len()..]) else {
                    continue;
                };
                let length = path.len();
                path.extend(suffix);
                let (version, generation) = state.snapshot_container(world, container);
                values.insert(
                    path.clone(),
                    Stored::Collection {
                        container,
                        version,
                        generation,
                        arity: world.containers[container as usize].arity,
                    },
                );
                for measure in [
                    CheckedMeasure::Length,
                    CheckedMeasure::Capacity,
                    CheckedMeasure::Pages,
                    CheckedMeasure::Bytes,
                ] {
                    path.push(CheckedRangeProjection::Measure(measure));
                    let value = world.measure(container, generation, measure);
                    values.insert(path.clone(), Stored::Int(value));
                    path.pop();
                }
                path.truncate(length);
            }
        }
        _ => {}
    }
}

/// Capture aggregate definitions in a zero-index version for lazy projections.
pub(super) fn snapshot_version(
    world: &mut World,
    values: BTreeMap<Vec<CheckedRangeProjection>, Stored>,
) -> VersionId {
    let previous = world.new_version(VersionDef::Fresh);
    world.new_version(VersionDef::Write {
        previous,
        indices: Vec::new(),
        projection: Vec::new(),
        values,
    })
}

/// Retarget absolute tuple positions when a copied projection acquires a prefix.
pub(super) fn shift_projection(
    projection: &[CheckedRangeProjection],
    from: usize,
    to: usize,
) -> Vec<CheckedRangeProjection> {
    projection
        .iter()
        .map(|step| match step {
            CheckedRangeProjection::Index(position) => {
                CheckedRangeProjection::Index((*position as usize - from + to) as u32)
            }
            other => *other,
        })
        .collect()
}

#[cfg(test)]
mod tests;

/// E1 chosen rule: one place the arms of a join disagree on.
struct E1Place {
    joined: AtomId,
    arms: Vec<Linear>,
    entry: Option<Linear>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum E1Kind {
    State,
    Transition,
    Interval,
    ArmFact,
}

/// Candidate forms by their terms: the kind that offered each first, its
/// form, and for a state form the largest constant it held under.
type E1Forms = BTreeMap<Vec<(AtomId, i128)>, (E1Kind, Linear, Option<i128>)>;

fn e1_offer(forms: &mut E1Forms, kind: E1Kind, form: Linear, original: Option<i128>) {
    let key = form.terms.clone();
    let entry = forms.entry(key).or_insert((kind, form.clone(), original));
    if kind < entry.0 {
        *entry = (kind, form, original);
    } else if kind == entry.0 && kind == E1Kind::State {
        entry.2 = match (entry.2, original) {
            (Some(old), Some(new)) => Some(old.max(new)),
            (old, new) => old.or(new),
        };
    }
}

/// `literal` as forms `F <= 0`, with each form's constant.
fn e1_forms(literal: &Literal) -> Vec<Linear> {
    let less = |left: &Linear, right: &Linear, strict: bool| {
        left.minus(right)
            .and_then(|form| if strict { form.plus_constant(1) } else { Some(form) })
    };
    let forms = match literal.relation {
        Relation::LessEqual => vec![less(&literal.left, &literal.right, false)],
        Relation::Less => vec![less(&literal.left, &literal.right, true)],
        Relation::GreaterEqual => vec![less(&literal.right, &literal.left, false)],
        Relation::Greater => vec![less(&literal.right, &literal.left, true)],
        Relation::Equal => vec![
            less(&literal.left, &literal.right, false),
            less(&literal.right, &literal.left, false),
        ],
        _ => Vec::new(),
    };
    forms
        .into_iter()
        .flatten()
        .filter(|form| !form.is_constant())
        .collect()
}

fn e1_atoms(linear: &Linear) -> impl Iterator<Item = AtomId> + '_ {
    linear.terms.iter().map(|(atom, _)| *atom)
}

/// Replaces each atom `substitution` solves.
fn e1_substitute(linear: &Linear, substitution: &BTreeMap<AtomId, Linear>) -> Option<Linear> {
    let mut out = Linear::constant(linear.constant);
    for (atom, coefficient) in &linear.terms {
        let term = match substitution.get(atom) {
            Some(value) => value.scaled(*coefficient)?,
            None => Linear {
                terms: vec![(*atom, *coefficient)],
                constant: 0,
            },
        };
        out = out.plus(&term)?;
    }
    Some(out)
}

/// E1 chosen rule (`research/investigations/derivation-ceiling/DESIGN.md`,
/// "The join rule in the walk"): the bounds every arm keeps, recorded on
/// the joined state as unconditional literals. `extra` adds places that are
/// not bindings or measures, such as a value `match`'s result.
pub(super) fn e1_join_bounds(
    world: &mut World,
    fork_conds: usize,
    entry: Option<E1Entry>,
    join: JoinId,
    arms: &[State],
    out: &mut State,
    extra: &[(Linear, Vec<Linear>)],
) {
    let start = std::time::Instant::now();
    super::e1::join_start();
    let mut places: Vec<E1Place> = Vec::new();
    let joined_atom = |world: &World, value: &Linear| -> Option<AtomId> {
        match value.terms.as_slice() {
            [(atom, 1)] if value.constant == 0 => match &world.atoms[*atom as usize].def {
                AtomDef::Joined { join: at, .. } if *at == join => Some(*atom),
                _ => None,
            },
            _ => None,
        }
    };
    let scalar = |value: Option<&Value>| -> Option<Linear> {
        match value {
            Some(Value::Int(value)) => Some(value.clone()),
            Some(Value::Bool(_, tag)) => Some(tag.clone()),
            _ => None,
        }
    };
    let from_state = extra.is_empty();
    for (binding, value) in out.values.iter().filter(|_| from_state) {
        let Some(joined) = scalar(Some(value)) else {
            continue;
        };
        let Some(atom) = joined_atom(&*world, &joined) else {
            continue;
        };
        let Some(arm_values) = arms
            .iter()
            .map(|arm| scalar(arm.values.get(binding)))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let at_fork = entry
            .as_ref()
            .and_then(|entry| scalar(entry.values.get(binding)));
        places.push(E1Place {
            joined: atom,
            arms: arm_values,
            entry: at_fork,
        });
    }
    let containers: Vec<(ContainerId, u32)> = out
        .generations
        .iter()
        .filter(|_| from_state)
        .map(|(container, generation)| (*container, *generation))
        .collect();
    for (container, generation) in containers {
        let generations: Vec<u32> = arms.iter().map(|arm| arm.generation(container)).collect();
        if generations.iter().all(|value| *value == generations[0]) {
            continue;
        }
        for measure in world.e1_measures_named(container, &generations) {
            let joined = world.measure(container, generation, measure);
            let Some(atom) = joined_atom(&*world, &joined) else {
                continue;
            };
            let arm_values = generations
                .iter()
                .map(|at| world.measure(container, *at, measure))
                .collect();
            let at_fork = entry.as_ref().map(|entry| {
                let at = entry.generations.get(&container).copied().unwrap_or(0);
                world.measure(container, at, measure)
            });
            places.push(E1Place {
                joined: atom,
                arms: arm_values,
                entry: at_fork,
            });
        }
    }
    for (joined, arm_values) in extra {
        if let Some(atom) = joined_atom(&*world, joined) {
            places.push(E1Place {
                joined: atom,
                arms: arm_values.clone(),
                entry: None,
            });
        }
    }
    let mark = entry.as_ref().map(|entry| entry.mark);
    let exists = |atom: AtomId| mark.is_some_and(|mark| (atom as usize) < mark);
    // Candidate forms, keyed by their terms, state forms first; a state
    // form keeps the largest constant of the literals it came from.
    let mut forms: E1Forms = BTreeMap::new();
    let offer = e1_offer;
    // State forms: each fork value of one atom with coefficient 1 or -1 is
    // replaced by its place's joined value.
    let mut substitution: BTreeMap<AtomId, Linear> = BTreeMap::new();
    let mut blocked: BTreeSet<AtomId> = BTreeSet::new();
    for place in &places {
        let Some(at_fork) = &place.entry else {
            continue;
        };
        match at_fork.terms.as_slice() {
            [(atom, coefficient)] if coefficient.abs() == 1 => {
                let rest = at_fork.minus(&Linear {
                    terms: vec![(*atom, *coefficient)],
                    constant: 0,
                });
                let solved = rest.and_then(|rest| {
                    Linear::atom(place.joined)
                        .minus(&rest)
                        .and_then(|value| value.scaled(*coefficient))
                });
                match solved {
                    Some(solved) if !substitution.contains_key(atom) && !blocked.contains(atom) => {
                        substitution.insert(*atom, solved);
                    }
                    _ => {
                        substitution.remove(atom);
                        blocked.insert(*atom);
                    }
                }
            }
            terms => blocked.extend(terms.iter().map(|(atom, _)| *atom)),
        }
    }
    if !substitution.is_empty() {
        for literal in &out.conds {
            if world.e1_bounds.contains(literal) && !world.e1_offered.contains(literal) {
                continue;
            }
            for form in e1_forms(literal) {
                if !e1_atoms(&form).any(|atom| substitution.contains_key(&atom))
                    || e1_atoms(&form).any(|atom| blocked.contains(&atom))
                {
                    continue;
                }
                if let Some(replaced) = e1_substitute(&form, &substitution) {
                    // `terms + constant <= 0` held at the fork, of the fork
                    // values: the original bound on the terms.
                    let original = replaced.constant.checked_neg();
                    let mut stripped = replaced;
                    stripped.constant = 0;
                    offer(&mut forms, E1Kind::State, stripped, original);
                }
            }
        }
    }
    for place in &places {
        let joined = Linear::atom(place.joined);
        if let Some(at_fork) = place.entry.as_ref().filter(|value| !value.is_constant()) {
            for value in std::iter::once(at_fork).chain(place.arms.iter().filter(|value| {
                *value != at_fork
                    && e1_atoms(value).all(exists)
                    && e1_atoms(value).any(|atom| e1_atoms(at_fork).any(|named| named == atom))
            })) {
                if let (Some(up), Some(down)) = (joined.minus(value), value.minus(&joined)) {
                    for form in [up, down] {
                        let mut stripped = form;
                        stripped.constant = 0;
                        offer(&mut forms, E1Kind::Transition, stripped, None);
                    }
                }
            }
        }
        offer(&mut forms, E1Kind::Interval, joined.clone(), None);
        if let Some(down) = joined.scaled(-1) {
            offer(&mut forms, E1Kind::Interval, down, None);
        }
    }
    if mark.is_some() {
        for arm in arms {
            for literal in arm.conds.get(fork_conds..).unwrap_or_default() {
                for form in e1_forms(literal) {
                    if e1_atoms(&form).all(exists) {
                        let mut stripped = form;
                        stripped.constant = 0;
                        offer(&mut forms, E1Kind::ArmFact, stripped, None);
                    }
                }
            }
        }
    }
    let mut stats = super::e1::JoinAcc {
        arms: arms.len(),
        places: places.len(),
        forms: forms.len(),
        entry: entry.is_some(),
        ..super::e1::JoinAcc::default()
    };
    let arm_substitutions: Vec<BTreeMap<AtomId, Linear>> = (0..arms.len())
        .map(|arm| {
            places
                .iter()
                .map(|place| (place.joined, place.arms[arm].clone()))
                .collect()
        })
        .collect();
    let mut added = Vec::new();
    for (kind, form, original) in forms.into_values() {
        let mut highest: Option<i128> = None;
        let mut finite = true;
        let mut live = 0;
        for (arm, substitution) in arms.iter().zip(&arm_substitutions) {
            let Some(at_arm) = e1_substitute(&form, substitution) else {
                finite = false;
                break;
            };
            match super::facts::interval(world, &arm.conds, &at_arm) {
                Ok(super::solver::Projected::Contradictory) => {}
                Ok(super::solver::Projected::Bounds(_, Some(high))) => {
                    live += 1;
                    highest = Some(highest.map_or(high, |old| old.max(high)));
                }
                _ => {
                    finite = false;
                    break;
                }
            }
        }
        let (true, Some(highest)) = (finite && live > 0, highest) else {
            continue;
        };
        let literal = Literal::new(form, Relation::LessEqual, Linear::constant(highest));
        let offered = kind == E1Kind::State && original.is_some_and(|original| highest <= original);
        added.push((literal, offered));
    }
    for (literal, offered) in added {
        stats.bounds += 1;
        if offered {
            stats.offered += 1;
            world.e1_offered.insert(literal.clone());
        }
        world.e1_bounds.insert(literal.clone());
        out.conds.push(literal);
    }
    stats.nanos = start.elapsed().as_nanos();
    super::e1::join_done(stats);
}
