//! What a judgment of places compares [OWN-7, REF-2, OP-10]: the places a
//! call's argument, a write, a held reference or a followed key set names at
//! one point, each a node of the state's graph of places, with the length
//! each page among them was formed under.
//!
//! A page's extent was captured where the reference to it was formed
//! [REF-4], and the page step names only its offset, so the length is read
//! back along the reference's own value. A page a loop header's description
//! holds, or one only a row names, has none known.

use std::collections::{HashMap, HashSet};

use super::graph::Def;
use super::table::Subscripts;
use super::targets::{From, Naming, Origin, Placed, Raw};
use super::types::Named;
use super::values::{Node, Step, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId, IrRootKey, IrStep,
    IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{BindingId, CheckedMeasure, CheckedType};
use crate::semantic::place_graph::PlaceId;

/// What each page step of a side was formed under: the lengths its window
/// had at the formations that may have given it, `None` where one is not
/// known. A page step left out has none known.
#[derive(Clone, Debug, Default)]
pub(crate) struct Pages(HashMap<PlaceId, Option<Vec<ValueId>>>);

impl Pages {
    /// The lengths the page step `page` was formed under.
    pub(crate) fn formed(&self, page: PlaceId) -> Option<&[ValueId]> {
        self.0.get(&page)?.as_deref()
    }

    fn note(&mut self, page: PlaceId, length: Option<ValueId>) {
        let known = self.0.entry(page).or_insert_with(|| Some(Vec::new()));
        match (known.as_mut(), length) {
            (Some(lengths), Some(length)) => {
                if !lengths.contains(&length) {
                    lengths.push(length);
                }
            }
            _ => *known = None,
        }
    }
}

/// Where the reference or the place an access goes through is found, so that
/// the pages among its places are known.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Through {
    /// A place of the function, read at this point.
    Place(IrPlaceId, Point),
    /// A call's argument, or what a subscript names an entry by.
    Value(IrValueId),
    /// The key sets the reference of this value follows [SHARE-2].
    KeySets(ValueId),
    /// None of these: the place is a root itself or one not known, so it
    /// names no page.
    Itself,
}

/// How the storage of two roots stands.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shared {
    One,
    Apart,
    /// They may be one storage, reached by the same steps.
    Aligned,
}

/// The places one side of a judgment may name.
#[derive(Clone, Debug)]
pub(crate) struct Side {
    pub(crate) node: PlaceId,
    pub(crate) pages: Pages,
    /// Whether each of them holds one primitive value, whose store ends no
    /// reference [REF-2].
    pub(crate) leaf: bool,
}

/// Which places of an argument are followed.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Reached {
    /// Those its value is read or moved from.
    Read,
    /// Those and the ones their subscripts are read from, the offsets of a
    /// subscript's key included, and not the bytes the key names.
    Subscripts,
    /// Those and the ones it, or a key among its subscripts, borrows.
    Borrowed,
    /// Those the subscripts and range endpoints of what it borrows are read
    /// from, and not the borrowed places.
    Offsets,
}

/// `placed` as one side, where each of its places is known.
fn whole(placed: Option<Placed>) -> Option<(PlaceId, Named)> {
    placed.filter(|placed| placed.unresolved.is_empty())?.node
}

const fn leaf(named: Named) -> bool {
    matches!(
        named,
        Named::Value(
            CheckedType::Unit
                | CheckedType::Bool
                | CheckedType::Integer(_)
                | CheckedType::Float(_)
                | CheckedType::GenericInt(_)
                | CheckedType::GenericFloat(_)
        )
    )
}

impl State<'_> {
    /// The places at `below` those the reference argument at `position`
    /// names, a window part's length read at `at`; `None` where one is not
    /// known.
    pub(crate) fn argument_side(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        below: &[Step],
        at: Point,
    ) -> Result<Option<Side>, StateFailure> {
        let (Some(argument), Some(naming)) = (
            call.arguments.get(position),
            self.argument_naming(call, position)?,
        ) else {
            return Ok(None);
        };
        let Some((mut node, mut named)) = whole(self.named_node(&naming, Subscripts::Classes)?)
        else {
            return Ok(None);
        };
        for (kept, step) in below.iter().enumerate() {
            let length = if matches!(step, Step::Part { .. }) {
                let mut window = naming.clone();
                window.extend(&below[..kept]);
                self.held(window, at, &[Step::Measure(CheckedMeasure::Length)])?
            } else {
                None
            };
            let (step, under) =
                self.convert_step(named, Raw::given(*step), Subscripts::Classes, length)?;
            (node, named) = (self.places.step(node, step), under);
        }
        Ok(Some(Side {
            node,
            pages: self.pages(Through::Value(argument.value))?,
            leaf: leaf(named)
                && !matches!(below.last(), Some(Step::Part { .. } | Step::Measure(_))),
        }))
    }

    /// The one place at `below` what the reference parameter `binding` names at
    /// the function's entry; `None` where the state has none.
    pub(crate) fn parameter_place(
        &mut self,
        binding: BindingId,
        below: &[Step],
    ) -> Result<Option<(IrRootId, Vec<Step>)>, StateFailure> {
        let Some(root) = self.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        else {
            return Ok(None);
        };
        let Some((_, mut named)) = whole(Some(self.root_node(root)?)) else {
            return Ok(None);
        };
        let mut steps = Vec::with_capacity(below.len());
        for step in below {
            let (step, under) =
                self.convert_step(named, Raw::given(*step), Subscripts::Classes, None)?;
            steps.push(step);
            named = under;
        }
        Ok(Some((root, steps)))
    }

    /// The place the by-value argument `value` is read or moved from, and,
    /// `with_subscripts`, every place its subscripts are read from; `None`
    /// where it is read from none or one is not known.
    pub(crate) fn value_side(
        &mut self,
        value: IrValueId,
        with_subscripts: bool,
    ) -> Result<Option<Side>, StateFailure> {
        let reached = if with_subscripts {
            Reached::Subscripts
        } else {
            Reached::Read
        };
        self.reads_side(value, reached)
    }

    /// Every place the offsets of the reference argument `value` are read
    /// from; `None` where there is none or one is not known.
    pub(crate) fn offset_reads_side(
        &mut self,
        value: IrValueId,
    ) -> Result<Option<Side>, StateFailure> {
        self.reads_side(value, Reached::Offsets)
    }

    fn reads_side(
        &mut self,
        value: IrValueId,
        reached: Reached,
    ) -> Result<Option<Side>, StateFailure> {
        let (mut nodes, mut pages) = (Vec::new(), Pages::default());
        for (place, at) in self.value_accesses(value, reached)? {
            let Some((node, _)) = whole(self.resolve_place(place, at, Subscripts::Classes)?) else {
                return Ok(None);
            };
            nodes.push(node);
            self.note_pages(Through::Place(place, at), &mut pages)?;
        }
        Ok(self.places.join(nodes).map(|node| Side {
            node,
            pages,
            leaf: false,
        }))
    }

    /// The bytes that the keys of the map subscripts among the places the
    /// argument `value` is read, moved or formed through name [OP-4]; `None`
    /// where it has no such key or one is not known.
    pub(crate) fn key_bytes_side(
        &mut self,
        value: IrValueId,
    ) -> Result<Option<Side>, StateFailure> {
        let form = self.form;
        let (mut nodes, mut pages) = (Vec::new(), Pages::default());
        for (place, _) in self.value_accesses(value, Reached::Borrowed)? {
            for step in &form.analysis.places[place.index()].steps {
                let IrStep::Index { offset: key, .. } = *step else {
                    continue;
                };
                if !self.is_key(key) {
                    continue;
                }
                let Some(naming) = self.naming_of(key)? else {
                    return Ok(None);
                };
                let Some((node, _)) = whole(self.named_node(&naming, Subscripts::Classes)?) else {
                    return Ok(None);
                };
                nodes.push(node);
                self.note_pages(Through::Value(key), &mut pages)?;
            }
        }
        Ok(self.places.join(nodes).map(|node| Side {
            node,
            pages,
            leaf: false,
        }))
    }

    /// The places the argument `value` is read or moved from, each where it is
    /// read, and what else `reached` says.
    fn value_accesses(
        &self,
        value: IrValueId,
        reached: Reached,
    ) -> Result<Vec<(IrPlaceId, Point)>, StateFailure> {
        let form = self.form;
        let mut accesses = Vec::new();
        let (mut pending, mut visited) = (vec![value], HashSet::new());
        while let Some(value) = pending.pop() {
            if !visited.insert(value) {
                continue;
            }
            let Some(Def::Instruction { block, index }) =
                self.graph.defs.get(value.index()).copied().flatten()
            else {
                continue;
            };
            match &form.blocks[block].instructions[index] {
                IrInstruction::Analysis(
                    IrAnalysisInstruction::Read { place, .. }
                    | IrAnalysisInstruction::Take { place, .. },
                ) => {
                    accesses.push((*place, Point::at(block, index)?));
                    if reached != Reached::Read {
                        pending.extend(form.analysis.places[place.index()].operands());
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. })
                    if reached != Reached::Read =>
                {
                    if reached == Reached::Borrowed {
                        accesses.push((*place, Point::at(block, index)?));
                    }
                    pending.extend(form.analysis.places[place.index()].operands());
                }
                IrInstruction::Define { operation, .. } if reached != Reached::Read => {
                    pending.extend(operation.operands())
                }
                _ => {}
            }
        }
        Ok(accesses)
    }

    /// The places `place` may name at `at`; `None` where one is not known.
    pub(crate) fn place_side(
        &mut self,
        place: IrPlaceId,
        at: Point,
    ) -> Result<Option<Side>, StateFailure> {
        let Some((node, named)) = whole(self.resolve_place(place, at, Subscripts::Classes)?) else {
            return Ok(None);
        };
        let measured = matches!(
            self.form.analysis.places[place.index()].steps.last(),
            Some(IrStep::Measure(_))
        );
        Ok(Some(Side {
            node,
            pages: self.pages(Through::Place(place, at))?,
            leaf: leaf(named) && !measured,
        }))
    }

    /// The places the first `keep` steps of `place` name at `at`; `None` where
    /// one is not known.
    pub(crate) fn above_side(
        &mut self,
        place: IrPlaceId,
        at: Point,
        keep: usize,
    ) -> Result<Option<Side>, StateFailure> {
        let Some(naming) = self.place_naming(place, at, keep)? else {
            return Ok(None);
        };
        let Some((node, _)) = whole(self.named_node(&naming, Subscripts::Classes)?) else {
            return Ok(None);
        };
        Ok(Some(Side {
            node,
            pages: self.pages(Through::Place(place, at))?,
            leaf: false,
        }))
    }

    /// The places the reference variable `holder` names at `at`; `None` where
    /// one is not known.
    pub(crate) fn holder_side(
        &mut self,
        holder: BindingId,
        at: Point,
    ) -> Result<Option<Side>, StateFailure> {
        let Some(reference) = self.held_reference(holder, at)? else {
            return Ok(None);
        };
        let Some((node, _)) = whole(self.reference_node(reference, Subscripts::Classes)?) else {
            return Ok(None);
        };
        let mut pages = Pages::default();
        self.pages_of_reference(reference, &mut pages, &mut HashSet::new())?;
        Ok(Some(Side {
            node,
            pages,
            leaf: false,
        }))
    }

    fn held_reference(
        &mut self,
        holder: BindingId,
        at: Point,
    ) -> Result<Option<ValueId>, StateFailure> {
        match self
            .root_of(IrRootKey::Holder(holder))
            .and_then(|root| self.content_at(root, at))
        {
            Some(content) => self.class(content).map(Some),
            None => Ok(None),
        }
    }

    /// The key sets the reference variable `holder` follows at `at`: no side
    /// where it follows none, and `None` where one is not known.
    pub(crate) fn holder_key_sets(
        &mut self,
        holder: BindingId,
        at: Point,
    ) -> Result<Option<Option<Side>>, StateFailure> {
        match self.held_reference(holder, at)? {
            Some(reference) => self.key_set_side(reference),
            None => Ok(None),
        }
    }

    /// The key sets the call argument `value` follows, as
    /// [`Self::holder_key_sets`] gives them.
    pub(crate) fn argument_key_sets(
        &mut self,
        value: IrValueId,
    ) -> Result<Option<Option<Side>>, StateFailure> {
        let reference = self.class(value)?;
        self.key_set_side(reference)
    }

    fn key_set_side(&mut self, reference: ValueId) -> Result<Option<Option<Side>>, StateFailure> {
        let Some(sets) = self.key_sets(reference)? else {
            return Ok(None);
        };
        let pages = self.pages(Through::KeySets(reference))?;
        Ok(Some(self.places.join(sets.nodes).map(|node| Side {
            node,
            pages,
            leaf: false,
        })))
    }

    /// The length the window `window` has at `at`, where it is one place.
    pub(crate) fn length_at(
        &mut self,
        window: PlaceId,
        at: Point,
    ) -> Result<Option<ValueId>, StateFailure> {
        if !self.places.single(window) {
            return Ok(None);
        }
        let Some((root, mut path)) = self.places.paths(window).pop() else {
            return Ok(None);
        };
        path.push(Step::Measure(CheckedMeasure::Length));
        self.value_at(at, root, &path)
    }

    /// The length the window named by the steps `below` the argument at
    /// `position` has at `at`, whichever of its places it is.
    pub(crate) fn argument_length(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        below: &[Step],
        at: Point,
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(mut naming) = self.argument_naming(call, position)? else {
            return Ok(None);
        };
        naming.extend(below);
        self.held(naming, at, &[Step::Measure(CheckedMeasure::Length)])
    }

    /// The step `part` of a window part with the length its window has at
    /// `at`, where the graph names one window: the one above the part, or
    /// the one above the other side's step at the same position, which is
    /// the same window wherever the two meet. Any other step is itself.
    pub(crate) fn part_at(
        &mut self,
        part: Step,
        above: [Option<PlaceId>; 2],
        at: Point,
    ) -> Result<Step, StateFailure> {
        let Step::Part { part: name, length } = part else {
            return Ok(part);
        };
        for window in above.into_iter().flatten() {
            if let Some(length) = self.length_at(window, at)? {
                return Ok(Step::Part {
                    part: name,
                    length: Some(length),
                });
            }
        }
        Ok(Step::Part { part: name, length })
    }

    /// Whether two roots may be one storage: the targets of one atomic
    /// statement whose states may have one type are compared as one [SHARE-2].
    pub(crate) fn shared(&self, left: IrRootId, right: IrRootId) -> Shared {
        if left == right {
            return Shared::One;
        }
        let form = self.form;
        let held =
            |of: IrRootId| {
                form.blocks.iter().find_map(|block| {
                    block.instructions.iter().zip(&block.origins).find_map(
                        |(instruction, origin)| match instruction {
                            IrInstruction::Analysis(IrAnalysisInstruction::Hold {
                                root, ..
                            }) if *root == of => Some(origin.statement),
                            _ => None,
                        },
                    )
                })
            };
        let (Some(left_statement), Some(right_statement)) = (held(left), held(right)) else {
            return Shared::Apart;
        };
        if left_statement != right_statement {
            return Shared::Apart;
        }
        let ty = |root: IrRootId| form.analysis.roots[root.index()].ty;
        if ty(left) == ty(right) {
            Shared::Aligned
        } else {
            Shared::Apart
        }
    }

    /// What each page among the places reached through `through` was formed
    /// under.
    pub(crate) fn pages(&mut self, through: Through) -> Result<Pages, StateFailure> {
        let mut pages = Pages::default();
        self.note_pages(through, &mut pages)?;
        Ok(pages)
    }

    fn note_pages(&mut self, through: Through, pages: &mut Pages) -> Result<(), StateFailure> {
        match through {
            Through::Itself => Ok(()),
            Through::Place(place, at) => match self.place_naming(place, at, usize::MAX)? {
                Some(naming) => self.pages_of_naming(&naming, at, pages, &mut HashSet::new()),
                None => Ok(()),
            },
            Through::Value(value) => {
                let reference = self.class(value)?;
                self.pages_of_reference(reference, pages, &mut HashSet::new())
            }
            Through::KeySets(reference) => {
                let Some(sets) = self.key_sets(reference)? else {
                    return Ok(());
                };
                for key in sets.keys {
                    self.pages_of_key(key, pages)?;
                }
                for node in sets.described {
                    self.pages_unknown(node, pages);
                }
                Ok(())
            }
        }
    }

    /// The pages on the way to the key set the subscript `key` names: of the
    /// place it was read or formed from there, or of the reference it is.
    fn pages_of_key(&mut self, key: IrValueId, pages: &mut Pages) -> Result<(), StateFailure> {
        let form = self.form;
        if let Some(Def::Instruction { block, index }) =
            self.graph.defs.get(key.index()).copied().flatten()
            && let IrInstruction::Analysis(
                IrAnalysisInstruction::Borrow { place, .. }
                | IrAnalysisInstruction::Read { place, .. }
                | IrAnalysisInstruction::Take { place, .. },
            ) = &form.blocks[block].instructions[index]
        {
            return self.note_pages(Through::Place(*place, Point::at(block, index)?), pages);
        }
        self.note_pages(Through::Value(key), pages)
    }

    /// Notes that no page on the paths of `node` has a known length.
    fn pages_unknown(&self, node: PlaceId, pages: &mut Pages) {
        for step in self.places.along(node) {
            if matches!(self.places.last(step), Some((_, Step::Page(_)))) {
                pages.note(step, None);
            }
        }
    }

    fn pages_of_reference(
        &mut self,
        reference: ValueId,
        pages: &mut Pages,
        seen: &mut HashSet<ValueId>,
    ) -> Result<(), StateFailure> {
        if !seen.insert(reference) {
            return Ok(());
        }
        match self.origin(reference)? {
            None | Some(Origin::Storage(_)) => Ok(()),
            Some(Origin::Joined { arms, .. }) => {
                for arm in arms {
                    self.pages_of_reference(arm, pages, seen)?;
                }
                Ok(())
            }
            Some(Origin::Formed(naming)) => {
                let formed = match self.values.node(reference) {
                    Node::Opaque(formed) => self.graph.defs.get(formed.index()).copied().flatten(),
                    _ => None,
                };
                let Some(Def::Instruction { block, index }) = formed else {
                    return Ok(());
                };
                self.pages_of_naming(&naming, Point::at(block, index)?, pages, seen)
            }
            Some(Origin::Described { .. }) => {
                let Some((node, _)) = whole(self.reference_node(reference, Subscripts::Classes)?)
                else {
                    return Ok(());
                };
                self.pages_unknown(node, pages);
                Ok(())
            }
        }
    }

    /// The pages `naming` selects at `at`, each formed under the length its
    /// window has there, and those of the reference it starts from.
    fn pages_of_naming(
        &mut self,
        naming: &Naming,
        at: Point,
        pages: &mut Pages,
        seen: &mut HashSet<ValueId>,
    ) -> Result<(), StateFailure> {
        let start = match naming.from {
            From::Root(root) => Some(self.root_node(root)?),
            From::Reference(reference) => {
                self.pages_of_reference(reference, pages, seen)?;
                self.reference_node(reference, Subscripts::Classes)?
            }
        };
        if !naming.below.iter().any(|step| matches!(step, Raw::Page(_))) {
            return Ok(());
        }
        let Some((mut node, mut named)) = whole(start) else {
            return Ok(());
        };
        for (kept, raw) in naming.below.iter().enumerate() {
            let (step, under) = self.convert_step(named, *raw, Subscripts::Classes, None)?;
            (node, named) = (self.places.step(node, step), under);
            if matches!(raw, Raw::Page(_)) {
                let window = Naming {
                    from: naming.from,
                    below: naming.below[..kept].to_vec(),
                };
                let length = self.held(window, at, &[Step::Measure(CheckedMeasure::Length)])?;
                pages.note(node, length);
            }
        }
        Ok(())
    }
}
