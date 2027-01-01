//! The words an overlapped execution reads before the source does
//! (`crate::semantic::overlap::added`), as places: the measures a run or a
//! window stores and the `Box` pointers a path follows.

use super::sides::{Pages, Side, Through};
use super::table::Subscripts;
use super::targets::Naming;
use super::types::Named;
use super::values::Step;
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisCall, IrPlaceId, IrStep};
use crate::semantic::calls::Entries;
use crate::semantic::model::{
    CheckedMeasure, CheckedNominalKind, CheckedType, MeasureCell, WindowShape,
};
use crate::semantic::overlap::added::{CopiedEnd, CopiedWord, KeptEnd, KeptPath, KeptStep};
use crate::semantic::place_graph::PlaceId;

/// A word, or one word of each of several places.
#[derive(Clone, Debug)]
pub(crate) struct Word {
    pub(crate) side: Side,
    /// Whether it is a `Box` pointer, of which `side` is the slot: a write
    /// behind the pointer leaves the word as it is.
    pub(crate) pointer: bool,
}

/// How many words are looked for below one place. Past them the place stands
/// for all of them.
const WORDS: usize = 64;

/// The words found so far, each reached through `pages`.
struct Words {
    found: Vec<Word>,
    /// What each of `found` is, below where the walk of the paths began.
    named: Vec<CopiedWord>,
    /// The steps the walk has taken from there.
    steps: Vec<KeptStep>,
    pages: Pages,
}

impl Words {
    fn new(pages: Pages) -> Self {
        Self {
            found: Vec::new(),
            named: Vec::new(),
            steps: Vec::new(),
            pages,
        }
    }

    fn push(&mut self, node: PlaceId, end: CopiedEnd) {
        self.found.push(Word {
            side: Side {
                node,
                pages: self.pages.clone(),
                leaf: false,
            },
            pointer: end == CopiedEnd::Pointer,
        });
        self.named.push(CopiedWord {
            steps: self.steps.clone(),
            end,
        });
    }
}

impl State<'_> {
    /// The words each of `paths` names below what the reference argument at
    /// `position` names, and the pointers on the way to that; `None` where a
    /// place is not known.
    pub(crate) fn kept_words(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        paths: &[KeptPath],
    ) -> Result<Option<Vec<Word>>, StateFailure> {
        let Some((naming, pages)) = self.argument_named(call, position)? else {
            return Ok(None);
        };
        let Some((node, named)) = self.whole_node(&naming)? else {
            return Ok(None);
        };
        let mut words = Words::new(pages);
        for slot in self.slots_above(node) {
            words.push(slot, CopiedEnd::Pointer);
        }
        for path in paths {
            if !self.path_words((node, named), path, &mut words)? {
                return Ok(None);
            }
        }
        Ok(Some(words.found))
    }

    /// The words `path` names below where the first `at` steps of the entry
    /// `entry` of the row `row` of `call` lead to, below the argument at
    /// `position`, each with what it is below there; `None` where a place is
    /// not known.
    pub(crate) fn copied_words(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        (row, entry, at): (Entries, usize, usize),
        path: &KeptPath,
    ) -> Result<Option<Vec<(Word, CopiedWord)>>, StateFailure> {
        let Some((from, named, pages)) = self.entry_node(call, position, (row, entry, at))? else {
            return Ok(None);
        };
        let mut words = Words::new(pages);
        Ok(self
            .path_words((from, named), path, &mut words)?
            .then(|| words.found.into_iter().zip(words.named).collect()))
    }

    /// Where the first `at` steps of the entry `entry` of the row `row` of
    /// `call` lead to, below the argument at `position`.
    fn entry_node(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        (row, entry, at): (Entries, usize, usize),
    ) -> Result<Option<(PlaceId, Named, Pages)>, StateFailure> {
        let Some((mut naming, pages)) = self.argument_named(call, position)? else {
            return Ok(None);
        };
        let Some(mut below) = self
            .row_entries(call, position, row)?
            .filter(|entries| entry < entries.len())
            .map(|mut entries| entries.swap_remove(entry))
        else {
            return Ok(None);
        };
        below.truncate(at);
        naming.below.extend(below);
        Ok(self
            .whole_node(&naming)?
            .map(|(node, named)| (node, named, pages)))
    }

    /// The length of the window that the first `at` steps of the entry
    /// `entry` of the written row of `call` lead to, below the argument at
    /// `position`; no word where they lead to a run whose length no operation
    /// changes, and `None` where the place is not known.
    pub(crate) fn run_length_word(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        (entry, at): (usize, usize),
    ) -> Result<Option<Vec<Word>>, StateFailure> {
        let Some((node, named, pages)) =
            self.entry_node(call, position, (Entries::Writes, entry, at))?
        else {
            return Ok(None);
        };
        let window = matches!(
            named,
            Named::Value(CheckedType::Window {
                shape: WindowShape::Slots,
                ..
            })
        );
        let mut words = Words::new(pages);
        if window {
            let length = self
                .places
                .step(node, Step::Measure(CheckedMeasure::Length));
            words.push(length, CopiedEnd::Measure(CheckedMeasure::Length));
        }
        Ok(Some(words.found))
    }

    /// The pointers loaded where a reference to `place` is formed at `at`;
    /// `None` where one is not known.
    pub(crate) fn formation_words(
        &mut self,
        place: IrPlaceId,
        at: Point,
    ) -> Result<Option<Vec<Word>>, StateFailure> {
        let steps = &self.form.analysis.places[place.index()].steps;
        let mut words = Vec::new();
        for (keep, _) in steps
            .iter()
            .enumerate()
            .filter(|(_, step)| **step == IrStep::Deref)
        {
            match self.above_side(place, at, keep)? {
                Some(side) => words.push(Word {
                    side,
                    pointer: true,
                }),
                None => return Ok(None),
            }
        }
        Ok(Some(words))
    }

    /// The measures of the run whose element the last subscript of `place`
    /// selects at `at`, and the pointers on the way to it; no word where
    /// `place` has no subscript, and `None` where one is not known.
    pub(crate) fn run_words(
        &mut self,
        place: IrPlaceId,
        at: Point,
    ) -> Result<Option<Vec<Word>>, StateFailure> {
        let steps = &self.form.analysis.places[place.index()].steps;
        let Some(keep) = steps
            .iter()
            .rposition(|step| matches!(step, IrStep::Index { .. }))
        else {
            return Ok(Some(Vec::new()));
        };
        let Some(naming) = self.place_naming(place, at, keep)? else {
            return Ok(None);
        };
        let Some((node, named)) = self.whole_node(&naming)? else {
            return Ok(None);
        };
        let mut words = Words::new(self.pages(Through::Place(place, at))?);
        for slot in self.slots_above(node) {
            words.push(slot, CopiedEnd::Pointer);
        }
        self.measure_words((node, named), &mut words);
        Ok(Some(words.found))
    }

    /// Whether every path of `node` goes through more `Box` pointers than
    /// `slot` has above it, so that what is behind the pointer `slot` holds is
    /// all it can meet of it.
    pub(crate) fn behind(&self, node: PlaceId, slot: PlaceId) -> bool {
        // More paths than this are not told apart.
        const PATHS: usize = 16;
        let pointers = |node| {
            let paths = self.places.distinct(node, PATHS)?;
            paths
                .into_iter()
                .map(|(_, steps)| {
                    let unknown = steps.iter().any(|step| matches!(step, Step::Tail(_)));
                    (!unknown).then(|| steps.iter().filter(|step| **step == Step::Deref).count())
                })
                .collect::<Option<Vec<_>>>()
        };
        let (Some(node), Some(slot)) = (pointers(node), pointers(slot)) else {
            return false;
        };
        node.iter().min() > slot.iter().max()
    }

    fn argument_named(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
    ) -> Result<Option<(Naming, Pages)>, StateFailure> {
        let (Some(argument), Some(naming)) = (
            call.arguments.get(position),
            self.argument_naming(call, position)?,
        ) else {
            return Ok(None);
        };
        let pages = self.pages(Through::Value(argument.value))?;
        Ok(Some((naming, pages)))
    }

    fn whole_node(&mut self, naming: &Naming) -> Result<Option<(PlaceId, Named)>, StateFailure> {
        Ok(self
            .named_node(naming, Subscripts::Classes)?
            .filter(|placed| placed.unresolved.is_empty())
            .and_then(|placed| placed.node))
    }

    /// The slot of each pointer the paths of `node` follow.
    fn slots_above(&self, node: PlaceId) -> Vec<PlaceId> {
        self.places
            .along(node)
            .into_iter()
            .filter_map(|node| match self.places.last(node) {
                Some((slot, Step::Deref)) => Some(slot),
                _ => None,
            })
            .collect()
    }

    /// Adds the measures that what `named` says of `node` stores. A run that a
    /// reference names holds its length itself.
    fn measure_words(&mut self, (node, named): (PlaceId, Named), words: &mut Words) {
        for measure in [
            CheckedMeasure::Length,
            CheckedMeasure::Capacity,
            CheckedMeasure::Head,
        ] {
            self.measure_word((node, named), measure, words);
        }
    }

    fn measure_word(
        &mut self,
        (node, named): (PlaceId, Named),
        measure: CheckedMeasure,
        words: &mut Words,
    ) {
        let Named::Value(ty) = named else {
            return;
        };
        let stored = ty.measured().is_some_and(|measured| {
            matches!(
                measure.cell(measured),
                MeasureCell::ExactRuntime | MeasureCell::Bounded
            )
        });
        if stored {
            let word = self.places.step(node, Step::Measure(measure));
            words.push(word, CopiedEnd::Measure(measure));
        }
    }

    /// Adds the words `path` names below `from`; whether every one is known.
    fn path_words(
        &mut self,
        from: (PlaceId, Named),
        path: &KeptPath,
        words: &mut Words,
    ) -> Result<bool, StateFailure> {
        let (mut node, mut named) = from;
        words.steps.clear();
        for kept in &path.steps {
            let step = match *kept {
                KeptStep::Field(field) => Step::Field(field),
                KeptStep::Payload { variant, field } => Step::Payload { variant, field },
                KeptStep::Deref => {
                    words.push(node, CopiedEnd::Pointer);
                    Step::Deref
                }
                KeptStep::Element => {
                    self.measure_words((node, named), words);
                    Step::Index(self.unspecified())
                }
            };
            let Ok(under) = self.types.step(named, &step, |_| None) else {
                return Ok(false);
            };
            (node, named) = (self.places.step(node, step), under);
            words.steps.push(*kept);
        }
        match path.end {
            KeptEnd::Measure(measure) => self.measure_word((node, named), measure, words),
            KeptEnd::Header => self.measure_words((node, named), words),
            KeptEnd::Below => {
                let most = words.found.len() + WORDS;
                let before = words.found.len();
                if !self.words_below((node, named), &mut Vec::new(), most, words)? {
                    words.found.truncate(before);
                    words.named.truncate(before);
                    words.steps.truncate(path.steps.len());
                    words.push(node, CopiedEnd::Below);
                }
            }
        }
        Ok(true)
    }

    /// Adds every measure and pointer of what `named` says of `node`, behind a
    /// pointer too; whether they are all there, where `most` is how many there
    /// may be and `boxes` are the types of the pointers around it.
    fn words_below(
        &mut self,
        (node, named): (PlaceId, Named),
        boxes: &mut Vec<CheckedType>,
        most: usize,
        words: &mut Words,
    ) -> Result<bool, StateFailure> {
        if words.found.len() > most {
            return Ok(false);
        }
        self.measure_words((node, named), words);
        let elements = match named {
            Named::Value(ty) => ty.storage_element().is_some(),
            Named::Run(_) => true,
            Named::Tag(_) => false,
        };
        if elements {
            let step = Step::Index(self.unspecified());
            let under = self.types.step(named, &step, |_| None)?;
            let node = self.places.step(node, step);
            words.steps.push(KeptStep::Element);
            let known = self.words_below((node, under), boxes, most, words)?;
            words.steps.pop();
            return Ok(known);
        }
        let Named::Value(ty) = named else {
            return Ok(true);
        };
        let parts = match self.types.nominal(ty) {
            Some(CheckedNominalKind::Struct { fields }) => (0..)
                .zip(fields)
                .map(|(field, declared)| (field, declared.ty))
                .collect::<Vec<_>>(),
            Some(CheckedNominalKind::Box { content, .. }) => {
                let content = content.read();
                words.push(node, CopiedEnd::Pointer);
                if boxes.contains(&ty) {
                    return Ok(false);
                }
                boxes.push(ty);
                let inside = self.places.step(node, Step::Deref);
                words.steps.push(KeptStep::Deref);
                let known =
                    self.words_below((inside, Named::Value(content)), boxes, most, words)?;
                words.steps.pop();
                boxes.pop();
                return Ok(known);
            }
            _ => Vec::new(),
        };
        for (field, ty) in parts {
            let part = self.places.step(node, Step::Field(field));
            words.steps.push(KeptStep::Field(field));
            if !self.words_below((part, Named::Value(ty)), boxes, most, words)? {
                return Ok(false);
            }
            words.steps.pop();
        }
        Ok(true)
    }

    /// The paths a leaf's copy keeps for the argument at `position` of `call`:
    /// what each entry of the declared row names, or all of the argument where
    /// the row is not known.
    pub(crate) fn kept_paths(&self, call: &IrAnalysisCall, position: usize) -> Vec<KeptPath> {
        let whole = || {
            vec![KeptPath {
                steps: Vec::new(),
                end: KeptEnd::Below,
            }]
        };
        let Some(callee) = self.callees.get(call.callee.0 as usize) else {
            return whole();
        };
        let mut paths = Vec::new();
        for entries in [Entries::Reads, Entries::Writes] {
            let Some(entries) = call.row(callee, position, entries) else {
                return whole();
            };
            for path in entries
                .iter()
                .map(|entry| crate::semantic::overlap::added::kept(entry))
            {
                if !paths.contains(&path) {
                    paths.push(path);
                }
            }
        }
        paths
    }
}
