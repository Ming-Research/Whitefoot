//! What the structural checker asks of two sets of places, found by one walk
//! of the graph that holds them.
//!
//! Each pair of paths ends in one [`Meeting`], built step by step from the
//! roots by [`separation`], the one table of steps [OWN-7, WIN-2], and by
//! [`position`], the table of the positions a proof may still separate. The
//! walk gives the meetings that some pair of paths ends in; it holds no path.

use super::{
    CapturedRange, CapturedValue, PlaceRoot, PlaceStep, ResolvedPlace, SeparationOracle,
    StepSeparation, UnprovedSeparations, WindowPart, separation, steps_provably_same,
};
use crate::semantic::model::{BindingId, CheckedCallSeparationPositions, CheckedMeasure};
use crate::semantic::place_graph::{Fold, Meets, Next};
use crate::semantic::storage_depth::Selected;
use crate::syntax::NodeId;

/// One step of a kept path. A call forms an entry's path from its actual's
/// own path and the steps the callee's row appends; those are `supplied`,
/// since no obligation at the call bounds the values they take [EFF-5].
///
/// A captured value is equal to another without regard to the source it was
/// read from. A rejection spells that source, so here it tells two steps, and
/// with them two nodes of the graph, apart.
#[derive(Clone, Copy, Debug)]
pub(crate) struct KeptStep {
    pub(crate) step: PlaceStep,
    pub(crate) supplied: bool,
}

impl KeptStep {
    fn sources(self) -> impl Iterator<Item = Option<NodeId>> {
        self.step.captured().map(|value| value.source)
    }
}

impl PartialEq for KeptStep {
    fn eq(&self, other: &Self) -> bool {
        (self.step, self.supplied) == (other.step, other.supplied)
            && self.sources().eq(other.sources())
    }
}

impl Eq for KeptStep {}

impl std::hash::Hash for KeptStep {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.step, self.supplied).hash(state);
        for source in self.sources() {
            source.hash(state);
        }
    }
}

/// What one pair of steps gives the positions two overlapping paths may
/// still be separated by.
#[allow(
    clippy::large_enum_variant,
    reason = "each answer is matched where it is given, and none is kept"
)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PositionAt {
    /// The steps are one step, so the next pair is compared.
    Same,
    Candidate {
        position: CheckedCallSeparationPositions,
        /// The two paths' coordinate frames differ below, so no later pair is
        /// a candidate.
        last: bool,
        /// The position is beside a part of the window above.
        window: bool,
    },
    /// The steps differ where no position's value matters.
    End,
}

/// The candidate of one pair of steps. Index suffixes remain candidates; a
/// divergence with a range step is the final candidate because its coordinate
/// frames then differ, whether against another range or against an index, and
/// so is a position beside a window's `next` or `free`, which [WIN-2]
/// separates by a bound on that window's length. Beside `last` or `filled` a
/// position overlaps whatever its value.
pub(crate) fn position(left: PlaceStep, right: PlaceStep) -> PositionAt {
    let candidate = |position, last, window| PositionAt::Candidate {
        position,
        last,
        window,
    };
    match (left, right) {
        (PlaceStep::Index(first), PlaceStep::Index(second))
        | (PlaceStep::Page(first), PlaceStep::Page(second))
            if first.provably_same(second) =>
        {
            PositionAt::Same
        }
        (PlaceStep::Range(first), PlaceStep::Range(second))
            if first.start.provably_same(second.start) && first.end.provably_same(second.end) =>
        {
            PositionAt::Same
        }
        // [SHARE-2] positions below two selections separate nothing, and two
        // unknown selections are not one.
        (PlaceStep::Entries(first), PlaceStep::Entries(second)) => {
            if first.provably_same(second) {
                PositionAt::Same
            } else {
                PositionAt::End
            }
        }
        (PlaceStep::Index(first), PlaceStep::Index(second)) => candidate(
            CheckedCallSeparationPositions::Indices(first, second),
            false,
            false,
        ),
        (PlaceStep::Page(first), PlaceStep::Page(second)) => candidate(
            CheckedCallSeparationPositions::Indices(first, second),
            true,
            false,
        ),
        (PlaceStep::Range(first), PlaceStep::Range(second)) => candidate(
            CheckedCallSeparationPositions::Ranges(first, second),
            true,
            false,
        ),
        (PlaceStep::Index(index), PlaceStep::Range(range))
        | (PlaceStep::Range(range), PlaceStep::Index(index)) => candidate(
            CheckedCallSeparationPositions::IndexOutsideRange(index, range),
            true,
            false,
        ),
        (PlaceStep::Index(index), PlaceStep::Part(WindowPart::Next | WindowPart::Free))
        | (PlaceStep::Part(WindowPart::Next | WindowPart::Free), PlaceStep::Index(index)) => {
            candidate(CheckedCallSeparationPositions::Live(index), true, true)
        }
        (PlaceStep::Range(range), PlaceStep::Part(WindowPart::Next | WindowPart::Free))
        | (PlaceStep::Part(WindowPart::Next | WindowPart::Free), PlaceStep::Range(range)) => {
            candidate(
                CheckedCallSeparationPositions::RangeWithinLength(range),
                true,
                true,
            )
        }
        (first, second) if first == second => PositionAt::Same,
        _ => PositionAt::End,
    }
}

/// The ordered positions an admitted [OWN-7] family can still separate two
/// paths by, with the window a position beside one of its parts reads; `None`
/// where there is no such position.
pub(crate) fn separable_by_position(
    left: &ResolvedPlace,
    right: &ResolvedPlace,
) -> Option<(
    Vec<CheckedCallSeparationPositions>,
    Option<ResolvedPlace>,
)> {
    let mut candidates = Vec::new();
    let mut window = None;
    for (depth, (one, other)) in left.path.iter().zip(&right.path).enumerate() {
        match position(*one, *other) {
            PositionAt::Same => {}
            PositionAt::Candidate {
                position,
                last,
                window: beside_part,
            } => {
                candidates.push(position);
                if beside_part {
                    window = Some(ResolvedPlace {
                        atomic_aliases: left.atomic_aliases.clone(),
                        root: left.root,
                        path: left.path[..depth].to_vec(),
                    });
                }
                if last {
                    break;
                }
            }
            PositionAt::End => break,
        }
    }
    (!candidates.is_empty()).then_some((candidates, window))
}

/// The proofs a comparison starts from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Known {
    /// Two places of one state, each formed or kept valid under its bounds
    /// [`UnprovedSeparations`].
    OneState,
    /// Two entries of a call's row, in the call's entry state. An index or
    /// range of an actual's own path was formed there or is named by a
    /// reference valid only while its bound holds; one the row supplies is
    /// bounded by nothing until the entailment fragment proves it
    /// [EFF-5, WIN-2].
    CallEntry,
    /// Captures from every state in a block, which no one length bounds
    /// [HOLD-1].
    Block,
}

/// The oracle of one pair of steps.
struct StepOracle {
    known: Known,
    supplied: bool,
}

impl SeparationOracle for StepOracle {
    fn indices_distinct(&self, _left: CapturedValue, _right: CapturedValue) -> bool {
        false
    }

    fn ranges_disjoint(&self, _left: CapturedRange, _right: CapturedRange) -> bool {
        false
    }

    fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
        false
    }

    /// A part is named only by a row, so the index or range beside it is the
    /// only step of the two a row need not have supplied.
    fn index_is_live(&self, window: &ResolvedPlace, index: CapturedValue) -> bool {
        match self.known {
            Known::OneState => UnprovedSeparations.index_is_live(window, index),
            Known::CallEntry => !self.supplied,
            Known::Block => false,
        }
    }

    fn range_within_length(&self, window: &ResolvedPlace, range: CapturedRange) -> bool {
        match self.known {
            Known::OneState => UnprovedSeparations.range_within_length(window, range),
            Known::CallEntry => !self.supplied,
            Known::Block => false,
        }
    }

    fn window_length_is_shared(&self, window: &ResolvedPlace) -> bool {
        match self.known {
            Known::OneState | Known::CallEntry => {
                UnprovedSeparations.window_length_is_shared(window)
            }
            Known::Block => false,
        }
    }
}

/// How a step reads in a comparison: itself or another step, or `None` where
/// the path ends above it.
pub(crate) type Reading<'r> = &'r dyn Fn(PlaceStep) -> Option<PlaceStep>;

/// One question of two sets of places.
#[derive(Clone, Copy)]
pub(crate) struct Comparison<'r> {
    pub(crate) known: Known,
    /// Which positions the caller can ask a proof about.
    pub(crate) admits: &'r dyn Fn(CheckedCallSeparationPositions) -> bool,
    pub(crate) reading: Option<Reading<'r>>,
    /// Keep what [`Meeting::may_be_prefix`] reads.
    pub(crate) prefix: bool,
    /// Keep the step of the right path below the left path's end.
    pub(crate) window: bool,
    /// Keep whether the right path reaches the support of one of the left
    /// path's selections, also where the two are separated below it.
    pub(crate) support: bool,
    /// The aliases of an atomic root, by the set's number.
    pub(crate) aliases: &'r [Vec<BindingId>],
}

const fn every(_position: CheckedCallSeparationPositions) -> bool {
    true
}

impl Comparison<'_> {
    /// Overlap and positions alone.
    pub(crate) const fn of(known: Known) -> Self {
        Self {
            known,
            admits: &every,
            reading: None,
            prefix: false,
            window: false,
            support: false,
            aliases: &[],
        }
    }

    pub(crate) const fn prefix(known: Known) -> Self {
        Self {
            prefix: true,
            ..Self::of(known)
        }
    }

    pub(crate) const WINDOW: Self = Self {
        window: true,
        ..Self::prefix(Known::OneState)
    };
}

/// The positions met on the way to two paths' first other divergence.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
struct Positions {
    any: bool,
    admitted: bool,
    window: bool,
    ended: bool,
}

/// Which of two overlapping paths is the longer.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
enum Longer {
    #[default]
    Neither,
    Left,
    Right,
}

/// The step of a path one below a window it is in [OP-10]. The two may reach
/// the window by different numbers of steps, so it is told by the storage
/// depth of the path above it [`ResolvedPlace::step_below`].
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) enum BelowWindow {
    /// The path ends at the window, or its step there names no bound a proof
    /// can ask about.
    #[default]
    Unbounded,
    /// An index, a range, or a page with its captured extent.
    Bounded,
    /// A descriptor word.
    Measure,
}

/// The bound [OP-10] asks about of the step one below a window, or what the
/// step is where it asks about none.
pub(crate) fn below_window(
    step: Option<PlaceStep>,
) -> Result<CheckedCallSeparationPositions, BelowWindow> {
    match step {
        Some(PlaceStep::Index(index)) => Ok(CheckedCallSeparationPositions::Live(index)),
        Some(PlaceStep::Range(range)) => {
            Ok(CheckedCallSeparationPositions::RangeWithinLength(range))
        }
        // A page's captured extent ends at or below the length its formation
        // read, so that length is the page's bound.
        Some(PlaceStep::Page(page)) => page
            .page_extent()
            .map(CheckedCallSeparationPositions::PageWithinLength)
            .ok_or(BelowWindow::Unbounded),
        Some(PlaceStep::Measure(_)) => Err(BelowWindow::Measure),
        // Descendant covers do not supply a captured endpoint here.
        _ => Err(BelowWindow::Unbounded),
    }
}

/// Which of two paths went through a selection of a map's entries at the step
/// above, where the two selected apart from each other [SHARE-2]. Only the
/// next step says whether such a path names an entry or the selection's
/// length, which is its key set's and lies in no entry.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Selections {
    #[default]
    Neither,
    /// The left path did, and the right one selected an entry by a key.
    Left,
    Right,
    Both,
}

impl Selections {
    const fn at(left: PlaceStep, right: PlaceStep) -> Self {
        match (left, right) {
            (PlaceStep::Entries(_), PlaceStep::Entries(_)) => Self::Both,
            (PlaceStep::Entries(_), PlaceStep::Index(_)) => Self::Left,
            (PlaceStep::Index(_), PlaceStep::Entries(_)) => Self::Right,
            _ => Self::Neither,
        }
    }

    /// Whether the next steps name the length of a selection beside an entry
    /// [MSR-2], as [`super::entries_length_beside_entry`] reads two paths.
    const fn length_beside_entry(self, left: Option<PlaceStep>, right: Option<PlaceStep>) -> bool {
        const fn length(step: Option<PlaceStep>) -> bool {
            matches!(step, Some(PlaceStep::Measure(_)))
        }
        const fn entry(step: Option<PlaceStep>) -> bool {
            matches!(step, Some(PlaceStep::Index(_)))
        }
        match self {
            Self::Neither => false,
            Self::Left => length(left),
            Self::Right => length(right),
            Self::Both => length(left) && entry(right) || entry(left) && length(right),
        }
    }
}

/// How two paths that no step separates stand to each other.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Meeting {
    /// A step separated the two; kept only for `support`.
    apart: bool,
    /// The two may be one storage and no later step can separate them.
    met: bool,
    selections: Selections,
    positions: Positions,
    /// The right path's storage depth less the left's, in half levels, each
    /// without what a run it ends at adds.
    depth: i32,
    /// What each path selects so far.
    left_selects: Selected,
    right_selects: Selected,
    /// Every pair of steps provably selects one storage.
    same: bool,
    /// Every pair of steps does, or is two positions of one shape.
    exchange: bool,
    cover: bool,
    longer: Longer,
    below: Option<BelowWindow>,
    /// The right path goes on below that step.
    further: bool,
    support: bool,
    left_cut: bool,
    right_cut: bool,
}

impl Meeting {
    const START: Self = Self {
        apart: false,
        met: false,
        selections: Selections::Neither,
        positions: Positions {
            any: false,
            admitted: false,
            window: false,
            ended: false,
        },
        depth: 0,
        left_selects: Selected::Place,
        right_selects: Selected::Place,
        same: true,
        exchange: true,
        cover: false,
        longer: Longer::Neither,
        below: None,
        further: false,
        support: false,
        left_cut: false,
        right_cut: false,
    };

    /// Whether some position the caller admits may separate the two.
    pub(crate) const fn admitted(self) -> bool {
        self.positions.admitted
    }

    /// Whether a position beside a part of a window is among them.
    pub(crate) const fn beside_part(self) -> bool {
        self.positions.window
    }

    /// Whether the left path provably selects the storage of the right path
    /// or one that contains it [`ResolvedPlace::contains`].
    fn left_contains(self) -> bool {
        self.same && self.longer != Longer::Left
    }

    fn right_contains(self) -> bool {
        self.same && self.longer != Longer::Right
    }

    /// [`ResolvedPlace::may_be_prefix_of`] of the left path.
    pub(crate) fn may_be_prefix(self, include_equal: bool) -> bool {
        if self.cover {
            return !self.right_contains() || include_equal && self.left_contains();
        }
        let depth = self.below_left();
        if include_equal { depth >= 0 } else { depth > 0 }
    }

    /// How many half levels the right path ends below the left one.
    const fn below_left(self) -> i32 {
        self.depth + self.right_selects.at_end() - self.left_selects.at_end()
    }

    /// What the right path's next step, `step`, is to the left path, which
    /// ended above it: `None` while the right path has not reached the left
    /// one's level, as after a run, whose element is one step further.
    fn next_below(self, step: PlaceStep) -> Option<BelowWindow> {
        // Steps below a cover say nothing of levels, and no bound below one is
        // proved.
        if !self.cover {
            match self.below_left() {
                ..0 => return None,
                0 => {}
                // The step was passed beside a step of the left path.
                1.. => return Some(BelowWindow::Unbounded),
            }
        }
        Some(match below_window(Some(step)) {
            Ok(_) => BelowWindow::Bounded,
            Err(below) => below,
        })
    }

    /// [`ResolvedPlace::exchange_safe`] of two paths that overlap.
    pub(crate) fn exchange_safe(self) -> bool {
        self.exchange && self.longer == Longer::Neither
    }

    /// The right path's step one below the left path's end, a window.
    pub(crate) fn below(self) -> BelowWindow {
        self.below.unwrap_or_default()
    }

    /// Whether the right path is one descriptor word of the left path.
    pub(crate) fn is_descriptor(self) -> bool {
        self.below == Some(BelowWindow::Measure) && !self.further
    }

    /// Whether the right path reaches the support of a selection of the left.
    pub(crate) const fn reaches_support(self) -> bool {
        self.support
    }
}

/// A root with the number of its alias set.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct KeptRoot {
    pub(crate) root: PlaceRoot,
    pub(super) aliases: u32,
}

/// [`ResolvedPlace::roots_overlap`] of two kept roots.
fn roots_overlap(aliases: &[Vec<BindingId>], left: KeptRoot, right: KeptRoot) -> bool {
    let aliased = |of: KeptRoot, root: PlaceRoot| match root {
        PlaceRoot::Binding(binding) => aliases
            .get(of.aliases as usize)
            .is_some_and(|set| set.contains(&binding)),
        PlaceRoot::Constant(_) => false,
    };
    left.root == right.root || aliased(left, right.root) || aliased(right, left.root)
}

/// The pairs of which the left path contains the right one
/// [`ResolvedPlace::contains`]. No step separates a pair here: a path contains
/// itself also through a run whose literal ends make it empty, which
/// [`separation`] tells apart from itself.
pub(super) struct Containment<'k> {
    pub(super) aliases: &'k [Vec<BindingId>],
}

impl Fold for Containment<'_> {
    type Root = KeptRoot;
    type Step = KeptStep;
    type State = ();

    fn roots(&self, left: KeptRoot, right: KeptRoot) -> Option<()> {
        roots_overlap(self.aliases, left, right).then_some(())
    }

    fn both(&self, (): (), left: KeptStep, right: KeptStep) -> Option<()> {
        steps_provably_same(left.step, right.step).then_some(())
    }

    fn left_on(&self, (): (), _step: KeptStep) -> Option<()> {
        None
    }

    fn right_on(&self, (): (), _step: KeptStep) -> Option<()> {
        Some(())
    }
}

/// The window of a question no answer to which reads the window's own path.
const WINDOW: ResolvedPlace = ResolvedPlace::binding(BindingId(0));

/// Whether each place of one set overlaps some place of another [OWN-7], both
/// of one state, as [`super::places_overlap`] compares two places under
/// [`UnprovedSeparations`].
pub(super) struct Reached<'k> {
    /// The roots whose places are asked about.
    pub(super) asked: &'k dyn Fn(PlaceRoot) -> bool,
    pub(super) aliases: &'k [Vec<BindingId>],
}

impl Meets for Reached<'_> {
    type Root = KeptRoot;
    type Step = KeptStep;
    /// Which paths selected entries of one map apart from each other at the
    /// step above: only the next step says whether they meet [SHARE-2].
    type State = Selections;

    fn asks(&self, root: KeptRoot) -> bool {
        (self.asked)(root.root)
    }

    fn roots(&self, left: KeptRoot, right: KeptRoot) -> Option<Selections> {
        roots_overlap(self.aliases, left, right).then_some(Selections::Neither)
    }

    fn next(&self, above: Selections, left: Option<KeptStep>, right: Option<KeptStep>) -> Next<Selections> {
        let (left, right) = (left.map(|kept| kept.step), right.map(|kept| kept.step));
        if above != Selections::Neither {
            return if above.length_beside_entry(left, right) { Next::Apart } else { Next::Meet };
        }
        let (Some(left), Some(right)) = (left, right) else {
            return Next::Meet;
        };
        match separation(&UnprovedSeparations, &WINDOW, left, right) {
            StepSeparation::Separate => Next::Apart,
            StepSeparation::Same => Next::Below(Selections::Neither),
            StepSeparation::Overlapping => match Selections::at(left, right) {
                Selections::Neither => Next::Meet,
                selections => Next::Below(selections),
            },
        }
    }
}

impl Comparison<'_> {
    fn read(&self, step: PlaceStep) -> Option<PlaceStep> {
        self.reading.map_or(Some(step), |reading| reading(step))
    }

    /// A state no later step can change is one state.
    fn kept(&self, state: Meeting) -> Option<Meeting> {
        if !state.apart {
            return Some(state);
        }
        state.support.then_some(Meeting {
            apart: true,
            support: true,
            ..Meeting::START
        })
    }

    /// Whether the next steps set the length of a selection apart from an
    /// entry; `state` is then past the selection.
    fn past_selection(
        state: &mut Meeting,
        left: Option<PlaceStep>,
        right: Option<PlaceStep>,
    ) -> bool {
        let apart = std::mem::take(&mut state.selections).length_beside_entry(left, right);
        state.apart |= apart;
        apart
    }

    /// Whether a left step that selects an element makes the right path, at
    /// `beside` or at an end or cut above it, reach what the selection reads
    /// [HOLD-1].
    fn supports(&self, state: Meeting, step: PlaceStep, beside: Option<PlaceStep>) -> bool {
        let selects = matches!(
            step,
            PlaceStep::Index(_)
                | PlaceStep::Entries(_)
                | PlaceStep::Page(_)
                | PlaceStep::Range(_)
                | PlaceStep::Part(_)
        );
        selects
            && !state
                .selections
                .length_beside_entry(Some(PlaceStep::Measure(CheckedMeasure::Length)), beside)
            && (state.met
                || state.right_cut
                || beside.is_none_or(|beside| {
                    [
                        CheckedMeasure::Length,
                        CheckedMeasure::Capacity,
                        CheckedMeasure::Head,
                    ]
                    .into_iter()
                    .any(|measure| {
                        self.separate(PlaceStep::Measure(measure), beside, false)
                            != StepSeparation::Separate
                    })
                }))
    }

    fn separate(&self, left: PlaceStep, right: PlaceStep, supplied: bool) -> StepSeparation {
        separation(
            &StepOracle {
                known: self.known,
                supplied,
            },
            &WINDOW,
            left,
            right,
        )
    }
}

impl Fold for Comparison<'_> {
    type Root = KeptRoot;
    type Step = KeptStep;
    type State = Meeting;

    fn roots(&self, left: KeptRoot, right: KeptRoot) -> Option<Meeting> {
        roots_overlap(self.aliases, left, right).then_some(Meeting::START)
    }

    fn both(&self, above: Meeting, left: KeptStep, right: KeptStep) -> Option<Meeting> {
        let mut state = above;
        if state.apart || state.left_cut {
            return Some(state);
        }
        let (one, other) = (self.read(left.step), self.read(right.step));
        if self.support
            && let Some(one) = one
        {
            state.support |= self.supports(state, one, other);
        }
        if Self::past_selection(&mut state, one, other) {
            return self.kept(state);
        }
        state.left_cut |= one.is_none();
        state.right_cut |= other.is_none();
        let (Some(one), Some(other)) = (one, other) else {
            return Some(state);
        };
        if state.right_cut {
            return Some(state);
        }
        let same = steps_provably_same(one, other);
        if self.prefix {
            let (left_depth, left_selects) = state.left_selects.then(one.selects());
            let (right_depth, right_selects) = state.right_selects.then(other.selects());
            state.depth += right_depth - left_depth;
            (state.left_selects, state.right_selects) = (left_selects, right_selects);
            state.cover |= matches!(one, PlaceStep::Descendant(_))
                || matches!(other, PlaceStep::Descendant(_));
        }
        state.same &= same;
        state.exchange &= same
            || matches!(
                (one, other),
                (PlaceStep::Index(_), PlaceStep::Index(_))
                    | (PlaceStep::Entries(_), PlaceStep::Entries(_))
            );
        if !state.met {
            let supplied = match (one, other) {
                (PlaceStep::Part(_), _) => right.supplied,
                (_, PlaceStep::Part(_)) => left.supplied,
                _ => false,
            };
            match self.separate(one, other, supplied) {
                StepSeparation::Separate => state.apart = true,
                StepSeparation::Overlapping => {
                    state.met = true;
                    state.selections = Selections::at(one, other);
                }
                StepSeparation::Same => {}
            }
            if state.apart {
                return self.kept(state);
            }
        }
        if !state.positions.ended {
            match position(one, other) {
                PositionAt::Same => {}
                PositionAt::Candidate {
                    position,
                    last,
                    window,
                } => {
                    state.positions.any = true;
                    state.positions.admitted |= (self.admits)(position);
                    state.positions.window |= window;
                    state.positions.ended |= last;
                }
                PositionAt::End => state.positions.ended = true,
            }
        }
        Some(state)
    }

    fn left_on(&self, above: Meeting, step: KeptStep) -> Option<Meeting> {
        let mut state = above;
        if state.apart || state.left_cut {
            return Some(state);
        }
        let step = self.read(step.step);
        if self.support
            && let Some(step) = step
        {
            state.support |= self.supports(state, step, None);
        }
        let Some(step) = step else {
            state.left_cut = true;
            return Some(state);
        };
        if Self::past_selection(&mut state, Some(step), None) {
            return self.kept(state);
        }
        state.longer = Longer::Left;
        if self.prefix {
            let (depth, selects) = state.left_selects.then(step.selects());
            state.depth -= depth;
            state.left_selects = selects;
            state.cover |= matches!(step, PlaceStep::Descendant(_));
        }
        Some(state)
    }

    fn right_on(&self, above: Meeting, step: KeptStep) -> Option<Meeting> {
        let mut state = above;
        if state.apart || state.right_cut {
            return Some(state);
        }
        let Some(step) = self.read(step.step) else {
            state.right_cut = true;
            return Some(state);
        };
        if Self::past_selection(&mut state, None, Some(step)) {
            return self.kept(state);
        }
        state.longer = Longer::Right;
        if self.prefix {
            let (depth, selects) = state.right_selects.then(step.selects());
            state.depth += depth;
            state.right_selects = selects;
            state.cover |= matches!(step, PlaceStep::Descendant(_));
        }
        if self.window {
            if above.below.is_some() {
                state.further = true;
            } else {
                state.below = above.next_below(step);
            }
        }
        Some(state)
    }
}
