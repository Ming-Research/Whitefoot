//! How two nodes of the state's graph of places stand to each other where a
//! condition two steps meet under may be proved: what an overlap, an
//! exchange, a reference's preservation and its bound ask, each by one walk
//! of the graph [OWN-7, WIN-2, REF-2, OP-10, OP-11].
//!
//! The steps are compared by the one table (`state::compare`), the overlap
//! permission's pairs among them, and [`Answers`] poses each condition once.
//! The walk keeps of two paths only what its question reads, so it meets each
//! pair of nodes a bounded number of times however many paths pass there.

use std::collections::HashMap;

use super::derive::Outcome;
use super::derive::instances::Ceiling;
use super::state::compare::{Answer, position, stored};
use super::state::sides::{Shared, Side};
use super::state::values::{Condition, Step, ValueId};
use super::state::{Point, State, StateFailure};
use crate::diagnostic_repairs::SeparationForm;
use crate::ir::IrRootId;
use crate::semantic::place_graph::{self, Inquiry, Passed, PlaceGraph, PlaceId, Position};
use crate::semantic::places::WindowPart;
use crate::semantic::storage_depth::Selected;

/// A condition with the iterations its operand groups are of, and the points
/// of the two iterations' accesses [PAR-2]; both groups of iteration 0, and
/// no point, in one state.
pub(crate) type Posed = ((Condition, (u8, u8)), Vec<(u8, Point)>);

/// What each condition posed so far comes to, with the ceiling a problem
/// over one exceeds [DER-2].
#[derive(Default)]
pub(crate) struct Answers(HashMap<Posed, (Answer, Option<Ceiling>)>);

impl Answers {
    /// What `condition`, its operand groups of the iterations `copies`, comes
    /// to where `judge` finds whether the steps that meet under it are apart,
    /// asked once; `None` where it decides nothing.
    pub(crate) fn get(
        &mut self,
        (condition, copies): (Condition, (u8, u8)),
        reached: &[(u8, Point)],
        judge: impl FnOnce(&Posed) -> Result<Option<Outcome>, StateFailure>,
    ) -> Result<(Answer, Option<Ceiling>), StateFailure> {
        // The groups of these two relations trade places, so each is one
        // problem in both orders.
        let posed = match (condition, copies) {
            (Condition::Equal(left, right), (2, 1)) => (Condition::Equal(right, left), (1, 2)),
            (Condition::RangesMeet { left, right }, (2, 1)) => (
                Condition::RangesMeet {
                    left: right,
                    right: left,
                },
                (1, 2),
            ),
            (Condition::Equal(left, right), (0, 0)) if right < left => {
                (Condition::Equal(right, left), (0, 0))
            }
            (Condition::RangesMeet { left, right }, (0, 0)) if right < left => (
                Condition::RangesMeet {
                    left: right,
                    right: left,
                },
                (0, 0),
            ),
            posed => posed,
        };
        let key = (posed, reached.to_vec());
        if let Some(answer) = self.0.get(&key) {
            return Ok(*answer);
        }
        #[cfg(test)]
        place_graph::counted::add(0, 1);
        let answer = match judge(&key)? {
            Some(Outcome::Proved) => (Answer::Fails, None),
            Some(Outcome::Refuted) => (Answer::Holds, None),
            Some(Outcome::OverCeiling(ceiling)) => (Answer::OverCeiling, Some(ceiling)),
            Some(Outcome::Open { .. }) | None => (Answer::Open, None),
        };
        self.0.insert(key, answer);
        Ok(answer)
    }
}

/// What a judgment asks of the places of two sides.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Question {
    /// Whether some place of one side may be storage of one of the other
    /// [EFF-5].
    Overlap,
    /// The same where two places that provably are one, or are two elements
    /// of one run, may be [OP-11].
    Exchange,
    /// Whether a place of the left side may lie above one of the right, or,
    /// where `include_equal`, at it [REF-2].
    Prefix {
        include_equal: bool,
        /// The right side is the key sets a reference follows: a write of a
        /// whole set ends the entries it selects [SHARE-2].
        key_sets: bool,
    },
    /// Whether what a place of the right side selects of the left one, a
    /// window, may end past the window's length [OP-10], which is `length`
    /// where the graph names several windows.
    WindowBound { length: Option<ValueId> },
}

/// What the pairs of paths of two sides give together.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Found {
    /// Some pair is not proved to stand as the judgment asks.
    pub(crate) open: bool,
    /// Some pair surely does not.
    pub(crate) surely: bool,
    /// A ceiling left some pair undecided.
    pub(crate) over: bool,
}

impl Found {
    pub(crate) const fn or(self, other: Self) -> Self {
        Self {
            open: self.open || other.open,
            surely: self.surely || other.surely,
            over: self.over || other.over,
        }
    }
}

/// One pair of places that is not proved to stand as a judgment asks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Failing {
    /// The root and the steps of the left place and of the right one.
    pub(crate) places: [(IrRootId, Vec<Step>); 2],
    /// What of the two is not proved.
    pub(crate) form: SeparationForm,
    /// How many steps of each reach the two ranges `form` is about, as below
    /// two ranges the steps say nothing of each other [OWN-7].
    pub(crate) shown: Option<usize>,
}

/// What a proof of two steps at one position would show; `None` where it has
/// nothing to show.
const fn form(one: Step, other: Step) -> Option<SeparationForm> {
    Some(match (one, other) {
        (Step::Index(_), Step::Index(_)) | (Step::Page(_), Step::Page(_)) => {
            SeparationForm::DISTINCT_INDICES
        }
        (Step::Range { .. }, Step::Range { .. }) => SeparationForm::RANGES,
        (Step::Index(_), Step::Range { .. }) | (Step::Range { .. }, Step::Index(_)) => {
            SeparationForm::INDEX_OUTSIDE_RANGE
        }
        (
            Step::Index(_),
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                ..
            },
        )
        | (
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                ..
            },
            Step::Index(_),
        ) => SeparationForm::INDEX_AND_WINDOW,
        (
            Step::Range { .. },
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                ..
            },
        )
        | (
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                ..
            },
            Step::Range { .. },
        ) => SeparationForm::RANGE_WITHIN_LENGTH,
        (
            Step::Page(_),
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                ..
            },
        )
        | (
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                ..
            },
            Step::Page(_),
        ) => SeparationForm::PAGE_WITHIN_LENGTH,
        _ => return None,
    })
}

/// The pair of places `passed` walks. What is not proved of it is what its
/// first undecided position asks, or, where each position is known to be one
/// place, the first that has a question.
fn failing(graph: &PlaceGraph<IrRootId, Step>, passed: &[Passed<Standing>]) -> Option<Failing> {
    let first = passed.first()?;
    let root = |node| graph.roots(node).first().copied();
    let mut places = [
        (root(first.nodes.0)?, Vec::new()),
        (root(first.nodes.1)?, Vec::new()),
    ];
    let (mut undecided, mut known) = (None, None);
    for (depth, pair) in passed.windows(2).enumerate() {
        let [above, below] = pair else {
            continue;
        };
        let (left, right) = (graph.last(below.nodes.0), graph.last(below.nodes.1));
        if below.only != Some(place_graph::Side::Right) {
            places[0].1.push(left?.1);
        }
        if below.only != Some(place_graph::Side::Left) {
            places[1].1.push(right?.1);
        }
        if below.only.is_some() || !above.state.on {
            continue;
        }
        let asked = form(left?.1, right?.1).map(|form| (form, depth + 1));
        if above.state.surely && !below.state.surely && undecided.is_none() {
            undecided = Some(asked);
        }
        known = known.or(asked);
    }
    let asked = undecided.unwrap_or(known);
    Some(Failing {
        places,
        form: asked.map_or(SeparationForm::PLACES_APART, |(form, _)| form),
        shown: asked.and_then(|(form, depth)| (form == SeparationForm::RANGES).then_some(depth)),
    })
}

/// Which of two paths is the longer.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Longer {
    Neither,
    Left,
    Right,
}

/// How two paths stand so far. What the question does not read keeps its
/// first value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Standing {
    surely: bool,
    over: bool,
    /// The next position may still separate the two.
    on: bool,
    /// Every pair of steps provably selects one storage.
    same: bool,
    /// Every pair of steps does, or is two elements of one run.
    exchange: bool,
    /// The right path's storage depth less the left's, in half levels, each
    /// without what a run it ends at adds.
    depth: i32,
    /// What each path selects so far.
    left_selects: Selected,
    right_selects: Selected,
    /// The depth of one says nothing of the other's: one goes through the
    /// unknown steps of a loop-carried reference, or the two start at states
    /// whose steps do not align.
    cover: bool,
    longer: Longer,
    /// The right path's step below the left path's end is not proved to lie
    /// within the window.
    past: bool,
    /// That step was met.
    below: bool,
}

impl Standing {
    const START: Self = Self {
        surely: true,
        over: false,
        on: true,
        same: true,
        exchange: true,
        depth: 0,
        left_selects: Selected::Place,
        right_selects: Selected::Place,
        cover: false,
        longer: Longer::Neither,
        past: false,
        below: false,
    };

    /// Whether the two paths, which no position separates, fail `question`.
    fn fails(self, question: Question) -> bool {
        match question {
            Question::Overlap => true,
            Question::Exchange => !(self.exchange && self.longer == Longer::Neither),
            Question::Prefix {
                include_equal,
                key_sets,
            } => {
                // A key set's entries lie one level inside it.
                if self.cover {
                    let right_contains = self.same
                        && (self.longer == Longer::Left
                            || self.longer == Longer::Neither && !key_sets);
                    let left_contains = self.same && self.longer != Longer::Left;
                    return !right_contains || include_equal && left_contains;
                }
                let ends = self.right_selects.at_end() - self.left_selects.at_end();
                let depth = self.depth + ends + if key_sets { 2 } else { 0 };
                if include_equal { depth >= 0 } else { depth > 0 }
            }
            Question::WindowBound { .. } => self.past,
        }
    }
}

/// What `step` selects, as its depth counts it.
const fn selects(step: Step) -> Selected {
    match step {
        Step::All => Selected::SegmentsRun,
        Step::Range { .. } | Step::Page(_) | Step::Entries(_) => Selected::Run,
        _ => Selected::Place,
    }
}

/// How a condition posed in one state is decided.
pub(crate) type Ask<'a, 'f> =
    &'a mut dyn FnMut(&mut State<'f>, Condition) -> Result<Answer, StateFailure>;

struct Walked<'w, 's, 'f> {
    state: &'s mut State<'f>,
    question: Question,
    left: &'w Side,
    right: &'w Side,
    at: Point,
    ask: Ask<'w, 'f>,
}

impl Walked<'_, '_, '_> {
    fn last(&self, node: PlaceId) -> Result<(PlaceId, Step), StateFailure> {
        self.state
            .places()
            .last(node)
            .ok_or_else(|| StateFailure("a walk met a root below a step".to_owned()))
    }

    /// Whether the step `node` below a window lies within the window's
    /// length: what the condition that it does not comes to.
    fn within(&mut self, node: PlaceId, length: Option<ValueId>) -> Result<Answer, StateFailure> {
        let (window, step) = self.last(node)?;
        let conditions = |length| match step {
            Step::Index(index) => Some(vec![Condition::AtOrPast { index, length }]),
            Step::Range { end, .. } => Some(vec![Condition::Less(length, end)]),
            Step::Page(_) => Some(
                self.right
                    .pages
                    .formed(node)?
                    .iter()
                    .map(|formed| Condition::Less(length, *formed))
                    .collect(),
            ),
            _ => None,
        };
        let length = match self.state.length_at(window, self.at)? {
            Some(length) => Some(length),
            None => length,
        };
        let Some(conditions) = length.and_then(conditions) else {
            return Ok(Answer::Open);
        };
        let mut found = Answer::Fails;
        for condition in conditions {
            match (self.ask)(self.state, condition)? {
                Answer::Fails => {}
                other => found = other,
            }
        }
        Ok(found)
    }
}

impl Inquiry for Walked<'_, '_, '_> {
    type Root = IrRootId;
    type Step = Step;
    type State = Standing;
    type Failure = StateFailure;

    fn graph(&self) -> &PlaceGraph<IrRootId, Step> {
        self.state.places()
    }

    fn roots(&mut self, left: IrRootId, right: IrRootId) -> Option<Standing> {
        let one = match self.state.shared(left, right) {
            Shared::Apart => return None,
            shared => shared,
        };
        let same = one == Shared::One;
        Some(Standing {
            surely: same,
            same,
            exchange: same,
            ..Standing::START
        })
    }

    fn both(
        &mut self,
        above: Standing,
        left: PlaceId,
        right: PlaceId,
    ) -> Result<Option<Standing>, StateFailure> {
        let ((left_above, one), (right_above, other)) = (self.last(left)?, self.last(right)?);
        let mut standing = above;
        let mut same = false;
        if above.on {
            let one = self
                .state
                .part_at(one, [Some(left_above), Some(right_above)], self.at)?;
            let other =
                self.state
                    .part_at(other, [Some(right_above), Some(left_above)], self.at)?;
            let formed = [self.left.pages.formed(left), self.right.pages.formed(right)];
            let (state, ask) = (&mut *self.state, &mut *self.ask);
            match position(one, other, formed, &|_| true, |condition, _| {
                ask(state, condition)
            })? {
                Position::Apart => return Ok(None),
                Position::Meet { surely, on, over } => {
                    same = surely && on;
                    standing.surely &= surely;
                    standing.over |= over;
                    standing.on = on;
                }
            }
        }
        match self.question {
            Question::Overlap => {}
            Question::Exchange => {
                // [OWN-7] two places of one length are equal or disjoint
                // where each two steps are identical or both index steps,
                // whatever the positions above say.
                standing.exchange &= same
                    || one == other
                    || matches!(
                        (one, other),
                        (Step::Index(_), Step::Index(_))
                            | (Step::Key(_), Step::Key(_))
                            | (Step::Entries(_), Step::Entries(_))
                    );
            }
            Question::Prefix { .. } => {
                let (left_depth, left_selects) = standing.left_selects.then(selects(one));
                let (right_depth, right_selects) = standing.right_selects.then(selects(other));
                standing.same &= same;
                standing.depth += right_depth - left_depth;
                (standing.left_selects, standing.right_selects) = (left_selects, right_selects);
                standing.cover |= matches!(one, Step::Tail(_)) || matches!(other, Step::Tail(_));
            }
            Question::WindowBound { .. } => {}
        }
        Ok(Some(standing))
    }

    fn left_on(
        &mut self,
        above: Standing,
        left: PlaceId,
    ) -> Result<Option<Standing>, StateFailure> {
        let (_, step) = self.last(left)?;
        let mut standing = above;
        match self.question {
            Question::Overlap => {}
            Question::Exchange => standing.longer = Longer::Left,
            Question::Prefix { .. } => {
                let (depth, selected) = standing.left_selects.then(selects(step));
                standing.longer = Longer::Left;
                standing.depth -= depth;
                standing.left_selects = selected;
                standing.cover |= matches!(step, Step::Tail(_));
            }
            // What lies above the window selects nothing of it.
            Question::WindowBound { .. } => return Ok(None),
        }
        Ok(Some(standing))
    }

    fn right_on(
        &mut self,
        above: Standing,
        right: PlaceId,
    ) -> Result<Option<Standing>, StateFailure> {
        let (_, step) = self.last(right)?;
        let mut standing = above;
        match self.question {
            Question::Overlap => {}
            Question::Exchange => standing.longer = Longer::Right,
            Question::Prefix { .. } => {
                let (depth, selected) = standing.right_selects.then(selects(step));
                standing.longer = Longer::Right;
                standing.depth += depth;
                standing.right_selects = selected;
                standing.cover |= matches!(step, Step::Tail(_));
            }
            Question::WindowBound { length } => {
                if standing.below {
                    return Ok(Some(standing));
                }
                // A descriptor word is no selection of the window's elements.
                if standing.on && matches!(step, Step::Measure(_)) {
                    return Ok(None);
                }
                let answer = if standing.on {
                    self.within(right, length)?
                } else {
                    Answer::Open
                };
                if answer == Answer::Fails {
                    return Ok(None);
                }
                standing.below = true;
                standing.past = true;
                standing.surely &= answer == Answer::Holds;
                standing.over |= answer == Answer::OverCeiling;
            }
        }
        Ok(Some(standing))
    }
}

/// How the places of `left` and `right` stand to `question`, each condition
/// asked by `ask` and each window's length read at `at`, with one pair of
/// them that is not proved to stand so, where there is one.
pub(crate) fn found<'f>(
    state: &mut State<'f>,
    question: Question,
    (left, right): (&Side, &Side),
    at: Point,
    ask: Ask<'_, 'f>,
) -> Result<(Found, Option<Failing>), StateFailure> {
    // [REF-2] a store to one primitive value ends no reference.
    if left.leaf
        && matches!(
            question,
            Question::Prefix {
                include_equal: false,
                ..
            }
        )
    {
        return Ok((Found::default(), None));
    }
    let (left_node, right_node) = match question {
        // [REF-4, SHARE-2] the `len` of a range or of a selection of entries
        // is no storage.
        Question::Overlap | Question::Exchange => {
            let places = state.places_mut();
            match (stored(places, left.node), stored(places, right.node)) {
                (Some(left), Some(right)) => (left, right),
                _ => return Ok((Found::default(), None)),
            }
        }
        Question::Prefix { .. } | Question::WindowBound { .. } => (left.node, right.node),
    };
    let mut walked = Walked {
        state,
        question,
        left,
        right,
        at,
        ask,
    };
    let ends = place_graph::ends(&mut walked, left_node, right_node)?;
    let (mut found, mut pair) = (Found::default(), None);
    for standing in ends.states() {
        if standing.fails(question) {
            if !found.open {
                pair = failing(walked.graph(), &ends.pair(standing));
            }
            found = found.or(Found {
                open: true,
                surely: standing.surely,
                over: standing.over,
            });
        }
    }
    Ok((found, pair))
}
