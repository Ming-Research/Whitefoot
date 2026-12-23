//! [OWN-7] the walk of the shared graph of places against listing every
//! path: for two references that joins formed, comparing each path of one
//! with each path of the other, position by position, by the same table of
//! steps; and what the paths of one node share, against the same listing.

use std::collections::hash_map::DefaultHasher;
use std::convert::Infallible;
use std::hash::{Hash, Hasher};

use crate::ir::IrRootId;
use crate::semantic::kernel::state::compare::{Answer, position, stored};
use crate::semantic::kernel::state::values::{Condition, Step, StepKind, ValueId};
use crate::semantic::model::CheckedMeasure;
use crate::semantic::place_graph::{Judge, PlaceGraph, PlaceId, Position, Shared, Stands, counted, stands};
use crate::semantic::places::WindowPart;

type Graph = PlaceGraph<IrRootId, Step>;

/// How many levels a random reference takes below its roots at most.
const LEVELS: usize = 5;

/// Places of this root are never one storage.
const OWN: IrRootId = IrRootId(2);

/// Whether a value is one in both places compared.
fn same(value: ValueId) -> bool {
    value.0 != 3
}

/// What a condition comes to: any answer, the same one each time.
fn answer(condition: &Condition) -> Answer {
    let mut hasher = DefaultHasher::new();
    condition.hash(&mut hasher);
    match hasher.finish() % 7 {
        0 | 1 => Answer::Fails,
        2 | 3 => Answer::Holds,
        4 | 5 => Answer::Open,
        _ => Answer::OverCeiling,
    }
}

fn steps(left: Step, right: Step) -> Position {
    position(left, right, &same, |condition, _| {
        Ok::<_, Infallible>(answer(&condition))
    })
    .unwrap_or_else(|never| match never {})
}

/// The walk's reader of a graph.
struct Reader<'g> {
    graph: &'g Graph,
    /// The defect of one that still calls a meeting sure below steps that
    /// only may overlap.
    keeps_sure: bool,
}

impl Judge for Reader<'_> {
    type Root = IrRootId;
    type Step = Step;
    type Failure = Infallible;

    fn graph(&self) -> &Graph {
        self.graph
    }

    fn shares(&self, left: IrRootId, right: IrRootId) -> bool {
        left == right && left != OWN
    }

    fn position(&mut self, left: Step, right: Step) -> Result<Position, Infallible> {
        Ok(match steps(left, right) {
            Position::Meet { on, over, .. } if self.keeps_sure => Position::Meet {
                surely: true,
                on,
                over,
            },
            answer => answer,
        })
    }
}

fn walked(graph: &mut Graph, left: PlaceId, right: PlaceId, keeps_sure: bool) -> Stands {
    let (Some(left), Some(right)) = (stored(graph, left), stored(graph, right)) else {
        return Stands::default();
    };
    stands(&mut Reader { graph, keeps_sure }, left, right).unwrap_or_else(|never| match never {})
}

type Listed = (IrRootId, Vec<Step>);

/// The answers from every pair of listed paths.
fn listed(lefts: &[Listed], rights: &[Listed]) -> Stands {
    let storage = |(_, path): &&Listed| {
        !matches!(
            path.as_slice(),
            [
                ..,
                Step::Range { .. },
                Step::Measure(CheckedMeasure::Length)
            ]
        )
    };
    let mut found = Stands::default();
    for (left_root, left) in lefts.iter().filter(storage) {
        for (right_root, right) in rights.iter().filter(storage) {
            if left_root != right_root || *left_root == OWN {
                continue;
            }
            let (mut apart, mut surely, mut over) = (false, true, false);
            for (left, right) in left.iter().zip(right) {
                match steps(*left, *right) {
                    Position::Apart => {
                        apart = true;
                        break;
                    }
                    Position::Meet {
                        surely: here,
                        on,
                        over: undecided,
                    } => {
                        surely &= here;
                        over |= undecided;
                        if !on {
                            break;
                        }
                    }
                }
            }
            if !apart {
                found.overlap = true;
                found.surely |= surely;
                found.over |= over;
            }
        }
    }
    found
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % count as u64).expect("a small number")
    }

    fn value(&mut self) -> ValueId {
        ValueId(u32::try_from(self.below(4)).expect("a small number"))
    }

    fn small(&mut self) -> u32 {
        u32::from(self.below(3) == 0)
    }

    fn part(&mut self) -> WindowPart {
        [
            WindowPart::Next,
            WindowPart::Last,
            WindowPart::Filled,
            WindowPart::Free,
        ][self.below(4)]
    }

    /// A step into what `kind` names: a structure, an enum, an array, a map,
    /// a window, or a loop-carried reference's described place.
    fn step(&mut self, kind: usize) -> Step {
        match kind {
            0 => Step::Field(self.small()),
            1 => match self.below(5) {
                0 => Step::Tag,
                _ => Step::Payload {
                    variant: self.small(),
                    field: self.small(),
                },
            },
            2 => match self.below(8) {
                0 => Step::All,
                1 => Step::Page(self.value()),
                2 | 3 => Step::Range {
                    start: self.value(),
                    end: self.value(),
                },
                4 => Step::Measure(CheckedMeasure::Length),
                _ => Step::Index(self.value()),
            },
            3 => Step::Key(self.value()),
            4 => match self.below(3) {
                0 => Step::Index(self.value()),
                1 => Step::Range {
                    start: self.value(),
                    end: self.value(),
                },
                _ => Step::Part {
                    part: self.part(),
                    length: (self.below(4) != 0).then(|| self.value()),
                },
            },
            5 => Step::Tail(self.value()),
            _ => Step::Deref,
        }
    }
}

/// One reference: its node, the node a join that drops its last arm would
/// give, and its paths.
#[derive(Clone)]
struct Reference {
    node: PlaceId,
    lacking: PlaceId,
    paths: Vec<Listed>,
}

/// Two random references into the same roots by the same kinds of step, each
/// up to `LEVELS` levels deep, a level joining one to three arms of which one
/// may end a level early.
fn references(random: &mut Lcg, graph: &mut Graph) -> [Reference; 2] {
    let roots = if random.below(3) == 0 { 3 } else { 1 };
    let kinds = (0..LEVELS).map(|_| random.below(7)).collect::<Vec<_>>();
    [(); 2].map(|()| {
        let root = |random: &mut Lcg, graph: &mut Graph| {
            let root = IrRootId(u32::try_from(random.below(roots)).expect("a small number"));
            let node = graph.root(root);
            Reference {
                node,
                lacking: node,
                paths: vec![(root, Vec::new())],
            }
        };
        let mut before = vec![root(random, graph), root(random, graph)];
        for kind in &kinds[..random.below(LEVELS + 1)] {
            let level = [(); 2].map(|()| {
                let arms = (0..=random.below(3))
                    .map(|_| {
                        let above = before[random.below(before.len())].clone();
                        if random.below(6) == 0 {
                            return above;
                        }
                        let step = random.step(*kind);
                        Reference {
                            node: graph.step(above.node, step),
                            lacking: graph.step(above.lacking, step),
                            paths: above
                                .paths
                                .into_iter()
                                .map(|(root, mut path)| {
                                    path.push(step);
                                    (root, path)
                                })
                                .collect(),
                        }
                    })
                    .collect::<Vec<_>>();
                let kept = arms.len().saturating_sub(1).max(1);
                Reference {
                    node: graph.join(arms.iter().map(|arm| arm.node)).expect("an arm"),
                    lacking: graph
                        .join(arms[..kept].iter().map(|arm| arm.lacking))
                        .expect("an arm"),
                    paths: arms.into_iter().flat_map(|arm| arm.paths).collect(),
                }
            });
            before = Vec::from(level);
        }
        before.swap_remove(0)
    })
}

/// [OWN-7] the walk separates two references, and says that they surely
/// meet, exactly where the pairs of their listed paths do; a walk that drops
/// an arm of each join, and one that keeps a meeting sure below steps that
/// only may overlap, each give another answer for some of the same pairs.
#[test]
fn the_walk_answers_as_every_pair_of_paths_does() {
    let mut random = Lcg(1752);
    let (mut apart, mut sure, mut open, mut over) = (0, 0, 0, 0);
    let (mut lacking_differs, mut sure_differs) = (0, 0);
    for case in 0..6000 {
        let mut graph = Graph::default();
        let [left, right] = references(&mut random, &mut graph);
        let expected = listed(&left.paths, &right.paths);
        let found = walked(&mut graph, left.node, right.node, false);
        assert_eq!(
            found, expected,
            "case {case}: {:?} beside {:?}",
            left.paths, right.paths
        );
        match expected {
            Stands { overlap: false, .. } => apart += 1,
            Stands { surely: true, .. } => sure += 1,
            Stands { over: true, .. } => over += 1,
            Stands { .. } => open += 1,
        }
        lacking_differs +=
            usize::from(walked(&mut graph, left.lacking, right.lacking, false) != expected);
        sure_differs +=
            usize::from(walked(&mut graph, left.node, right.node, true).surely != expected.surely);
    }
    eprintln!(
        "{apart} apart, {sure} sure, {open} open, {over} over; {lacking_differs} and {sure_differs} told apart"
    );
    assert!(
        [apart, sure, open, over].iter().all(|count| *count >= 100),
        "{apart}, {sure}, {open}, {over}"
    );
    assert!(lacking_differs > 0, "a dropped arm is found");
    assert!(sure_differs > 0, "a meeting kept sure is found");
}

/// [OWN-7] the pairs of nodes met grow with a descent of two-way choices and
/// not with its paths, which double at each level.
#[test]
fn the_pairs_met_grow_with_the_levels_of_a_two_way_descent() {
    let [short, long] = [16_u32, 32].map(|levels| {
        let mut graph = Graph::default();
        let mut at = graph.root(IrRootId(0));
        for level in 0..levels {
            let arms = [0, 1].map(|arm| graph.step(at, Step::Index(ValueId(4 + 2 * level + arm))));
            at = graph.join(arms).expect("two arms");
        }
        counted::take();
        let found = walked(&mut graph, at, at, false);
        assert!(found.surely, "a place meets itself");
        counted::take().pairs
    });
    eprintln!("{short} pairs at 16 levels, {long} at 32");
    assert!(short >= 16, "{short}");
    assert!(
        long <= 5 * short,
        "{short} pairs at 16 levels, {long} at 32"
    );
}

/// A step's kind, its captured values left out; `None` for unknown steps.
fn kind(step: Step) -> Option<StepKind> {
    Some(match step {
        Step::Field(field) => StepKind::Field(field),
        Step::Payload { variant, field } => StepKind::Payload { variant, field },
        Step::Deref => StepKind::Deref,
        Step::Index(_) | Step::Key(_) => StepKind::Index,
        Step::Page(_) => StepKind::Page,
        Step::Range { .. } => StepKind::Range,
        Step::All => StepKind::All,
        Step::Measure(measure) => StepKind::Measure(measure),
        Step::Part { part, .. } => StepKind::Part(part),
        Step::Tag => StepKind::Tag,
        Step::Tail(_) => return None,
    })
}

/// What listed paths share below each root, in root order: the steps at each
/// position of their longest common prefix of kinds, in value order, and
/// whether every path ends there.
type Prefixes = Vec<(u32, Vec<Vec<String>>, bool)>;

fn in_order(steps: impl IntoIterator<Item = Step>) -> Vec<String> {
    let mut steps = steps.into_iter().map(|step| format!("{step:?}")).collect::<Vec<_>>();
    steps.sort();
    steps.dedup();
    steps
}

fn shared_of_listed(paths: &[Listed]) -> Prefixes {
    let mut roots = paths.iter().map(|(root, _)| root.0).collect::<Vec<_>>();
    roots.sort_unstable();
    roots.dedup();
    roots
        .into_iter()
        .map(|root| {
            let below = paths.iter().filter(|(at, _)| at.0 == root).map(|(_, path)| path).collect::<Vec<_>>();
            let mut length = 0;
            while let Some(first) = below[0].get(length).and_then(|step| kind(*step)) {
                if below.iter().any(|path| path.get(length).and_then(|step| kind(*step)) != Some(first)) {
                    break;
                }
                length += 1;
            }
            let steps = (0..length).map(|at| in_order(below.iter().map(|path| path[at]))).collect();
            (root, steps, below.iter().all(|path| path.len() == length))
        })
        .collect()
}

fn in_root_order(shared: Vec<Shared<IrRootId, Step>>) -> Prefixes {
    let mut shared = shared
        .into_iter()
        .map(|shared| {
            let steps = shared.steps.into_iter().map(in_order).collect();
            (shared.root.0, steps, shared.whole)
        })
        .collect::<Vec<_>>();
    shared.sort_by_key(|(root, ..)| *root);
    shared
}

/// [REF-1] the one shape of a reference's paths below a root, or their
/// longest common prefix by step kinds, is what listing the paths gives. A
/// walk that drops an arm of each join, and one whose prefix stops at
/// differing captured values, each give another answer for some of the same
/// references.
#[test]
fn what_the_paths_of_a_node_share_is_what_listing_them_gives() {
    let mut random = Lcg(1750);
    let (mut whole, mut part, mut several) = (0, 0, 0);
    let (mut lacking_differs, mut values_differ) = (0, 0);
    for case in 0..6000 {
        let mut graph = Graph::default();
        let [reference, _] = references(&mut random, &mut graph);
        let expected = shared_of_listed(&reference.paths);
        let found = in_root_order(graph.shared(reference.node, kind));
        assert_eq!(found, expected, "case {case}: {:?}", reference.paths);
        for (_, steps, all) in &expected {
            whole += usize::from(*all && !steps.is_empty());
            part += usize::from(!*all && !steps.is_empty());
            several += usize::from(steps.iter().any(|at| at.len() > 1));
        }
        lacking_differs += usize::from(in_root_order(graph.shared(reference.lacking, kind)) != expected);
        let by_value = graph.shared(reference.node, |step| kind(step).map(|_| step));
        values_differ += usize::from(in_root_order(by_value) != expected);
    }
    eprintln!("{whole} whole, {part} part, {several} with several values; {lacking_differs} and {values_differ} told apart");
    assert!([whole, part, several].iter().all(|count| *count >= 100), "{whole}, {part}, {several}");
    assert!(lacking_differs > 0, "a dropped arm is found");
    assert!(values_differ > 0, "a prefix that stops at differing values is found");
}

/// [REF-1] finding what the paths of a descent of two-way choices of one kind
/// share passes the nodes of each level once, where the paths double.
#[test]
fn what_a_two_way_descent_shares_is_found_level_by_level() {
    let [short, long] = [16_u32, 32].map(|levels| {
        let mut graph = Graph::default();
        let mut at = graph.root(IrRootId(0));
        for level in 0..levels {
            let arms = [0, 1].map(|arm| graph.step(at, Step::Index(ValueId(4 + 2 * level + arm))));
            at = graph.join(arms).expect("two arms");
        }
        counted::passed();
        let shared = graph.shared(at, kind);
        assert!(
            matches!(shared.as_slice(), [one] if one.whole && one.steps.len() == levels as usize),
            "one shape: {shared:?}"
        );
        counted::passed()
    });
    assert!(short >= 16, "{short}");
    assert!(long <= 3 * short, "{short} nodes at 16 levels, {long} at 32");
}

/// [SHARE-1, REF-1] two keys of one map may be one key, and the unknown steps
/// of a cursor in two iterations may lead to one place, so the places below
/// either are left open: neither separated nor sure to meet.
#[test]
fn two_keys_and_two_iterations_unknown_steps_stay_open() {
    let (one, other, varying) = (ValueId(0), ValueId(1), ValueId(3));
    for (left, right) in [
        (Step::Key(one), Step::Key(other)),
        (Step::Key(varying), Step::Key(varying)),
        (Step::Tail(varying), Step::Tail(varying)),
    ] {
        let mut graph = Graph::default();
        let [left, right] = [left, right]
            .map(|step| graph.path(IrRootId(0), &[Step::Field(0), step, Step::Field(1)]));
        let open = Stands {
            overlap: true,
            surely: false,
            over: false,
        };
        assert_eq!(walked(&mut graph, left, right, false), open);
    }
}

/// One value of each number, value 3 having one on each side.
#[derive(Clone, Copy, Debug)]
struct Values([u32; 5]);

impl Values {
    fn of(self, value: ValueId, right: bool) -> u32 {
        let at = value.0 as usize;
        self.0[if right && !same(value) { 4 } else { at }]
    }

    /// Whether `condition` holds, its first operand group of the right step
    /// if `swapped`.
    fn hold(self, condition: &Condition, swapped: bool) -> bool {
        let first = |value| self.of(value, swapped);
        let second = |value| self.of(value, !swapped);
        match *condition {
            Condition::Equal(one, other) => first(one) == second(other),
            Condition::Less(one, other) => first(one) < second(other),
            Condition::Within { index, start, end } => {
                second(start) <= first(index) && first(index) < second(end)
            }
            Condition::RangesMeet { left, right } => {
                first(left.0).max(second(right.0)) < first(left.1).min(second(right.1))
            }
            Condition::AtOrPast { index, length } => first(index) >= second(length),
            Condition::RangePast { start, end, length } => {
                first(end) > second(length) && first(end) > first(start)
            }
            Condition::Taken { .. } => panic!("no two steps meet by a join's arm"),
        }
    }
}

/// How many elements each array and window has room for.
const ROOM: u32 = 8;

/// What a step, or a run and the steps into it, selects under one valuation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Selected {
    Field(u32),
    Payload(u32, u32),
    Tag,
    Deref,
    Length,
    Key(u32),
    /// The unknown steps of one captured reference.
    Tail(ValueId),
    /// The elements from the first number to before the second, of the run the
    /// other two bound.
    Elements(u32, u32, (u32, u32)),
}

/// What `path` selects, position by position; `None` where no program forms
/// it with these values, or where it is an empty run.
fn selected(path: &[Step], values: Values, right: bool) -> Option<Vec<Selected>> {
    let of = |value| values.of(value, right);
    let mut found = Vec::new();
    // The bounds of the run the next step selects within.
    let mut run: Option<(u32, u32)> = None;
    for step in path {
        let (within, inside) = match run.take() {
            Some(bounds) => (bounds, true),
            None => ((0, ROOM), false),
        };
        let elements = |from: u32, to: u32| {
            let (from, to) = (within.0 + from, within.0 + to);
            (from < to && to <= within.1).then_some((from, to))
        };
        let part = |length: u32, part| match part {
            WindowPart::Next => Some((length, length + 1)),
            WindowPart::Last => length.checked_sub(1).map(|last| (last, length)),
            WindowPart::Filled => Some((0, length)),
            WindowPart::Free => Some((length, ROOM)),
        };
        let (bounds, is_run) = match *step {
            Step::Index(value) => (elements(of(value), of(value) + 1)?, false),
            Step::Range { start, end } => (elements(of(start), of(end))?, true),
            Step::Page(value) if !inside => (elements(2 * of(value), 2 * of(value) + 2)?, true),
            Step::All if !inside => (elements(0, ROOM)?, true),
            Step::Part {
                part: which,
                length: Some(length),
            } if !inside => {
                let (from, to) = part(of(length), which)?;
                (elements(from, to)?, true)
            }
            _ if inside => return None,
            Step::Field(field) => {
                found.push(Selected::Field(field));
                continue;
            }
            Step::Payload { variant, field } => {
                found.push(Selected::Payload(variant, field));
                continue;
            }
            Step::Tag => {
                found.push(Selected::Tag);
                continue;
            }
            Step::Deref => {
                found.push(Selected::Deref);
                continue;
            }
            Step::Measure(_) => {
                found.push(Selected::Length);
                continue;
            }
            Step::Key(value) => {
                found.push(Selected::Key(of(value)));
                continue;
            }
            Step::Tail(value) => {
                found.push(Selected::Tail(value));
                continue;
            }
            _ => return None,
        };
        if is_run {
            run = Some(bounds);
        }
        if inside {
            if let Some(Selected::Elements(from, to, _)) = found.last_mut() {
                (*from, *to) = bounds;
            }
        } else {
            // [WIN-2] no live element lies at or past the length, and the
            // append slot's answers are the free slots'.
            let run = match step {
                Step::Part {
                    part: WindowPart::Next,
                    ..
                } => (bounds.0, ROOM),
                _ => bounds,
            };
            found.push(Selected::Elements(bounds.0, bounds.1, run));
        }
    }
    Some(found)
}

/// How the storage of two paths stands under one valuation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Storage {
    Shared,
    /// OWN-7 counts them as overlapping, whatever the layout.
    Counted,
    Separate,
    /// Nothing is claimed: no program forms one of them, or the two lie in
    /// runs that meet at elements that do not.
    Unclaimed,
}

fn storage(left: &[Step], right: &[Step], values: Values) -> Storage {
    let (Some(left), Some(right)) = (selected(left, values, false), selected(right, values, true))
    else {
        return Storage::Unclaimed;
    };
    for pair in left.iter().zip(&right) {
        match pair {
            (Selected::Elements(from, to, run), Selected::Elements(low, high, other)) => {
                if from.max(low) < to.min(high) {
                    continue;
                }
                return if run.0.max(other.0) < run.1.min(other.1) {
                    Storage::Unclaimed
                } else {
                    Storage::Separate
                };
            }
            (Selected::Payload(one, _), Selected::Payload(other, _)) if one != other => {
                return Storage::Counted;
            }
            (Selected::Tail(one), Selected::Tail(other)) if one == other && same(*one) => {}
            (Selected::Tail(_), Selected::Tail(_)) => return Storage::Counted,
            (Selected::Field(_), Selected::Field(_))
            | (Selected::Payload(..), Selected::Payload(..))
            | (Selected::Key(_), Selected::Key(_)) => {
                if pair.0 != pair.1 {
                    return Storage::Separate;
                }
            }
            (Selected::Tag, Selected::Tag)
            | (Selected::Deref, Selected::Deref)
            | (Selected::Length, Selected::Length) => {}
            (Selected::Tag, Selected::Payload(..))
            | (Selected::Payload(..), Selected::Tag)
            | (Selected::Length, Selected::Elements(..))
            | (Selected::Elements(..), Selected::Length) => return Storage::Separate,
            // Steps into two kinds of value, which one place never takes.
            _ => return Storage::Unclaimed,
        }
    }
    Storage::Shared
}

/// The walk's reader where the facts are that one of `facts` holds.
struct Valued<'g> {
    graph: &'g Graph,
    facts: &'g [Values],
}

impl Judge for Valued<'_> {
    type Root = IrRootId;
    type Step = Step;
    type Failure = Infallible;

    fn graph(&self) -> &Graph {
        self.graph
    }

    fn shares(&self, left: IrRootId, right: IrRootId) -> bool {
        left == right && left != OWN
    }

    fn position(&mut self, left: Step, right: Step) -> Result<Position, Infallible> {
        position(left, right, &same, |condition, left_first| {
            let held = self
                .facts
                .iter()
                .filter(|values| values.hold(&condition, !left_first))
                .count();
            Ok(match held {
                0 => Answer::Fails,
                all if all == self.facts.len() => Answer::Holds,
                _ => Answer::Open,
            })
        })
    }
}

/// The walk's answer on two nodes under `facts`, held to the storage each
/// pair of their paths selects: the answer, and how many pairs of paths it
/// separates that lie in different elements or fields under some valuation.
fn held_to_storage(
    graph: &mut Graph,
    (left, lefts): (PlaceId, &[Listed]),
    (right, rights): (PlaceId, &[Listed]),
    facts: &[Values],
) -> (Stands, usize) {
    let found = match (stored(graph, left), stored(graph, right)) {
        (Some(left), Some(right)) => {
            stands(&mut Valued { graph, facts }, left, right).unwrap_or_else(|never| match never {})
        }
        _ => Stands::default(),
    };
    let (mut separate, mut meets_always) = (0, false);
    for (left_root, one) in lefts {
        for (right_root, other) in rights {
            if left_root != right_root || *left_root == OWN {
                continue;
            }
            let under = facts
                .iter()
                .map(|values| storage(one, other, *values))
                .collect::<Vec<_>>();
            assert!(
                found.overlap
                    || !under
                        .iter()
                        .any(|storage| matches!(storage, Storage::Shared | Storage::Counted)),
                "{one:?} and {other:?} are separated and share storage under {facts:?}: {under:?}"
            );
            separate += usize::from(!found.overlap && under.contains(&Storage::Separate));
            meets_always |= under
                .iter()
                .all(|storage| matches!(storage, Storage::Shared | Storage::Unclaimed));
        }
    }
    assert!(
        !found.surely || meets_always,
        "{lefts:?} and {rights:?} are said to meet under {facts:?}"
    );
    (found, separate)
}

/// [OWN-7, WIN-2, REF-4] the walk with its table of steps against the storage
/// the paths select, element by element, under every valuation the facts
/// allow: references it separates share storage under none, and where it says
/// that two surely meet, some pair of their paths does under all. One path of
/// each is compared alone as well, where no other pair hides a wrong answer.
#[test]
fn the_walk_agrees_with_the_elements_the_places_select() {
    let mut random = Lcg(7);
    let (mut apart, mut by_value, mut sure) = (0, 0, 0);
    for _ in 0..4000 {
        let mut graph = Graph::default();
        let [left, right] = references(&mut random, &mut graph);
        let facts = (0..=random.below(4))
            .map(|_| {
                Values([(); 5].map(|()| u32::try_from(random.below(4)).expect("a small number")))
            })
            .collect::<Vec<_>>();
        let [one, other] = [&left, &right].map(|reference| {
            let path = &reference.paths[random.below(reference.paths.len())];
            (graph.path(path.0, &path.1), std::slice::from_ref(path))
        });
        for (left, right) in [
            (
                (left.node, left.paths.as_slice()),
                (right.node, right.paths.as_slice()),
            ),
            (one, other),
        ] {
            let (found, separate) = held_to_storage(&mut graph, left, right, &facts);
            apart += usize::from(!found.overlap);
            by_value += separate;
            sure += usize::from(found.surely);
        }
    }
    eprintln!("{apart} apart, {by_value} pairs of paths separate by their elements, {sure} sure");
    assert!(
        apart >= 100 && by_value >= 100 && sure >= 100,
        "{apart}, {by_value}, {sure}"
    );
}

/// [OWN-7] a descent that may stop at any level names places of every length,
/// so nodes of different depths meet; the pairs still grow with the levels.
#[test]
fn the_pairs_met_grow_with_the_levels_of_a_descent_that_may_stop() {
    let [short, long] = [16_u32, 32].map(|levels| {
        let mut graph = Graph::default();
        let mut at = graph.root(IrRootId(0));
        for level in 0..levels {
            let below = graph.step(at, Step::Index(ValueId(4 + level)));
            at = graph.join([at, below]).expect("two arms");
        }
        counted::take();
        let found = walked(&mut graph, at, at, false);
        assert!(found.surely, "a place meets itself");
        counted::take().pairs
    });
    eprintln!("{short} pairs at 16 levels, {long} at 32");
    assert!(
        long <= 5 * short,
        "{short} pairs at 16 levels, {long} at 32"
    );
}
