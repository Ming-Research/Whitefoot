//! [OWN-7] the walk of the shared graph of places against listing every
//! path: for two references that joins formed, comparing each path of one
//! with each path of the other, position by position, by the same table of
//! steps.

use std::collections::hash_map::DefaultHasher;
use std::convert::Infallible;
use std::hash::{Hash, Hasher};

use crate::ir::IrRootId;
use crate::semantic::kernel::state::compare::{Answer, position, stored};
use crate::semantic::kernel::state::values::{Condition, Step, ValueId};
use crate::semantic::model::CheckedMeasure;
use crate::semantic::place_graph::{Judge, PlaceGraph, PlaceId, Position, Stands, counted, stands};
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

    fn shares(&self, root: IrRootId) -> bool {
        root != OWN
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
