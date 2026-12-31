//! [OWN-7, REF-2, EFF-5, OP-10] what the structural checker asks of
//! two sets of places, answered on the graph that holds them, against
//! comparing each place of one with each place of the other.

use std::collections::HashSet;
use std::sync::Arc;

use crate::semantic::model::{
    BindingId, CheckedCallSeparationPositions as Position, CheckedLoopId, CheckedMeasure,
    CheckedType,
};
use crate::semantic::place_graph::Side;
use crate::semantic::places::compare::{
    BelowWindow, Comparison, Known, Meeting, below_window, separable_by_position,
};
use crate::semantic::places::sets::{Listing, OrderedPath, counted};
use crate::semantic::places::{
    CaptureId, CapturedRange, CapturedTerm, CapturedValue, DescendantTarget, PlaceRoot, PlaceSets,
    PlaceStep, Places, ResolvedPlace, SeparationOracle, UnprovedSeparations, WindowPart,
    places_overlap,
};

const LEVELS: usize = 5;

/// One of two selections of entries, of which a block forms the first once.
fn selection(first: bool) -> CapturedValue {
    CapturedValue::new(
        CaptureId::source(if first { 20 } else { 21 }),
        CapturedTerm::Opaque,
    )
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

    fn value(&mut self) -> CapturedValue {
        let source = |at, term| CapturedValue::new(CaptureId::source(at), term);
        match self.below(9) {
            0 | 1 => source(1, CapturedTerm::Literal(0)),
            2 => source(2, CapturedTerm::Literal(1)),
            3 => source(3, CapturedTerm::Binding(BindingId(8))),
            4 => source(4, CapturedTerm::Binding(BindingId(8))),
            5 => source(5, CapturedTerm::Binding(BindingId(9))),
            6 => source(5, CapturedTerm::Superseded(BindingId(9))),
            7 => source(6, CapturedTerm::Opaque),
            _ => CapturedValue::unknown(),
        }
    }

    fn range(&mut self) -> PlaceStep {
        if self.below(3) == 0 {
            return PlaceStep::Range(CapturedRange {
                start: CapturedValue::unknown(),
                end: CapturedValue::unknown(),
                all: true,
            });
        }
        PlaceStep::Range(CapturedRange {
            start: self.value(),
            end: self.value(),
            all: false,
        })
    }

    /// A step into what `kind` names; `row` where a row may supply it.
    fn step(&mut self, kind: usize, row: bool) -> PlaceStep {
        let small = u32::from(self.below(3) == 0);
        match kind {
            0 => PlaceStep::Field(small),
            1 => PlaceStep::Payload {
                variant: small,
                field: u32::from(self.below(3) == 0),
            },
            2 => PlaceStep::Deref,
            // A map's entry by a key, or its entries by a key set [SHARE-2].
            3 => match self.below(8) {
                0..=2 => PlaceStep::Index(self.value()),
                7 => PlaceStep::Entries(CapturedValue::unknown()),
                at => PlaceStep::Entries(selection(at.is_multiple_of(2))),
            },
            _ => match self.below(12) {
                0 => PlaceStep::Page(self.value()),
                1 | 2 => self.range(),
                3 => PlaceStep::Measure(
                    [CheckedMeasure::Length, CheckedMeasure::Capacity][self.below(2)],
                ),
                4..=6 if row => PlaceStep::Part(
                    [
                        WindowPart::Next,
                        WindowPart::Last,
                        WindowPart::Filled,
                        WindowPart::Free,
                    ][self.below(4)],
                ),
                4 => PlaceStep::Descendant(DescendantTarget {
                    loop_id: CheckedLoopId(small),
                    holder: BindingId(7),
                    ty: CheckedType::Unit,
                    range: false,
                    readonly: false,
                    frozen_content: false,
                }),
                _ => PlaceStep::Index(self.value()),
            },
        }
    }
}

/// One reference: its set, the set a join that drops its last arm would give,
/// and its places as joining and extending lists of them gives them.
#[derive(Clone)]
struct Reference {
    set: Places,
    lacking: Places,
    list: Vec<ResolvedPlace>,
}

impl Reference {
    fn extended(&self, step: PlaceStep, supplied: bool) -> Self {
        let set = |set: &Places| {
            if supplied {
                set.supplied([step])
            } else {
                set.below([step])
            }
        };
        let list = self.list.iter().cloned().map(|mut place| {
            place.path.push(step);
            place
        });
        Self {
            set: set(&self.set),
            lacking: set(&self.lacking),
            list: list.collect(),
        }
    }
}

fn joined(arms: &[Reference]) -> Reference {
    let mut seen = HashSet::new();
    let kept = arms.len().saturating_sub(1).max(1);
    Reference {
        set: Places::join(arms.iter().map(|arm| arm.set.clone())),
        lacking: Places::join(arms[..kept].iter().map(|arm| arm.lacking.clone())),
        list: arms
            .iter()
            .flat_map(|arm| arm.list.clone())
            .filter(|place| seen.insert(place.clone()))
            .collect(),
    }
}

/// Two random references by the same kinds of step, and the steps a callee's
/// row appends to each.
fn references(random: &mut Lcg, sets: &Arc<PlaceSets>) -> [(Reference, usize); 2] {
    let kinds = (0..LEVELS).map(|_| random.below(8)).collect::<Vec<_>>();
    let several = random.below(3) == 0;
    [(); 2].map(|()| {
        let root = |random: &mut Lcg| {
            let at = if several { random.below(3) } else { 0 };
            let root = u32::try_from(at).expect("a small number");
            let mut place = ResolvedPlace::binding(BindingId(root));
            if root == 1 {
                place.atomic_aliases = vec![BindingId(0)];
            }
            Reference {
                set: sets.one(&place),
                lacking: sets.one(&place),
                list: vec![place],
            }
        };
        let mut before = vec![root(random), root(random)];
        for kind in &kinds[..random.below(LEVELS)] {
            let level = [(); 2].map(|()| {
                let arms = (0..=random.below(3))
                    .map(|_| {
                        let above = before[random.below(before.len())].clone();
                        if random.below(6) == 0 {
                            return above;
                        }
                        above.extended(random.step(*kind, false), false)
                    })
                    .collect::<Vec<_>>();
                joined(&arms)
            });
            before = Vec::from(level);
        }
        let mut one = before.swap_remove(0);
        let supplied = random.below(3);
        for _ in 0..supplied {
            let step = random.step(4, true);
            one = one.extended(step, true);
        }
        (one, supplied)
    })
}

/// The oracle of two entries of a call, by the listed places.
struct Entries<'p>([(&'p ResolvedPlace, usize); 2]);

impl Entries<'_> {
    fn formed(&self, window: &ResolvedPlace, step: PlaceStep) -> bool {
        let depth = window.path.len();
        self.0
            .iter()
            .all(|(place, formed)| depth < *formed || place.path.get(depth) != Some(&step))
    }
}

impl SeparationOracle for Entries<'_> {
    fn indices_distinct(&self, _: CapturedValue, _: CapturedValue) -> bool {
        false
    }
    fn ranges_disjoint(&self, _: CapturedRange, _: CapturedRange) -> bool {
        false
    }
    fn index_is_live(&self, window: &ResolvedPlace, index: CapturedValue) -> bool {
        self.formed(window, PlaceStep::Index(index))
    }
    fn index_outside_range(&self, _: CapturedValue, _: CapturedRange) -> bool {
        false
    }
    fn range_within_length(&self, window: &ResolvedPlace, range: CapturedRange) -> bool {
        self.formed(window, PlaceStep::Range(range))
    }
    fn window_length_is_shared(&self, window: &ResolvedPlace) -> bool {
        UnprovedSeparations.window_length_is_shared(window)
    }
}

/// What a caller does with one pair of places.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Decision {
    Separated,
    Open,
    Refused,
}

fn decided(overlap: bool, open: bool) -> Decision {
    match (overlap, open) {
        (false, _) => Decision::Separated,
        (true, true) => Decision::Open,
        (true, false) => Decision::Refused,
    }
}

/// One caller's rule, on the graph and on two listed places.
struct Rule<'r> {
    name: &'static str,
    comparison: Comparison<'r>,
    outer: Side,
    /// Whether a met pair counts, and whether it is open.
    met: &'r dyn Fn(Meeting) -> bool,
    open: &'r dyn Fn(Meeting) -> bool,
    listed: &'r dyn Fn(&ResolvedPlace, &ResolvedPlace) -> Decision,
}

type Pairs = Vec<(ResolvedPlace, ResolvedPlace)>;

fn listed(
    rule: &Rule<'_>,
    left: &[ResolvedPlace],
    right: &[ResolvedPlace],
    asked: Decision,
) -> Pairs {
    let pair = |one: &ResolvedPlace, other: &ResolvedPlace| {
        ((rule.listed)(one, other) == asked).then(|| (one.clone(), other.clone()))
    };
    match rule.outer {
        Side::Left => left
            .iter()
            .flat_map(|one| right.iter().filter_map(move |other| pair(one, other)))
            .collect(),
        Side::Right => right
            .iter()
            .flat_map(|other| left.iter().filter_map(move |one| pair(one, other)))
            .collect(),
    }
}

fn places(pairs: Vec<(OrderedPath, OrderedPath)>) -> Pairs {
    pairs
        .into_iter()
        .map(|(one, other)| (one.path.place.clone(), other.path.place.clone()))
        .collect()
}

/// The answers of `rule` on the graph: the open pairs, and the first refused.
fn walked(rule: &Rule<'_>, left: &Places, right: &Places) -> (Pairs, Pairs) {
    let open = |meeting| (rule.met)(meeting) && (rule.open)(meeting);
    let refused = |meeting| (rule.met)(meeting) && !(rule.open)(meeting);
    let list = |asked: &dyn Fn(Meeting) -> bool, one| {
        let pairs = left.pairs(
            right,
            &rule.comparison,
            rule.outer,
            asked,
            one,
            Listing::Questions,
        );
        assert_eq!(
            pairs.is_empty(),
            !left.any(right, &rule.comparison, asked),
            "{}: the answer and the pairs agree",
            rule.name
        );
        places(pairs)
    };
    (list(&open, false), list(&refused, true))
}

/// The storage depth that counts a run as a whole step, which is wrong.
fn whole_levels(place: &ResolvedPlace) -> usize {
    2 * place.path.len()
}

/// The value a later index of the same source reads.
fn read_again(value: CapturedValue) -> CapturedValue {
    match value.term {
        CapturedTerm::Binding(_) | CapturedTerm::Place(_) => CapturedValue {
            capture: CaptureId::source(90),
            ..value
        },
        _ => value,
    }
}

/// The oracle of two entries whose last steps, as many as `supplied` gives
/// for each, a callee's row supplied.
fn pair_entries<'p>(
    supplied: (usize, usize),
    one: &'p ResolvedPlace,
    other: &'p ResolvedPlace,
) -> Entries<'p> {
    Entries([
        (one, one.path.len() - supplied.0),
        (other, other.path.len() - supplied.1),
    ])
}

/// Where `path` takes its step one below `window`, stated on whole paths: at
/// the first length, from the window's own on, at which it lies in as many
/// storages as the window does. An element taken of `all` lies in a segment
/// too, and a run is half way to its elements.
fn below(window: &ResolvedPlace, path: &ResolvedPlace) -> Option<usize> {
    let of_all = |step: &PlaceStep| matches!(step, PlaceStep::Range(range) if range.all);
    let run = |step: &PlaceStep| {
        matches!(
            step,
            PlaceStep::Range(_) | PlaceStep::Page(_) | PlaceStep::Entries(_)
        )
    };
    let halves = |path: &[PlaceStep]| {
        let mut halves = usize::from(path.last().is_some_and(run));
        for (at, _) in path.iter().enumerate().filter(|(_, step)| !run(step)) {
            let mut runs = path[..at].iter().rev().take_while(|above| run(above));
            halves += if runs.any(of_all) { 4 } else { 2 };
        }
        halves
    };
    let covered = |path: &[PlaceStep]| {
        path.iter()
            .any(|step| matches!(step, PlaceStep::Descendant(_)))
    };
    let reached = |at: &usize| {
        covered(&window.path)
            || covered(&path.path[..*at])
            || halves(&path.path[..*at]) >= halves(&window.path)
    };
    let at = (window.path.len()..path.path.len()).find(reached)?;
    let level = covered(&window.path)
        || covered(&path.path[..at])
        || halves(&path.path[..at]) == halves(&window.path);
    level.then_some(at)
}

/// What [OP-10] does with a reference to one listed place at a call that may
/// move the window's boundary: nothing, a bound question, or invalidation.
fn bound(window: &ResolvedPlace, path: &ResolvedPlace) -> Decision {
    if !window.may_be_prefix_of(&UnprovedSeparations, path, false) {
        return Decision::Separated;
    }
    match below_window(below(window, path).and_then(|at| path.path.get(at).copied())) {
        Ok(_) => Decision::Open,
        Err(BelowWindow::Measure) => Decision::Separated,
        Err(_) => Decision::Refused,
    }
}

fn unbound(window: &ResolvedPlace, path: &ResolvedPlace) -> Decision {
    let descriptor = below(window, path).is_some_and(|at| at + 1 == path.path.len())
        && matches!(path.path.last(), Some(PlaceStep::Measure(_)));
    decided(
        !descriptor && window.may_be_prefix_of(&UnprovedSeparations, path, false),
        false,
    )
}

/// Every caller's decision on the graph, with the pairs it asks about and the
/// pair it reports, is the one the listed places give, in their order.
#[test]
fn every_decision_on_the_graph_is_that_of_the_listed_places() {
    let mut random = Lcg(1765);
    let mut told = std::collections::BTreeMap::<&str, [usize; 4]>::new();
    let mut whole = 0;
    // Bound questions of a path that comes to the window after a step more.
    let mut late = 0;
    let (mut contained, mut not_contained, mut separated) = (0, 0, 0);
    let (mut refused_first, mut contained_first) = (0, 0);
    for case in 0..6000 {
        let sets = Arc::new(PlaceSets::default());
        let [(left, one), (right, other)] = references(&mut random, &sets);
        assert_eq!(left.set.list(Listing::Rejection), left.list, "case {case}");
        let any = |_: Meeting| true;
        let never = |_: Meeting| false;
        let admitted = Meeting::admitted;
        let prefix = |meeting: Meeting| meeting.may_be_prefix(false);
        let or_equal = |meeting: Meeting| meeting.may_be_prefix(true);
        let unsafe_exchange = |meeting: Meeting| !meeting.exchange_safe();
        let bound_met = |meeting: Meeting| {
            meeting.may_be_prefix(false) && meeting.below() != BelowWindow::Measure
        };
        let bound_open = |meeting: Meeting| meeting.below() == BelowWindow::Bounded;
        let not_descriptor =
            |meeting: Meeting| meeting.may_be_prefix(false) && !meeting.is_descriptor();
        let supplied = (one, other);
        let entries = |one: &ResolvedPlace, other: &ResolvedPlace| {
            places_overlap(&pair_entries(supplied, one, other), one, other)
        };
        let named = |one: &ResolvedPlace, other: &ResolvedPlace| {
            separable_by_position(one, other).is_some_and(|(positions, _)| {
                positions
                    .iter()
                    .any(|position| position.captures_its_values())
            })
        };
        let positions = |one: &ResolvedPlace, other: &ResolvedPlace| {
            separable_by_position(one, other).is_some()
        };
        let preserved = |one: &ResolvedPlace, other: &ResolvedPlace, equal| {
            decided(
                one.may_be_prefix_of(&UnprovedSeparations, other, equal),
                positions(one, other),
            )
        };
        let rules = [
            Rule {
                name: "call",
                comparison: Comparison {
                    admits: &Position::captures_its_values,
                    ..Comparison::of(Known::CallEntry)
                },
                outer: Side::Left,
                met: &any,
                open: &admitted,
                listed: &|one, other| decided(entries(one, other), named(one, other)),
            },
            Rule {
                name: "exchange",
                comparison: Comparison {
                    admits: &Position::captures_its_values,
                    ..Comparison::of(Known::CallEntry)
                },
                outer: Side::Left,
                met: &unsafe_exchange,
                open: &admitted,
                listed: &|one, other| {
                    decided(
                        entries(one, other)
                            && !one.exchange_safe(&pair_entries(supplied, one, other), other),
                        named(one, other),
                    )
                },
            },
            Rule {
                name: "write",
                comparison: Comparison::prefix(Known::OneState),
                outer: Side::Left,
                met: &prefix,
                open: &admitted,
                listed: &|one, other| preserved(one, other, false),
            },
            Rule {
                name: "move",
                comparison: Comparison::prefix(Known::OneState),
                outer: Side::Left,
                met: &or_equal,
                open: &admitted,
                listed: &|one, other| preserved(one, other, true),
            },
            Rule {
                name: "window bound",
                comparison: Comparison::WINDOW,
                outer: Side::Left,
                met: &bound_met,
                open: &bound_open,
                listed: &bound,
            },
            Rule {
                name: "window boundary",
                comparison: Comparison::WINDOW,
                outer: Side::Left,
                met: &not_descriptor,
                open: &never,
                listed: &unbound,
            },
        ];
        for rule in &rules {
            let open = listed(rule, &left.list, &right.list, Decision::Open);
            let refused = listed(rule, &left.list, &right.list, Decision::Refused);
            let first = refused.iter().take(1).cloned().collect::<Vec<_>>();
            let found = walked(rule, &left.set, &right.set);
            assert_eq!(
                found,
                (open.clone(), first.clone()),
                "case {case}, {}: {:?} beside {:?}",
                rule.name,
                left.list,
                right.list
            );
            let counts = told.entry(rule.name).or_default();
            counts[0] += usize::from(open.is_empty() && refused.is_empty());
            counts[1] += usize::from(!open.is_empty());
            counts[2] += usize::from(!refused.is_empty());
            counts[3] += usize::from(walked(rule, &left.lacking, &right.lacking) != found);
        }
        // Containment is not a kind of overlap: an empty run is separate from
        // itself and still contains itself.
        for (one, other) in [(&left, &right), (&left, &left), (&right, &left)] {
            let pairs = one
                .list
                .iter()
                .flat_map(|one| other.list.iter().map(move |other| (one, other)))
                .filter(|(one, other)| one.contains(other))
                .collect::<Vec<_>>();
            assert_eq!(
                one.set.contains(&other.set),
                !pairs.is_empty(),
                "case {case}: {:?} beside {:?}",
                one.list,
                other.list
            );
            // Of the first contained place and the first place a judgment of
            // one place at a time refuses, the same one comes first.
            let first = other.set.first_contained_by(&one.set);
            let contained_at = other
                .list
                .iter()
                .position(|other| one.list.iter().any(|one| one.contains(other)));
            assert_eq!(first.is_some(), contained_at.is_some(), "case {case}");
            let refusals: [&dyn Fn(&ResolvedPlace) -> bool; 3] = [
                &|place| place.root == PlaceRoot::Binding(BindingId(1)),
                &|place| place.path.contains(&PlaceStep::Field(1)),
                &|place| {
                    let mut steps = place.path.iter();
                    steps.any(|step| matches!(step, PlaceStep::Index(_)))
                },
            ];
            for refuses in refusals {
                let covering = other.set.covering_in_order();
                let refused = covering.into_iter().find(|(_, place)| refuses(place));
                let listed = other.list.iter().position(refuses);
                assert_eq!(refused.is_some(), listed.is_some(), "case {case}");
                if let (Some((at, _)), Some(listed), Some(first), Some(expected)) =
                    (refused, listed, &first, contained_at)
                {
                    assert_eq!(at.cmp(first), listed.cmp(&expected), "case {case}");
                    refused_first += usize::from(listed < expected);
                    contained_first += usize::from(expected < listed);
                }
            }
            contained += usize::from(!pairs.is_empty());
            not_contained += usize::from(pairs.is_empty());
            separated += usize::from(
                !pairs.is_empty()
                    && !pairs
                        .iter()
                        .any(|(one, other)| places_overlap(&UnprovedSeparations, one, other)),
            );
        }
        for one in &left.list {
            for other in &right.list {
                late += usize::from(
                    !one.has_descendant()
                        && !other.has_descendant()
                        && bound(one, other) == Decision::Open
                        && below(one, other).is_some_and(|at| at > one.path.len()),
                );
                let wrong = places_overlap(&UnprovedSeparations, one, other)
                    && whole_levels(one) < whole_levels(other);
                whole += usize::from(
                    !one.has_descendant()
                        && !other.has_descendant()
                        && wrong != one.may_be_prefix_of(&UnprovedSeparations, other, false),
                );
            }
        }
    }
    eprintln!(
        "separated, open, refused, a dropped arm told apart: {told:?}; whole levels {whole}, late {late}"
    );
    for (name, [separated, open, refused, lacking]) in told {
        assert!(
            separated >= 100 && refused >= 100 && lacking > 0,
            "{name}: {separated}, {open}, {refused}, {lacking}"
        );
        assert!(name == "window boundary" || open >= 100, "{name}: {open}");
    }
    eprintln!(
        "contained {contained}, not {not_contained}, only in a separate pair {separated}; first refused {refused_first}, first contained {contained_first}"
    );
    assert!(contained >= 100 && not_contained >= 100 && separated >= 20);
    assert!(refused_first >= 100 && contained_first >= 100);
    assert!(late >= 20, "{late} bounds below a run beside its element");
    assert!(whole > 0, "a depth in whole levels is told apart");
}

/// Whether each place of a set below some root overlaps a place of another
/// is what comparing the listed places gives, also where the other set holds
/// some of the places, places above them or places below them.
#[test]
fn each_place_of_a_set_is_reached_as_the_listed_places_are() {
    let mut random = Lcg(2079);
    let mut told = [[0; 2]; 4];
    let generated = (0..8000).map(|_| {
        let sets = Arc::new(PlaceSets::default());
        let [(left, _), (right, _)] = references(&mut random, &sets);
        (left, right)
    });
    // Even adding a descendant of every left path cannot reach an empty
    // slice. Exercise the start, interior and end of the other selection.
    let empty_slices = (0..=2).map(|at| {
        let sets = Arc::new(PlaceSets::default());
        let root = ResolvedPlace::binding(BindingId(0));
        let base = Reference {
            set: sets.one(&root),
            lacking: sets.one(&root),
            list: vec![root],
        };
        let slice = |formation, lo, hi| {
            let bound = |id, n| CapturedValue::new(CaptureId::source(id), CapturedTerm::Literal(n));
            base.extended(run(formation, true), false).extended(
                PlaceStep::Range(CapturedRange {
                    start: bound(formation + 4, lo),
                    end: bound(formation + 5, hi),
                    all: false,
                }),
                false,
            )
        };
        let empty = slice(1, at, at);
        let other = slice(3, 0, 2);
        assert!(!places_overlap(
            &UnprovedSeparations,
            &empty.list[0],
            &other.list[0]
        ));
        (empty, other)
    });
    for (case, (left, right)) in generated.chain(empty_slices).enumerate() {
        let unknown = || PlaceStep::Index(CapturedValue::unknown());
        let rights = [
            right.clone(),
            joined(&[right.clone(), left.extended(unknown(), false)]),
            Reference {
                set: left.lacking.or(&right.set),
                lacking: right.set.clone(),
                list: [left.lacking.list(Listing::Rejection), right.list.clone()].concat(),
            },
            Reference {
                set: left.set.above_last(|_| true),
                lacking: right.set.clone(),
                list: left.set.above_last(|_| true).list(Listing::Rejection),
            },
        ];
        for (told, right) in told.iter_mut().zip(&rights) {
            for root in 0..3 {
                let root = PlaceRoot::Binding(BindingId(root));
                let expected = left
                    .list
                    .iter()
                    .filter(|place| place.root == root)
                    .all(|place| {
                        let reached = |other: &ResolvedPlace| {
                            places_overlap(&UnprovedSeparations, place, other)
                        };
                        right.list.iter().any(reached)
                    });
                let each = left.set.each_overlaps(&right.set, &|one| one == root);
                assert_eq!(
                    each, expected,
                    "case {case}: {:?} beside {:?}",
                    left.list, right.list
                );
                if left.list.iter().any(|place| place.root == root) {
                    told[usize::from(each)] += 1;
                }
            }
        }
    }
    eprintln!("not each, each: {told:?}");
    for [some, each] in &told[..3] {
        assert!(*some >= 40 && *each >= 100, "{told:?}");
    }
    assert!(told[3][1] >= 100, "{told:?}");
}

/// A place beside one that differs in a literal index alone is another
/// storage, and beside the same entry read again it is not. Without a place
/// on the other side none is reached, and no place is asked of another root.
#[test]
fn a_place_is_reached_by_what_its_indices_hold() {
    let sets = Arc::new(PlaceSets::default());
    let root = sets.one(&ResolvedPlace::binding(BindingId(0)));
    let entry = |at, term| {
        root.below([PlaceStep::Index(CapturedValue::new(
            CaptureId::source(at),
            term,
        ))])
    };
    let (first, second) = (
        entry(1, CapturedTerm::Literal(0)),
        entry(2, CapturedTerm::Literal(1)),
    );
    let here = |root: PlaceRoot| root == PlaceRoot::Binding(BindingId(0));
    assert!(!first.each_overlaps(&second, &here));
    assert!(first.each_overlaps(&entry(3, CapturedTerm::Literal(0)), &here));
    let named = entry(4, CapturedTerm::Binding(BindingId(8)));
    assert!(named.each_overlaps(&entry(5, CapturedTerm::Binding(BindingId(8))), &here));
    assert!(!first.or(&second).each_overlaps(&second, &here));
    assert!(first.or(&second).each_overlaps(&second.or(&first), &here));
    assert!(!first.each_overlaps(&Places::default(), &here));
    assert!(first.each_overlaps(&Places::default(), &|_| false));
    assert!(Places::default().each_overlaps(&first, &here));
}

fn run(formation: u32, all: bool) -> PlaceStep {
    let bound = |id| CapturedValue::new(CaptureId::source(id), CapturedTerm::Opaque);
    PlaceStep::Range(CapturedRange {
        start: bound(formation),
        end: bound(formation + 1),
        all,
    })
}

/// [REF-1] Identifying a set may forget the formation of all, but cannot
/// forget an ordinary range's bounds or turn an unknown index into a value.
#[test]
fn identifying_all_preserves_the_other_selectors() {
    let sets = Arc::new(PlaceSets::default());
    let place = |formation, all, index| ResolvedPlace {
        root: PlaceRoot::Binding(BindingId(0)),
        path: vec![run(formation, all), PlaceStep::Index(index)],
        atomic_aliases: Vec::new(),
    };
    let zero = CapturedValue::new(CaptureId::source(7), CapturedTerm::Literal(0));
    for (all, index, expected) in [
        (false, zero, false),
        (true, CapturedValue::unknown(), false),
        (true, zero, true),
    ] {
        let [a, b] = [1, 3].map(|id| place(id, all, index));
        for current in [false, true] {
            assert_eq!(
                sets.one(&a).provably_same_while(&sets.one(&b), current),
                expected
            );
            assert_eq!(a.same_storage_while(&b, current), expected);
        }
    }
}

/// [OWN-7] Reaching distinct leaves below two selections of all costs
/// no extra path pairs compared with reusing one selection.
#[test]
fn comparing_two_formations_of_all_shares_the_joined_paths() {
    let counts = [5, 10, 20, 40].map(|levels| {
        let sets = Arc::new(PlaceSets::default());
        let root = sets.one(&ResolvedPlace::binding(BindingId(0)));
        let joined = (0..levels).fold(root, |above, _| {
            above
                .below([PlaceStep::Field(0)])
                .or(&above.below([PlaceStep::Field(1)]))
        });
        let at = |id, i| {
            let index = CapturedValue::new(CaptureId::source(7), CapturedTerm::Literal(i));
            joined.below([run(id, true), PlaceStep::Index(index)])
        };
        let left = at(1, 0);
        [1, 3].map(|id| {
            let right = at(id, 1);
            counted::take();
            let overlap = left.overlaps(&right, &Comparison::of(Known::OneState));
            let work = counted::take();
            assert_eq!(work.own + work.handed_over, 0);
            assert!(0 < work.pairs && work.pairs <= 24 * levels);
            (overlap, work.pairs)
        })
    });
    for [(same, baseline), (separate, pairs)] in counts {
        assert!(!same && !separate);
        assert!(pairs <= baseline);
    }
}

/// The work of that question grows with the levels at which references
/// joined, not with the paths, whether the other set holds the places, holds
/// others beside them, or was formed by a descent of its own.
#[test]
fn each_place_of_a_joined_set_is_asked_about_once() {
    let descent = |sets: &Arc<PlaceSets>, levels: usize, fields: [u32; 2]| {
        (0..levels).fold(
            sets.one(&ResolvedPlace::binding(BindingId(0))),
            |above, _| {
                let [one, other] = fields.map(|field| above.below([PlaceStep::Field(field)]));
                one.or(&other)
            },
        )
    };
    let mut most = 0;
    for levels in [5, 10, 20, 40] {
        let sets = Arc::new(PlaceSets::default());
        let named = descent(&sets, levels, [0, 1]);
        let leaf = |field| named.below([PlaceStep::Field(field)]);
        for (other, each) in [
            (leaf(0), true),
            (leaf(1), false),
            (descent(&sets, levels, [1, 0]), true),
        ] {
            counted::take();
            assert_eq!(
                leaf(0).each_overlaps(&other, &|_| true),
                each,
                "{levels} levels"
            );
            let work = counted::take();
            eprintln!("{levels} levels, each {each}: {work:?}");
            assert!(0 < work.pairs, "{levels} levels: the comparison is counted");
            most = most.max(work.pairs / levels);
            assert_eq!(
                work.handed_over + work.own,
                0,
                "{levels} levels: no place is listed"
            );
        }
    }
    assert!(most <= 24, "{most} comparisons for each level");
}

/// Whether two sets are the same is read off their nodes. Here each of many
/// references has another history, so the places that share a path so far are
/// another set of them for each path.
#[test]
fn two_sets_are_compared_without_the_sets_of_their_histories() {
    for levels in [6, 10, 14] {
        let sets = Arc::new(PlaceSets::default());
        let root = sets.one(&ResolvedPlace::binding(BindingId(0)));
        let mut references = vec![root; levels];
        for level in 0..levels {
            for (at, one) in references.iter_mut().enumerate() {
                let first = one.below([PlaceStep::Field(0)]);
                *one = if at == level {
                    first
                } else {
                    first.or(&one.below([PlaceStep::Field(1)]))
                };
            }
        }
        let joined = Places::join(references);
        counted::take();
        assert!(joined.provably_same(&joined));
        let work = counted::take();
        eprintln!("histories, {levels} levels: {work:?}");
        assert!(
            0 < work.pairs && work.pairs <= 2 * levels * levels,
            "{levels} levels: {work:?}"
        );
    }
}

/// What the graph makes of a set is what the same change makes of each of its
/// places.
#[test]
fn every_change_of_a_set_is_that_of_its_places() {
    let mut random = Lcg(17);
    let (mut changed, mut contained, mut missing, mut rewritten) = (0, 0, 0, 0);
    let (mut found, mut narrowed, mut reselected, mut shared_steps) = (0, 0, 0, 0);
    for case in 0..3000 {
        let sets = Arc::new(PlaceSets::default());
        let [(one, _), (other, _)] = references(&mut random, &sets);
        let unique = |places: Vec<ResolvedPlace>| {
            let mut seen = HashSet::new();
            places
                .into_iter()
                .filter(|place| seen.insert(place.clone()))
                .collect::<Vec<_>>()
        };
        let each = |change: &dyn Fn(&mut ResolvedPlace)| {
            let mut places = one.list.clone();
            places.iter_mut().for_each(change);
            unique(places)
        };
        let step = |step: PlaceStep| match step {
            PlaceStep::Index(_) => PlaceStep::Index(CapturedValue::unknown()),
            other => other,
        };
        let mapped = one.set.map(step).list(Listing::Rejection);
        changed += usize::from(mapped != one.list);
        assert_eq!(
            mapped,
            each(&|place| place.path.iter_mut().for_each(|at| *at = step(*at))),
            "case {case}"
        );
        assert_eq!(
            one.set
                .with_aliases(&[BindingId(5)])
                .list(Listing::Rejection),
            each(&|place| place.atomic_aliases = vec![BindingId(5)]),
            "case {case}"
        );
        // A cut may bring a later place's result before an earlier one's.
        let cut = one
            .set
            .above(|step| matches!(step, PlaceStep::Index(_)))
            .list(Listing::Rejection)
            .into_iter()
            .collect::<HashSet<_>>();
        let expected = each(&|place| {
            if let Some(at) = place
                .path
                .iter()
                .position(|step| matches!(step, PlaceStep::Index(_)))
            {
                place.path.truncate(at);
            }
        });
        assert_eq!(cut, expected.into_iter().collect(), "case {case}");
        assert_eq!(
            one.set.or(&other.set).list(Listing::Rejection),
            unique(one.list.iter().chain(&other.list).cloned().collect()),
            "case {case}"
        );
        let among = |places: &[ResolvedPlace], others: &[ResolvedPlace]| {
            places.iter().all(|place| {
                others.iter().any(|other| {
                    other.root == place.root && other.contains(place) && place.contains(other)
                })
            })
        };
        // Two sets told to be the same are, and a set is itself, whatever a
        // later write did to the spelling of its selectors.
        let same = [
            (
                &one,
                &one.set.or(&other.set),
                [&one.list[..], &other.list].concat(),
            ),
            (&other, &one.set, one.list.clone()),
            (&one, &one.lacking, one.lacking.list(Listing::Rejection)),
        ]
        .map(|(some, set, list)| {
            let same = some.set.provably_same(set);
            let expected = among(&some.list, &list) && among(&list, &some.list);
            assert!(expected || !same, "case {case}");
            expected && same
        });
        let known = among(&one.list, &one.list);
        let spelled = one
            .set
            .steps()
            .into_iter()
            .filter_map(PlaceStep::spelled_index);
        let superseded = spelled
            .map(|(capture, term)| (Some(capture), term))
            .collect::<Vec<_>>();
        let later = one.set.superseding(&superseded);
        for again in [&one.set, &later, &one.set.or(&later)] {
            assert_eq!(again.provably_same(&one.set), known, "case {case}");
        }
        // Each index read again from its source: the same places only while
        // no source was written since.
        let again = |step: PlaceStep| match step {
            PlaceStep::Index(value) => PlaceStep::Index(read_again(value)),
            PlaceStep::Page(value) => PlaceStep::Page(read_again(value)),
            step => step,
        };
        let reread = one
            .list
            .iter()
            .cloned()
            .map(|mut place| {
                place.path.iter_mut().for_each(|step| *step = again(*step));
                place
            })
            .collect::<Vec<_>>();
        let set = one.set.map(again);
        for current in [false, true] {
            let expected = one
                .list
                .iter()
                .zip(&reread)
                .all(|(place, again)| place.same_storage_while(again, current));
            assert_eq!(
                one.set.provably_same_while(&set, current),
                expected,
                "case {case}"
            );
            reselected += usize::from(expected && current && reread != one.list);
        }
        contained += usize::from(same[1]);
        missing += usize::from(known && !same[2]);
        rewritten += usize::from(known && later != one.set);
        let single = (one.list.len() == 1).then(|| one.list[0].clone());
        assert_eq!(one.set.single(), single, "case {case}");
        let edges = |places: &[ResolvedPlace]| {
            places
                .iter()
                .flat_map(|place| place.path.clone())
                .collect::<HashSet<_>>()
        };
        // The first place a reading of its steps ends in, among all places
        // and among the covering ones.
        let indices = |above: usize, step: PlaceStep| match step {
            PlaceStep::Index(_) => above + 1,
            PlaceStep::Field(1) => above + 4,
            _ => above,
        };
        for asked in 0..9 {
            let ends = |place: &ResolvedPlace| place.path.iter().copied().fold(0, indices) == asked;
            let first = one.set.first_ending(&|_| 0, &indices, &|end| end == asked);
            assert_eq!(
                first.as_ref().map(|(_, place)| place),
                one.list.iter().find(|place| ends(place)),
                "case {case}"
            );
            found += usize::from(first.is_some_and(|(order, _)| order.iter().any(|at| *at > 0)));
            // The places whose reading does not end so, in their order.
            let rest = one.set.ending_in(&|_| 0, &indices, &|end| end != asked);
            let expected = one.list.iter().filter(|place| !ends(place));
            let expected = expected.cloned().collect::<Vec<_>>();
            assert_eq!(rest.list(Listing::Rejection), expected, "case {case}");
            narrowed += usize::from(!expected.is_empty() && expected.len() < one.list.len());
        }
        let orders = one.list.iter().map(|place| one.set.order_of(place));
        let orders = orders.collect::<Option<Vec<_>>>().expect("a listed place");
        assert!(orders.is_sorted_by(|one, other| one < other), "case {case}");
        let has_index = |step: &PlaceStep| matches!(step, PlaceStep::Index(_));
        let covering = one.set.covering_in_order();
        assert!(
            covering.is_sorted_by(|(one, _), (other, _)| one < other),
            "case {case}"
        );
        assert_eq!(
            covering
                .into_iter()
                .find(|(_, place)| place.path.iter().any(has_index)),
            one.set.first_ending(
                &|_| false,
                &|above, step| above || has_index(&step),
                &|end| end
            ),
            "case {case}"
        );
        let covering = one.set.covering();
        assert!(
            covering.iter().all(|place| one.list.contains(place)),
            "case {case}"
        );
        assert_eq!(edges(&covering), edges(&one.list), "case {case}");
        // What a header reads below each root passes each step the places
        // below that root pass. The set's covering places do not, where two
        // roots share a step.
        for described in one.set.described() {
            let below = |places: &[ResolvedPlace]| {
                let root = &described.path;
                let same = |place: &&ResolvedPlace| {
                    place.root == root.root && place.atomic_aliases == root.atomic_aliases
                };
                edges(&places.iter().filter(same).cloned().collect::<Vec<_>>())
            };
            let expected = below(&one.list);
            assert_eq!(edges(&described.crossed), expected, "case {case}");
            assert_eq!(below(&described.crossed), expected, "case {case}");
            shared_steps += usize::from(below(&covering) != expected);
        }
        assert_eq!(covering.first(), one.list.first(), "case {case}");
        assert_eq!(
            one.set.steps().into_iter().collect::<HashSet<_>>(),
            edges(&one.list),
            "case {case}"
        );
    }
    assert!(changed >= 100, "{changed} sets changed");
    eprintln!(
        "{contained} other sets the same, {missing} told apart without a dropped arm, {rewritten} the same after a write, {found} first places past a first arm, {narrowed} sets with some of their places left out, {reselected} the same by their sources, {shared_steps} roots whose steps the covering places pass for another root alone"
    );
    assert!(shared_steps >= 20, "{shared_steps}");
    assert!(narrowed >= 100 && reselected >= 100);
    assert!(contained > 0 && missing >= 20 && rewritten >= 100 && found >= 100);
}
