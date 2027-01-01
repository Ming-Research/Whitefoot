//! [OP-10, OP-13, OP-17, STATE-3] pairs of storage rows over two windows
//! of windows, against a model that carries each row out as its Result value
//! cell says: every element and every length the state gives at the end is
//! the model's, at each assignment of the subscripts under which every row's
//! requirements hold. The model shares nothing with the state; it is a list
//! of lists of named elements.

use std::collections::HashMap;
use std::fmt::Write as _;

use super::*;

/// An element, by where it was before the first call or by the argument that
/// placed it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Element {
    Entry(usize, i128, i128),
    Placed(usize),
}

/// The outer windows `a` and `b`, each a list of inner ones.
type Model = [Vec<Vec<Element>>; 2];

/// The place a call's argument names: the outer window at a position, or an
/// inner one of it at a subscript parameter; with a second outer window and
/// subscript, the inner window a reference two arms bound names.
#[derive(Clone, Copy, Debug)]
struct Inner {
    outer: usize,
    at: usize,
    other: Option<(usize, usize)>,
}

#[derive(Clone, Copy, Debug)]
enum Row {
    PlaceBack(Inner, usize),
    TakeBack(Inner),
    PlaceFront(Inner, usize),
    TakeFront(Inner),
    InsertAt(Inner, usize, usize),
    RemoveAt(Inner, usize),
    Append(Inner, Inner),
    SplitOff(Inner, usize, Inner),
    Clear(Inner),
    Swap(Inner, Inner),
    AppendRows(usize),
    SplitRows(usize, usize),
    /// The last inner window of one outer window, placed at the end of the
    /// other.
    Pass(usize),
}

/// A deterministic source of choices.
struct Choices(u64);

impl Choices {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % u64::try_from(bound).expect("a bound")).expect("a choice")
    }
}

/// The parameters of a program: subscripts `x`, and placed values `q`.
#[derive(Default)]
struct Parameters {
    subscripts: usize,
    placed: usize,
}

impl Parameters {
    /// A subscript parameter: often one an earlier call used.
    fn subscript(&mut self, choices: &mut Choices) -> usize {
        if self.subscripts > 0 && choices.below(3) == 0 {
            return choices.below(self.subscripts);
        }
        self.subscripts += 1;
        self.subscripts - 1
    }

    fn value(&mut self) -> usize {
        self.placed += 1;
        self.placed - 1
    }

    fn inner(&mut self, choices: &mut Choices, joined: bool) -> Inner {
        let mut place = || (choices.below(2), self.subscript(choices));
        let (outer, at) = place();
        Inner {
            outer,
            at,
            other: joined.then(place),
        }
    }
}

/// How many kinds of row there are; the last two are a ring's.
const KINDS: usize = 13;

/// A row of the kind numbered `kind`, through a reference two arms bound
/// where `joined` and the kind takes an inner window.
fn row(kind: usize, joined: bool, choices: &mut Choices, parameters: &mut Parameters) -> Row {
    let first = parameters.inner(choices, joined);
    match kind {
        0 => Row::PlaceBack(first, parameters.value()),
        1 => Row::TakeBack(first),
        2 => Row::InsertAt(first, parameters.subscript(choices), parameters.value()),
        3 => Row::RemoveAt(first, parameters.subscript(choices)),
        4 => Row::Append(first, parameters.inner(choices, joined)),
        5 => Row::SplitOff(
            first,
            parameters.subscript(choices),
            parameters.inner(choices, !joined),
        ),
        6 => Row::Clear(first),
        7 => Row::Swap(
            parameters.inner(choices, false),
            parameters.inner(choices, false),
        ),
        8 => Row::AppendRows(choices.below(2)),
        9 => Row::SplitRows(choices.below(2), parameters.subscript(choices)),
        10 => Row::Pass(choices.below(2)),
        11 => Row::PlaceFront(first, parameters.value()),
        _ => Row::TakeFront(first),
    }
}

const OUTER: [&str; 2] = ["a", "b"];

/// The text of the calls, a joined reference bound right before its call.
fn text(rows: &[Row]) -> String {
    let mut body = String::new();
    for (position, row) in rows.iter().enumerate() {
        let mut named = |inner: Inner, role: &str| {
            let place = |(outer, at): (usize, usize)| format!("&{}^[x{at}]", OUTER[outer]);
            let first = place((inner.outer, inner.at));
            let Some(other) = inner.other else {
                return first;
            };
            let name = format!("{role}{position}");
            let _ = writeln!(
                body,
                "  let {name} = if flag {{\n    give {first};\n  }} else {{\n    give {};\n  }}",
                place(other)
            );
            name
        };
        let call = match *row {
            Row::PlaceBack(window, value) => format!(
                "place_back(window: {}, value: q{value})",
                named(window, "to")
            ),
            Row::TakeBack(window) => format!(
                "let gone{position} = take_back(window: {})",
                named(window, "to")
            ),
            Row::PlaceFront(window, value) => format!(
                "place_front(window: {}, value: q{value})",
                named(window, "to")
            ),
            Row::TakeFront(window) => format!(
                "let gone{position} = take_front(window: {})",
                named(window, "to")
            ),
            Row::InsertAt(window, at, value) => format!(
                "insert_at(window: {}, index: x{at}, value: q{value})",
                named(window, "to")
            ),
            Row::RemoveAt(window, at) => format!(
                "let gone{position} = remove_at(window: {}, index: x{at})",
                named(window, "to")
            ),
            Row::Append(to, from) => format!(
                "append(destination: {}, source: {})",
                named(to, "to"),
                named(from, "from")
            ),
            Row::SplitOff(from, at, to) => {
                format!(
                    "split_off(source: {}, index: x{at}, destination: {})",
                    named(from, "from"),
                    named(to, "to")
                )
            }
            Row::Clear(window) => format!("clear(window: {})", named(window, "to")),
            Row::Swap(first, second) => format!(
                "swap(first: {}, second: {})",
                named(first, "to"),
                named(second, "from")
            ),
            Row::AppendRows(to) => format!(
                "append(destination: {}, source: {})",
                OUTER[to],
                OUTER[1 - to]
            ),
            Row::SplitRows(from, at) => format!(
                "split_off(source: {}, index: x{at}, destination: {})",
                OUTER[from],
                OUTER[1 - from]
            ),
            Row::Pass(from) => format!(
                "let row{position} = take_back(window: {});\n  place_back(window: {}, value: move row{position})",
                OUTER[from],
                OUTER[1 - from]
            ),
        };
        let _ = writeln!(body, "  {call};");
    }
    body
}

/// The outer windows `rows` writes.
fn written(rows: &[Row]) -> [bool; 2] {
    let mut written = [false; 2];
    let mut inner = |inner: Inner| {
        written[inner.outer] = true;
        if let Some((outer, _)) = inner.other {
            written[outer] = true;
        }
    };
    for row in rows {
        match *row {
            Row::PlaceBack(window, _)
            | Row::TakeBack(window)
            | Row::PlaceFront(window, _)
            | Row::TakeFront(window)
            | Row::InsertAt(window, ..)
            | Row::RemoveAt(window, _)
            | Row::Clear(window) => inner(window),
            Row::Append(first, second)
            | Row::SplitOff(first, _, second)
            | Row::Swap(first, second) => {
                inner(first);
                inner(second);
            }
            Row::AppendRows(_) | Row::SplitRows(..) | Row::Pass(_) => {
                for outer in 0..2 {
                    inner(Inner {
                        outer,
                        at: 0,
                        other: None,
                    });
                }
            }
        }
    }
    written
}

/// How many elements each window holds at most, as its type says.
const CAPACITY: usize = 8;

/// `model` after `rows` at the subscripts `x`, each requirement checked;
/// `None` where one fails, or where a call's two windows are one.
fn run(mut model: Model, rows: &[Row], x: &[usize], flag: bool) -> Option<Model> {
    for row in rows {
        let place = |model: &Model, inner: Inner| {
            let (outer, at) = match inner.other {
                Some(other) if !flag => other,
                _ => (inner.outer, inner.at),
            };
            // Both arms form their references only to windows that are there.
            let formed = inner
                .other
                .is_none_or(|(outer, at)| x[at] < model[outer].len())
                && x[inner.at] < model[inner.outer].len();
            formed.then_some((outer, x[at]))
        };
        match *row {
            Row::PlaceBack(window, value) => {
                let (outer, at) = place(&model, window)?;
                (model[outer][at].len() < CAPACITY)
                    .then(|| model[outer][at].push(Element::Placed(value)))?;
            }
            Row::TakeBack(window) => {
                let (outer, at) = place(&model, window)?;
                model[outer][at].pop()?;
            }
            Row::PlaceFront(window, value) => {
                let (outer, at) = place(&model, window)?;
                (model[outer][at].len() < CAPACITY)
                    .then(|| model[outer][at].insert(0, Element::Placed(value)))?;
            }
            Row::TakeFront(window) => {
                let (outer, at) = place(&model, window)?;
                (!model[outer][at].is_empty()).then(|| model[outer][at].remove(0))?;
            }
            Row::InsertAt(window, index, value) => {
                let (outer, at) = place(&model, window)?;
                let window = &mut model[outer][at];
                (x[index] <= window.len() && window.len() < CAPACITY)
                    .then(|| window.insert(x[index], Element::Placed(value)))?;
            }
            Row::RemoveAt(window, index) => {
                let (outer, at) = place(&model, window)?;
                (x[index] < model[outer][at].len()).then(|| model[outer][at].remove(x[index]))?;
            }
            Row::Append(to, from) | Row::SplitOff(from, _, to) => {
                let (to, from) = (place(&model, to)?, place(&model, from)?);
                let index = if let Row::SplitOff(_, index, _) = *row {
                    x[index]
                } else {
                    0
                };
                let held = model[from.0][from.1].len();
                if to == from || index > held || held - index > CAPACITY - model[to.0][to.1].len() {
                    return None;
                }
                let moved = model[from.0][from.1].split_off(index);
                model[to.0][to.1].extend(moved);
            }
            Row::Clear(window) => {
                let (outer, at) = place(&model, window)?;
                model[outer][at].clear();
            }
            Row::Swap(first, second) => {
                let (first, second) = (place(&model, first)?, place(&model, second)?);
                let held = std::mem::take(&mut model[first.0][first.1]);
                if first == second {
                    model[first.0][first.1] = held;
                } else {
                    model[first.0][first.1] =
                        std::mem::replace(&mut model[second.0][second.1], held);
                }
            }
            Row::AppendRows(to) => {
                let moved = std::mem::take(&mut model[1 - to]);
                (moved.len() + model[to].len() <= CAPACITY).then(|| model[to].extend(moved))?;
            }
            Row::SplitRows(from, index) => {
                let held = model[from].len();
                if x[index] > held || held - x[index] > CAPACITY - model[1 - from].len() {
                    return None;
                }
                let moved = model[from].split_off(x[index]);
                model[1 - from].extend(moved);
            }
            Row::Pass(from) => {
                let moved = model[from].pop()?;
                (model[1 - from].len() < CAPACITY).then(|| model[1 - from].push(moved))?;
            }
        }
    }
    Some(model)
}

/// What the state's values are at one assignment.
struct Reader<'r, 'f> {
    state: &'r State<'f>,
    outer: [IrRootId; 2],
    /// The parameters' values.
    numbers: &'r [(ValueId, i128)],
    placed: &'r [ValueId],
    lengths: [Vec<i128>; 2],
    /// The arm each join was reached by.
    arm: usize,
    known: HashMap<ValueId, Option<i128>>,
}

impl Reader<'_, '_> {
    /// `value` with each case decided; `None` where a case is not known.
    fn settled(&mut self, mut value: ValueId) -> Option<ValueId> {
        loop {
            value = match self.state.node(value).clone() {
                Node::Cond {
                    conditions,
                    then,
                    otherwise,
                } => {
                    if self.all(&conditions)? {
                        then
                    } else {
                        otherwise
                    }
                }
                Node::Select { arms, .. } => arms[self.arm],
                Node::ReadBack { written, .. } => written,
                _ => return Some(value),
            };
        }
    }

    /// Whether every condition holds; one that fails decides it.
    fn all(&mut self, conditions: &[Condition]) -> Option<bool> {
        let mut unknown = false;
        for condition in conditions {
            let holds = match *condition {
                Condition::Taken { arm, .. } => Some(arm == self.arm),
                Condition::Equal(left, right) => self
                    .number(left)
                    .zip(self.number(right))
                    .map(|(left, right)| left == right),
                Condition::Less(left, right) => self
                    .number(left)
                    .zip(self.number(right))
                    .map(|(left, right)| left < right),
                Condition::AtOrPast { index, length } => self
                    .number(index)
                    .zip(self.number(length))
                    .map(|(index, length)| index >= length),
                ref other => panic!("no range is read: {other:?}"),
            };
            match holds {
                Some(false) => return Some(false),
                Some(true) => {}
                None => unknown = true,
            }
        }
        (!unknown).then_some(true)
    }

    fn number(&mut self, value: ValueId) -> Option<i128> {
        if let Some(known) = self.known.get(&value) {
            return *known;
        }
        let number = self.number_anew(value);
        self.known.insert(value, number);
        number
    }

    fn number_anew(&mut self, value: ValueId) -> Option<i128> {
        let value = self.settled(value)?;
        if let Some((_, number)) = self.numbers.iter().find(|(known, _)| *known == value) {
            return Some(*number);
        }
        if let Some(integer) = self.state.integer(value) {
            return integer.small();
        }
        match self.state.node(value).clone() {
            Node::Sum { terms, constant } => {
                let mut total = constant.small()?;
                for (term, coefficient) in terms {
                    total += self.number(term)? * coefficient.small()?;
                }
                Some(total)
            }
            Node::Entry { root, path } => {
                let outer = self.outer.iter().position(|known| *known == root)?;
                match path.as_slice() {
                    [Step::Measure(CheckedMeasure::Length)] => {
                        i128::try_from(self.lengths[outer].len()).ok()
                    }
                    [Step::Index(at), Step::Measure(CheckedMeasure::Length)] => {
                        let at = usize::try_from(self.number(*at)?).ok()?;
                        self.lengths[outer].get(at).copied()
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn element(&mut self, value: ValueId) -> Option<Element> {
        let value = self.settled(value)?;
        if let Some(placed) = self.placed.iter().position(|placed| *placed == value) {
            return Some(Element::Placed(placed));
        }
        let Node::Entry { root, path } = self.state.node(value).clone() else {
            return None;
        };
        let outer = self.outer.iter().position(|known| *known == root)?;
        let [Step::Index(at), Step::Index(slot)] = path.as_slice() else {
            return None;
        };
        Some(Element::Entry(
            outer,
            self.number(*at)?,
            self.number(*slot)?,
        ))
    }
}

/// What a program's reads said that the model did not, and how many were
/// compared.
#[derive(Default)]
struct Compared {
    reads: usize,
    wrong: Vec<String>,
    unknown: Vec<String>,
}

/// The subscripts, the arm, the lengths of the inner windows at entry, and
/// what the model holds after the calls.
struct Assignment {
    x: Vec<usize>,
    flag: bool,
    lengths: [Vec<usize>; 2],
    last: Model,
}

/// Up to `wanted` assignments under which every requirement of `rows` holds;
/// none where no small one does, as where a row needs an element of a window
/// the one before it empties.
fn assignments(
    rows: &[Row],
    subscripts: usize,
    choices: &mut Choices,
    wanted: usize,
) -> Vec<Assignment> {
    let drawn = (0..4000).filter_map(|_| {
        let x = (0..subscripts)
            .map(|_| choices.below(4))
            .collect::<Vec<_>>();
        let flag = choices.below(2) == 0;
        let lengths = [0, 1].map(|_| {
            let count = choices.below(4) + 1;
            (0..count).map(|_| choices.below(4)).collect::<Vec<_>>()
        });
        let start: Model = [0, 1].map(|outer| {
            lengths[outer]
                .iter()
                .enumerate()
                .map(|(at, length)| {
                    (0..*length)
                        .map(|slot| Element::Entry(outer, signed(at), signed(slot)))
                        .collect()
                })
                .collect()
        });
        let last = run(start, rows, &x, flag)?;
        Some(Assignment {
            x,
            flag,
            lengths,
            last,
        })
    });
    drawn.take(wanted).collect()
}

/// Compares every read of the end of `rows` at each of `assignments`.
fn compared(
    rows: &[Row],
    parameters: &Parameters,
    ring: bool,
    assignments: &[Assignment],
) -> Compared {
    let inner = if ring {
        "Ring<u64, 8>"
    } else {
        "Slots<u64, 8>"
    };
    let mut head = String::new();
    for at in 0..parameters.subscripts {
        let _ = write!(head, ", x{at}: u64");
    }
    for value in 0..parameters.placed {
        let _ = write!(head, ", q{value}: u64");
    }
    let effects = OUTER
        .iter()
        .zip(written(rows))
        .filter(|(_, written)| *written)
        .map(|(name, _)| format!("writes({name})"))
        .collect::<Vec<_>>()
        .join(", ");
    let body = text(rows);
    let items = format!(
        "fn turn(a: &Slots<{inner}, 8>, b: &Slots<{inner}, 8>, flag: Bool, r: u64, k: u64{head}) -> result: u64 {effects} {{\n{body}  return k;\n}}\n"
    );
    let mut found = Compared::default();
    with_state_of(&items, "turn", |kept, state| {
        let outer = OUTER.map(|name| root(&kept.form, storage(parameter(&kept.function, name))));
        let end = return_point(&kept.form);
        let named = |state: &mut State<'_>, name: String| parameter_value(kept, state, &name);
        let [r, k] = ["r", "k"].map(|name| named(state, name.to_owned()));
        let subscripts = (0..parameters.subscripts)
            .map(|at| named(state, format!("x{at}")))
            .collect::<Vec<_>>();
        let placed = (0..parameters.placed)
            .map(|at| named(state, format!("q{at}")))
            .collect::<Vec<_>>();
        let mut read = |root, path: &[Step]| {
            state
                .value_at(end, root, path)
                .expect("a value")
                .expect("the root holds a value")
        };
        let length = Step::Measure(CheckedMeasure::Length);
        // Each window is read at a subscript of its own and at each one the
        // calls used.
        let rows_read = std::iter::once(r)
            .chain(subscripts.iter().copied())
            .collect::<Vec<_>>();
        let reads = outer.map(|root| {
            let inner = rows_read
                .iter()
                .map(|at| {
                    (
                        read(root, &[Step::Index(*at), length]),
                        read(root, &[Step::Index(*at), Step::Index(k)]),
                    )
                })
                .collect::<Vec<_>>();
            (read(root, &[length]), inner)
        });
        assert_eq!(state.validate(), Ok(()), "{body}");
        let state = &*state;
        let mut said: [Compared; 2] = Default::default();
        for Assignment {
            x,
            flag,
            lengths,
            last,
        } in assignments
        {
            for (which, said) in said.iter_mut().enumerate() {
                let arm = usize::from(*flag) ^ which;
                let mut compare =
                    |numbers: &[(ValueId, i128)],
                     what: String,
                     value: ValueId,
                     expected: Result<usize, Element>| {
                        let mut reader = Reader {
                            state,
                            outer,
                            numbers,
                            placed: &placed,
                            lengths: [0, 1].map(|outer: usize| {
                                lengths[outer]
                                    .iter()
                                    .map(|length| signed(*length))
                                    .collect()
                            }),
                            arm,
                            known: HashMap::new(),
                        };
                        let (known, agrees, told) = match expected {
                            Ok(length) => {
                                let number = reader.number(value);
                                (
                                    number.is_some(),
                                    number == Some(signed(length)),
                                    format!("{number:?}, not {length}"),
                                )
                            }
                            Err(element) => {
                                let given = reader.element(value);
                                (
                                    given.is_some(),
                                    given == Some(element),
                                    format!("{given:?}, not {element:?}"),
                                )
                            }
                        };
                        said.reads += 1;
                        if !agrees {
                            let line = format!(
                                "{what} at x = {x:?}, flag {flag}, lengths {lengths:?}: {told}"
                            );
                            let lines = if known {
                                &mut said.wrong
                            } else {
                                &mut said.unknown
                            };
                            lines.push(line);
                        }
                    };
                let mut numbers = subscripts
                    .iter()
                    .zip(x)
                    .map(|(value, x)| (*value, signed(*x)))
                    .collect::<Vec<_>>();
                numbers.extend([(r, 0), (k, 0)]);
                let (at_r, at_k) = (numbers.len() - 2, numbers.len() - 1);
                for outer in 0..2 {
                    compare(
                        &numbers,
                        format!("{}.len", OUTER[outer]),
                        reads[outer].0,
                        Ok(last[outer].len()),
                    );
                    for (position, (measured, element)) in reads[outer].1.iter().enumerate() {
                        let places = if position == 0 {
                            (0..last[outer].len()).collect()
                        } else {
                            vec![x[position - 1]]
                        };
                        for at in places {
                            let Some(window) = last[outer].get(at) else {
                                continue;
                            };
                            numbers[at_r].1 = signed(at);
                            let by = if position == 0 {
                                "r".to_owned()
                            } else {
                                format!("x{}", position - 1)
                            };
                            compare(
                                &numbers,
                                format!("{}[{by} = {at}].len", OUTER[outer]),
                                *measured,
                                Ok(window.len()),
                            );
                            for (slot, expected) in window.iter().enumerate() {
                                numbers[at_k].1 = signed(slot);
                                compare(
                                    &numbers,
                                    format!("{}[{by} = {at}][{slot}]", OUTER[outer]),
                                    *element,
                                    Err(*expected),
                                );
                            }
                        }
                    }
                }
            }
        }
        // Which arm the flag takes is the graph's to number, one way for
        // every join.
        let [first, second] = said;
        found = if first.wrong.len() <= second.wrong.len() {
            first
        } else {
            second
        };
        for line in found.wrong.iter_mut().chain(&mut found.unknown) {
            let _ = write!(line, "\nafter\n{body}");
        }
    });
    found
}

fn signed(number: usize) -> i128 {
    i128::try_from(number).expect("a small number")
}

/// [OP-10, OP-17, STATE-3] a row that follows another leaves each element and
/// each length where the model does: every kind of row, on one window and
/// through a reference two arms bound, after a row that lets it run. The second
/// row finds windows that are not the ones at entry, which no single call
/// shows, and what it leaves is read at once, so a wrong row alone shows too.
/// A value the state does not know is no wrong one, but every row here gives
/// each element a filled slot holds, so none is left open either.
#[test]
fn rows_in_sequence_leave_what_carrying_them_out_leaves() {
    let mut choices = Choices(2);
    let mut reads = 0;
    let (mut wrong, mut unknown) = (Vec::new(), Vec::new());
    for (joined, kind) in [false, true]
        .into_iter()
        .flat_map(|joined| (0..KINDS).map(move |kind| (joined, kind)))
    {
        let ring = kind >= KINDS - 2 || kind % 3 == 0;
        let (rows, parameters, assignments) = std::iter::repeat_with(|| {
            let mut parameters = Parameters::default();
            let earlier = choices.below(if ring { KINDS } else { KINDS - 2 });
            let across = choices.below(3) == 0;
            let rows = [
                row(earlier, across, &mut choices, &mut parameters),
                row(kind, joined, &mut choices, &mut parameters),
            ];
            let assignments = assignments(&rows, parameters.subscripts, &mut choices, 4);
            (rows, parameters, assignments)
        })
        .take(20)
        .find(|(.., assignments)| assignments.len() == 4)
        .expect("a pair of rows whose requirements hold");
        let found = compared(&rows, &parameters, ring, &assignments);
        reads += found.reads;
        wrong.extend(found.wrong.into_iter().take(1));
        unknown.extend(found.unknown.into_iter().take(1));
    }
    eprintln!("{reads} reads compared");
    assert!(
        wrong.is_empty(),
        "{} programs read a wrong value:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(4)].join("\n")
    );
    assert!(
        unknown.is_empty(),
        "{} programs read a value the rows give and the state does not:\n{}",
        unknown.len(),
        unknown[..unknown.len().min(4)].join("\n")
    );
}
