//! [INV-2] the unit's carried sets and their limit against the rule read
//! literally: every path of a generated program's types is listed one step at
//! a time, the paths of each declared invariant and the distinct steps on a
//! way to it are counted, and the first item over its allowance is looked up
//! in the listing. The listing shares nothing with the compiler: it walks the
//! description the program is written from.

use std::collections::{HashMap, HashSet};

use super::super::forms_of;
use super::nominal;
use crate::semantic::kernel::invariant::Carried;
use crate::semantic::kernel::invariant::limit::{CarriedSet, FACTOR};
use crate::semantic::kernel::relation::Step as ReadStep;
use crate::semantic::kernel::state::recording::KeptForm;

/// A field of a generated struct, over the struct of the number it holds.
#[derive(Clone, Copy, Debug)]
enum Part {
    Own(usize),
    Row(usize),
    Boxed(usize),
    Slots(usize),
    Segments(usize),
    Link(usize),
}

/// A generated struct: whether it declares a range invariant between its
/// plain ones, how many plain ones, and its fields after the integers those
/// read.
#[derive(Clone, Debug)]
struct Shape {
    ranged: bool,
    plain: usize,
    parts: Vec<Part>,
}

/// A type of the program, told apart by its instance. A `Run` is the segment
/// a `Segments` subscript selects and is no nominal type [TYPE-12].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Ty {
    Struct(usize),
    Row(usize),
    Boxed(usize),
    BoxedSlots(usize),
    Slots(usize),
    BoxedSegments(usize),
    Segments(usize),
    Run(usize),
    Link(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    Field(u32),
    Payload(u32, u32),
    Index,
}

/// An item of a carried set: its path, the struct that declares its invariant
/// and the invariant's place there.
type Item = (Vec<Step>, usize, usize);

#[derive(Debug, PartialEq)]
enum Expected {
    Within(Vec<Item>),
    Over { item: Item, ways: usize },
}

impl Shape {
    /// The bound variables of each declared invariant, in written order.
    fn declared(&self) -> Vec<usize> {
        let mut own = vec![0; self.plain];
        if self.ranged {
            own.insert(self.plain.min(1), 1);
        }
        own
    }

    fn written(&self, number: usize) -> String {
        let mut text = format!("struct S{number} {{\n  v: u64;\n");
        if self.ranged {
            text.push_str("  cells: Array<u64, 4>;\n");
        }
        for (place, part) in self.parts.iter().enumerate() {
            let ty = match part {
                Part::Own(to) => format!("S{to}"),
                Part::Row(to) => format!("Array<S{to}, 2>"),
                Part::Boxed(to) => format!("Box<S{to}>"),
                Part::Slots(to) => format!("Box<Slots<S{to}>>"),
                Part::Segments(to) => format!("Box<Segments<S{to}>>"),
                Part::Link(to) => format!("Link{to}"),
            };
            text.push_str(&format!("  part{place}: {ty};\n"));
        }
        for (place, own) in self.declared().into_iter().enumerate() {
            if own == 0 {
                text.push_str(&format!("  invariant low{place}(s): s.v <= 9_u64;\n"));
            } else {
                text.push_str(&format!(
                    "  invariant(s): forall low{place}(k in 0_u64..s^.cells.len): s^.cells[k] <= 9_u64;\n"
                ));
            }
        }
        text.push_str("}\n\n");
        text
    }
}

/// The steps below `ty` in declaration order; the integer fields are left
/// out, since no invariant is declared below them.
fn steps(shapes: &[Shape], ty: Ty) -> Vec<(Step, Ty)> {
    match ty {
        Ty::Struct(number) => {
            let shape = &shapes[number];
            let first = 1 + u32::from(shape.ranged);
            (first..)
                .zip(&shape.parts)
                .map(|(field, part)| {
                    let to = match *part {
                        Part::Own(to) => Ty::Struct(to),
                        Part::Row(to) => Ty::Row(to),
                        Part::Boxed(to) => Ty::Boxed(to),
                        Part::Slots(to) => Ty::BoxedSlots(to),
                        Part::Segments(to) => Ty::BoxedSegments(to),
                        Part::Link(to) => Ty::Link(to),
                    };
                    (Step::Field(field), to)
                })
                .collect()
        }
        Ty::Boxed(to) => vec![(Step::Field(0), Ty::Struct(to))],
        Ty::BoxedSlots(to) => vec![(Step::Field(0), Ty::Slots(to))],
        Ty::BoxedSegments(to) => vec![(Step::Field(0), Ty::Segments(to))],
        Ty::Row(to) | Ty::Slots(to) | Ty::Run(to) => vec![(Step::Index, Ty::Struct(to))],
        Ty::Segments(to) => vec![(Step::Index, Ty::Run(to))],
        Ty::Link(to) => vec![(Step::Payload(1, 0), Ty::Boxed(to))],
    }
}

/// Every type a sequence of steps reaches from `from`, itself included.
fn reached(shapes: &[Shape], from: Ty) -> HashSet<Ty> {
    let mut met = HashSet::from([from]);
    let mut pending = vec![from];
    while let Some(ty) = pending.pop() {
        for (_, to) in steps(shapes, ty) {
            if met.insert(to) {
                pending.push(to);
            }
        }
    }
    met
}

/// What INV-2 says of the struct `root`, by listing all its paths.
fn expected(shapes: &[Shape], root: usize) -> Expected {
    let root = Ty::Struct(root);
    let mut items: Vec<Item> = Vec::new();
    let mut level = vec![(Vec::new(), vec![root], root)];
    while !level.is_empty() {
        let mut longer = Vec::new();
        for (path, met, last) in level {
            let subscripts = path.iter().filter(|step| **step == Step::Index).count();
            if let Ty::Struct(number) = last {
                for (place, own) in shapes[number].declared().into_iter().enumerate() {
                    if own + subscripts <= 2 {
                        items.push((path.clone(), number, place));
                    }
                }
            }
            for (step, to) in steps(shapes, last) {
                if !matches!(to, Ty::Run(_)) && met.contains(&to) {
                    continue;
                }
                let mut path = path.clone();
                path.push(step);
                // Nothing is lifted past two subscripts.
                if path.iter().filter(|step| **step == Step::Index).count() <= 2 {
                    let mut met = met.clone();
                    met.push(to);
                    longer.push((path, met, to));
                }
            }
        }
        level = longer;
    }
    let mut paths: HashMap<(usize, usize), usize> = HashMap::new();
    for (_, declaring, place) in items.iter().filter(|(path, ..)| !path.is_empty()) {
        *paths.entry((*declaring, *place)).or_default() += 1;
    }
    let ways = |declaring: usize| {
        reached(shapes, root)
            .into_iter()
            .flat_map(|ty| steps(shapes, ty))
            .filter(|(_, to)| reached(shapes, *to).contains(&Ty::Struct(declaring)))
            .count()
    };
    let over = paths
        .iter()
        .filter(|((declaring, _), count)| **count > 16 * ways(*declaring))
        .map(|(declared, _)| *declared)
        .collect::<HashSet<_>>();
    match items
        .iter()
        .find(|(path, declaring, place)| !path.is_empty() && over.contains(&(*declaring, *place)))
    {
        Some(item) => Expected::Over {
            item: item.clone(),
            ways: ways(item.1),
        },
        None => Expected::Within(items),
    }
}

/// What the unit's table says of the same struct.
fn answered(form: &KeptForm, root: usize) -> Expected {
    let item = |carried: &Carried| -> Item {
        let path = carried
            .path
            .iter()
            .map(|step| match step {
                ReadStep::Field(field) => Step::Field(*field),
                ReadStep::Payload { variant, field } => Step::Payload(*variant, *field),
                ReadStep::Index(_) => Step::Index,
                other => panic!("no step of a carried path: {other:?}"),
            })
            .collect();
        let name = form
            .nominals
            .iter()
            .find(|nominal| nominal.id == carried.declaring)
            .map(|nominal| {
                nominal
                    .name
                    .trim_start_matches('S')
                    .parse()
                    .expect("a generated struct")
            })
            .expect("a declaration");
        (path, name, carried.ordinal as usize)
    };
    match &*form
        .contracts
        .carried(nominal(form, &format!("S{root}")), form.types())
    {
        CarriedSet::Within(carried) => Expected::Within(carried.iter().map(item).collect()),
        CarriedSet::Over(excess) => {
            assert_eq!(excess.allowance(), FACTOR * excess.ways);
            Expected::Over {
                item: item(&excess.item),
                ways: excess.ways,
            }
        }
    }
}

/// A fixed sequence, so that every run checks the same programs.
struct Sequence(u64);

impl Sequence {
    fn below(&mut self, end: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).expect("31 bits") % end
    }
}

/// Six structs of up to three fields of any kind, a field that needs no
/// indirection over an earlier struct and any other over any struct, so the
/// types hold each other, repeat and stop at two subscripts.
fn tangled(sequence: &mut Sequence) -> Vec<Shape> {
    (0..6)
        .map(|number| Shape {
            ranged: sequence.below(3) == 0,
            plain: sequence.below(3),
            parts: (0..=sequence.below(3))
                .map(|_| {
                    let any = sequence.below(6);
                    match sequence.below(6) {
                        0 if number > 0 => Part::Own(any % number),
                        1 if number > 0 => Part::Row(any % number),
                        2 => Part::Slots(any),
                        3 => Part::Segments(any),
                        _ => Part::Link(any),
                    }
                })
                .collect(),
        })
        .collect()
}

/// Ten structs, each mostly of two or three fields of the one before it, so
/// the paths double and the highest are about the limit.
fn tall(sequence: &mut Sequence) -> Vec<Shape> {
    (0..10_usize)
        .map(|number| Shape {
            ranged: number == 0 && sequence.below(2) == 0,
            plain: usize::from(number == 0 || sequence.below(4) == 0),
            parts: (0..if number == 0 {
                0
            } else {
                2 + sequence.below(5) / 4
            })
                .map(|_| {
                    let below = number - 1;
                    match sequence.below(12) {
                        0 => Part::Own(below.saturating_sub(1)),
                        1 => Part::Row(below),
                        2 => Part::Link(below),
                        3 => Part::Boxed(below),
                        _ => Part::Own(below),
                    }
                })
                .collect(),
        })
        .collect()
}

/// Checks every struct from `from` up, and gives how many are within the
/// limit and how many over it.
fn agree(shapes: &[Shape], from: usize) -> (usize, usize) {
    let mut items = String::new();
    for (number, shape) in shapes.iter().enumerate() {
        items.push_str(&shape.written(number));
        items.push_str(&format!(
            "enum Link{number} {{\n  End{number}();\n  Next{number}(part: Box<S{number}>);\n}}\n\n"
        ));
    }
    let parameters = (0..shapes.len())
        .map(|number| format!("s{number}: &S{number}"))
        .collect::<Vec<_>>();
    items.push_str(&format!(
        "fn hold({}) -> r: unit pure {{\n  return unit;\n}}\n",
        parameters.join(", ")
    ));
    let forms = forms_of(&items, &["hold"]);
    let mut counts = (0, 0);
    for root in from..shapes.len() {
        let expected = expected(shapes, root);
        assert_eq!(answered(&forms[0], root), expected, "S{root} of\n{items}");
        match expected {
            Expected::Within(_) => counts.0 += 1,
            Expected::Over { .. } => counts.1 += 1,
        }
    }
    counts
}

/// [INV-2, TYPE-12] over types that hold each other through payloads, boxes
/// and storage, the carried set is the listing: its items, their order, where
/// a path stops at a type it has met and which invariants two subscripts
/// leave.
#[test]
fn the_carried_sets_of_tangled_types_are_the_rules_listing() {
    let mut sequence = Sequence(1104);
    let mut within = 0;
    for _ in 0..24 {
        within += agree(&tangled(&mut sequence), 0).0;
    }
    assert!(within > 100, "{within} types within the limit");
}

/// [INV-2] about the limit, a type is refused exactly where the listing has
/// more than 16 paths for each distinct step, with the listing's first item
/// over and its number of steps.
#[test]
fn the_refusals_of_tall_types_are_the_rules_listing() {
    let mut sequence = Sequence(2026);
    let mut counts = (0, 0);
    for _ in 0..8 {
        let (within, over) = agree(&tall(&mut sequence), 7);
        counts = (counts.0 + within, counts.1 + over);
    }
    assert!(
        counts.0 >= 3 && counts.1 >= 3,
        "types within and over the limit: {counts:?}"
    );
}
