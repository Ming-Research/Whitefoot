//! [REF-1, REF-2] what a loop header's descriptions let a reference name, for
//! random programs of nested loops, branches and references rebound to places,
//! to each other and to projections of each other.
//!
//! Two references that are not the compiler judge each program. One runs it: its branches and
//! counts are drawn at random, and it says which place each write reached. The other reads REF-1 of
//! the specification as written, with listed places: at a header each root has one path shape, or
//! the longest common prefix by step kinds with unknown steps below it. The header tests of
//! `kernel_state` and the conformance cases hold programs chosen by hand; none compares a whole
//! nest of loops with either reference.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::with_semantics;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrRootKey, IrStep};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::kernel::state::Point;
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::Step as StateStep;
use crate::semantic::model::{BindingId, CheckedStatement, CheckedValue};
use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The storage roots: two trees three fields deep and an array of leaves.
const ROOTS: [&str; 3] = ["l", "m", "xs"];
/// The references: the first three name a leaf's field, the others a leaf.
const HOLDERS: [&str; 5] = ["p", "q", "r", "u", "v"];
const FIELDS: usize = 3;

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % count as u64).expect("a small number")
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Step {
    Field(u32),
    /// An element, `None` where its subscript is an identity of a header.
    Element(Option<u64>),
    Tail,
}

impl Step {
    /// The step without its captured value.
    const fn kind(self) -> Self {
        match self {
            Self::Element(_) => Self::Element(None),
            other => other,
        }
    }
}

type Place = (usize, Vec<Step>);

#[derive(Clone, Debug)]
enum Named {
    Fresh(Place),
    Alias(usize),
    /// A field of the leaf another reference names.
    Below(usize, u32),
}

#[derive(Clone, Debug)]
enum Stmt {
    Rebind(usize, Named),
    /// A write through a reference, by its number in source order.
    Write(usize, usize),
    If(Vec<Stmt>, Vec<Stmt>),
    Loop(usize, Vec<Stmt>),
}

#[derive(Debug)]
struct Program {
    start: Vec<Place>,
    body: Vec<Stmt>,
    writes: usize,
}

struct Maker {
    random: Lcg,
    writes: usize,
    loops: usize,
}

impl Maker {
    fn place(&mut self, leaf: bool) -> Place {
        let root = self.random.below(ROOTS.len());
        let mut steps = if root == 2 {
            vec![Step::Element(Some(self.random.below(3) as u64))]
        } else {
            vec![self.field(), self.field()]
        };
        if !leaf {
            steps.push(self.field());
        }
        (root, steps)
    }

    fn field(&mut self) -> Step {
        Step::Field(u32::from(self.random.below(2) == 0))
    }

    fn rebind(&mut self) -> Stmt {
        let holder = self.random.below(HOLDERS.len());
        let leaf = holder >= FIELDS;
        let named = match self.random.below(5) {
            0 | 1 => Named::Fresh(self.place(leaf)),
            2 if !leaf => Named::Below(
                FIELDS + self.random.below(2),
                u32::from(self.random.below(2) == 0),
            ),
            _ if leaf => Named::Alias(2 * FIELDS + 1 - holder),
            _ => Named::Alias((holder + 1 + self.random.below(FIELDS - 1)) % FIELDS),
        };
        Stmt::Rebind(holder, named)
    }

    fn write(&mut self) -> Stmt {
        self.writes += 1;
        Stmt::Write(self.random.below(FIELDS), self.writes - 1)
    }

    /// Statements inside `loops` loops and `depth` blocks.
    fn block(&mut self, depth: usize, loops: usize) -> Vec<Stmt> {
        (0..2 + self.random.below(3))
            .map(|_| match self.random.below(8) {
                0 | 1 if depth < 3 && loops < 3 => {
                    let own = self.loops;
                    self.loops += 1;
                    Stmt::Loop(own, self.block(depth + 1, loops + 1))
                }
                2 | 3 if depth < 3 => {
                    Stmt::If(self.block(depth + 1, loops), self.block(depth + 1, loops))
                }
                4 => self.write(),
                _ => self.rebind(),
            })
            .collect()
    }
}

/// A choice before a loop, whatever stands around it, so that headers are
/// entered on several shapes often.
fn program(seed: u64) -> Program {
    let mut maker = Maker {
        random: Lcg(seed.wrapping_mul(7919).wrapping_add(1750)),
        writes: 0,
        loops: 0,
    };
    maker.random.below(2);
    let start = (0..HOLDERS.len())
        .map(|holder| maker.place(holder >= FIELDS))
        .collect();
    let mut body = vec![Stmt::If(
        vec![maker.rebind(), maker.rebind()],
        vec![maker.rebind()],
    )];
    maker.loops = 1;
    let mut inside = maker.block(1, 1);
    inside.push(maker.write());
    inside.push(maker.rebind());
    body.push(Stmt::Loop(0, inside));
    body.extend(maker.block(1, 0));
    body.push(maker.write());
    Program {
        start,
        body,
        writes: maker.writes,
    }
}

/// How a write through a reference is written.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Form {
    /// `set p^ = ...`, which replaces a box.
    Direct,
    /// Through an alias made for this write, whose binding tells the write
    /// apart from the others.
    Aliased,
}

fn spelled((root, steps): &Place) -> String {
    let mut text = format!("{}^", ROOTS[*root]);
    for step in steps {
        match step {
            Step::Field(field) => write!(text, ".{}", if *field == 0 { "a" } else { "b" }),
            Step::Element(Some(at)) => write!(text, "[{at}_u64]"),
            Step::Element(None) | Step::Tail => unreachable!("a written place"),
        }
        .expect("a string");
    }
    text
}

fn render(
    statements: &[Stmt],
    form: Form,
    depth: usize,
    conditions: &mut usize,
    text: &mut String,
) {
    let pad = "  ".repeat(depth);
    for statement in statements {
        match statement {
            Stmt::Rebind(holder, named) => {
                let named = match named {
                    Named::Fresh(place) => format!("&{}", spelled(place)),
                    Named::Alias(other) => HOLDERS[*other].to_owned(),
                    Named::Below(other, field) => format!(
                        "&{}^.{}",
                        HOLDERS[*other],
                        if *field == 0 { "a" } else { "b" }
                    ),
                };
                writeln!(text, "{pad}set {} = {named};", HOLDERS[*holder])
            }
            Stmt::Write(holder, _) if form == Form::Direct => {
                writeln!(
                    text,
                    "{pad}set {}^ = box_new::<u64>(value: 5_u64);",
                    HOLDERS[*holder]
                )
            }
            Stmt::Write(holder, number) => {
                writeln!(
                    text,
                    "{pad}let w{number} = {};\n{pad}set w{number}^ = 5_u64;",
                    HOLDERS[*holder]
                )
            }
            Stmt::If(then, other) => {
                *conditions += 1;
                writeln!(text, "{pad}if pick{conditions} {{").expect("a string");
                render(then, form, depth + 1, conditions, text);
                writeln!(text, "{pad}}} else {{").expect("a string");
                render(other, form, depth + 1, conditions, text);
                writeln!(text, "{pad}}}")
            }
            Stmt::Loop(own, body) => {
                writeln!(text, "{pad}for (turn{own} in 0_u64..n) {{").expect("a string");
                render(body, form, depth + 1, conditions, text);
                writeln!(text, "{pad}}}")
            }
        }
        .expect("a string");
    }
}

/// The function `name` of `program`. With a `kept` place, a reference below
/// the box there is formed first and read last.
fn function(name: &str, program: &Program, form: Form, kept: Option<&Place>) -> String {
    let (mut body, mut conditions) = (String::new(), 0);
    render(&program.body, form, 1, &mut conditions, &mut body);
    // Each choice is a parameter of its own, so none decides another.
    let picks = (1..=conditions)
        .map(|pick| format!(", pick{pick}: Bool"))
        .collect::<String>();
    let mut text = format!(
        "fn {name}(n: u64, l: &Top, m: &Top, xs: &Array<Leaf, 4>{picks}) -> result: u64 writes(l), writes(m), writes(xs) {{\n"
    );
    for (holder, place) in HOLDERS.iter().zip(&program.start) {
        writeln!(text, "  let {holder} = &{};", spelled(place)).expect("a string");
    }
    if let Some(kept) = kept {
        writeln!(text, "  let kept = &{}.inner;", spelled(kept)).expect("a string");
    }
    text.push_str(&body);
    text.push_str(if kept.is_some() {
        "  let seen = kept^;\n"
    } else {
        "  let seen = 0_u64;\n"
    });
    // The row names whole roots, so each is written.
    for place in ["l^.a.a.a", "m^.a.a.a", "xs^[0_u64].a"] {
        let value = if form == Form::Direct {
            "box_new::<u64>(value: 5_u64)"
        } else {
            "5_u64"
        };
        writeln!(text, "  set {place} = {value};").expect("a string");
    }
    text.push_str("  return seen;\n}\n\n");
    text
}

fn types(field: &str) -> String {
    format!(
        "struct Leaf {{\n  a: {field};\n  b: {field};\n}}\n\nstruct Mid {{\n  a: Leaf;\n  b: Leaf;\n}}\n\nstruct Top {{\n  a: Mid;\n  b: Mid;\n}}\n\n"
    )
}

/// Runs statements, each branch and count drawn, and notes what writes reach.
fn run(
    statements: &[Stmt],
    random: &mut Lcg,
    names: &mut [Place],
    reached: &mut BTreeSet<(usize, Place)>,
) {
    for statement in statements {
        match statement {
            Stmt::Rebind(holder, named) => {
                names[*holder] = match named {
                    Named::Fresh(place) => place.clone(),
                    Named::Alias(other) => names[*other].clone(),
                    Named::Below(other, field) => below(&names[*other], *field),
                };
            }
            Stmt::Write(holder, number) => {
                reached.insert((*number, names[*holder].clone()));
            }
            Stmt::If(then, other) => {
                let taken = if random.below(2) == 0 { then } else { other };
                run(taken, random, names, reached);
            }
            Stmt::Loop(_, body) => {
                for _ in 0..random.below(4) {
                    run(body, random, names, reached);
                }
            }
        }
    }
}

fn below((root, steps): &Place, field: u32) -> Place {
    let mut steps = steps.clone();
    steps.push(Step::Field(field));
    (*root, steps)
}

/// The places each reference may name.
type Names = Vec<BTreeSet<Place>>;

/// What REF-1 makes of `places` at a header: one place for each root.
fn described(places: &BTreeSet<Place>) -> BTreeSet<Place> {
    let mut roots: BTreeMap<usize, Vec<Vec<Step>>> = BTreeMap::new();
    for (root, steps) in places {
        let kinds = steps.iter().map(|step| step.kind()).collect();
        roots.entry(*root).or_default().push(kinds);
    }
    roots
        .into_iter()
        .map(|(root, paths)| {
            let first = &paths[0];
            if paths
                .iter()
                .all(|path| path == first && !path.contains(&Step::Tail))
            {
                return (root, first.clone());
            }
            let mut shared = first
                .iter()
                .enumerate()
                .take_while(|(at, step)| {
                    **step != Step::Tail && paths.iter().all(|path| path.get(*at) == Some(*step))
                })
                .map(|(_, step)| *step)
                .collect::<Vec<_>>();
            shared.push(Step::Tail);
            (root, shared)
        })
        .collect()
}

/// What a header that describes a root by each location on its own, and not by
/// one [REF-1], makes of `given` where `entering` enters: a root keeps every shape that enters while no other joins them.
fn described_apart(entering: &BTreeSet<Place>, given: &BTreeSet<Place>) -> BTreeSet<Place> {
    let shapes = |places: &BTreeSet<Place>, root: usize| {
        let of_root = places.iter().filter(|(at, _)| *at == root);
        let shapes = of_root.map(|(at, steps)| {
            (
                *at,
                steps.iter().map(|step| step.kind()).collect::<Vec<_>>(),
            )
        });
        shapes.collect::<BTreeSet<_>>()
    };
    let mut made = BTreeSet::new();
    for place in described(given) {
        let kept = shapes(entering, place.0);
        if kept == shapes(given, place.0)
            && kept.iter().all(|(_, steps)| !steps.contains(&Step::Tail))
        {
            made.extend(kept);
        } else {
            made.insert(place);
        }
    }
    made
}

fn rebound(statements: &[Stmt], found: &mut BTreeSet<usize>) {
    for statement in statements {
        match statement {
            Stmt::Rebind(holder, _) => {
                found.insert(*holder);
            }
            Stmt::Write(..) => {}
            Stmt::If(then, other) => {
                rebound(then, found);
                rebound(other, found);
            }
            Stmt::Loop(_, body) => rebound(body, found),
        }
    }
}

/// What REF-1 says each write may reach.
#[derive(Default)]
struct Rule {
    /// Describe each location at a header on its own, more precisely than REF-1 says.
    apart: bool,
    writes: BTreeMap<usize, BTreeSet<Place>>,
    /// Headers with a root that several shapes enter.
    parted: BTreeSet<usize>,
}

impl Rule {
    fn read(&mut self, statements: &[Stmt], names: &mut Names, settled: bool) {
        for statement in statements {
            match statement {
                Stmt::Rebind(holder, named) => {
                    names[*holder] = match named {
                        Named::Fresh(place) => BTreeSet::from([place.clone()]),
                        Named::Alias(other) => names[*other].clone(),
                        Named::Below(other, field) => names[*other]
                            .iter()
                            .map(|place| below(place, *field))
                            .collect(),
                    };
                }
                Stmt::Write(holder, number) => {
                    if settled {
                        self.writes.insert(*number, names[*holder].clone());
                    }
                }
                Stmt::If(then, other) => {
                    let mut second = names.clone();
                    self.read(then, names, settled);
                    self.read(other, &mut second, settled);
                    for (one, other) in names.iter_mut().zip(second) {
                        one.extend(other);
                    }
                }
                Stmt::Loop(own, body) => {
                    let mut carried = BTreeSet::new();
                    rebound(body, &mut carried);
                    let entering = names.clone();
                    let apart = self.apart;
                    let at_header = |given: &Names, holder: usize| {
                        if apart {
                            described_apart(&entering[holder], &given[holder])
                        } else {
                            described(&given[holder])
                        }
                    };
                    let mut given = entering.clone();
                    loop {
                        for holder in &carried {
                            names[*holder] = at_header(&given, *holder);
                        }
                        let mut after = names.clone();
                        self.read(body, &mut after, false);
                        let mut grown = given.clone();
                        for holder in &carried {
                            grown[*holder].extend(after[*holder].iter().cloned());
                        }
                        if carried
                            .iter()
                            .all(|holder| at_header(&grown, *holder) == names[*holder])
                        {
                            break;
                        }
                        given = grown;
                    }
                    if settled {
                        let parts = |holder: &usize| {
                            let kinds = entering[*holder].iter().map(|(root, steps)| {
                                (
                                    *root,
                                    steps.iter().map(|step| step.kind()).collect::<Vec<_>>(),
                                )
                            });
                            let shapes = kinds.collect::<BTreeSet<_>>();
                            shapes
                                .iter()
                                .map(|(root, _)| *root)
                                .collect::<BTreeSet<_>>()
                                .len()
                                < shapes.len()
                        };
                        if carried.iter().any(parts) {
                            self.parted.insert(*own);
                        }
                        self.read(body, &mut names.clone(), true);
                    }
                }
            }
        }
    }

    fn of(program: &Program, apart: bool) -> Self {
        let mut rule = Self {
            apart,
            ..Self::default()
        };
        let mut names = program
            .start
            .iter()
            .map(|place| BTreeSet::from([place.clone()]))
            .collect();
        rule.read(&program.body, &mut names, true);
        rule
    }
}

/// Whether `place` may be the one at the listed steps `named`: unknown steps
/// reach every place at or below the ones before them [OWN-7].
fn may_be((root, named): &Place, place: &Place) -> bool {
    let known = named.iter().position(|step| *step == Step::Tail);
    let reach = known.unwrap_or(named.len());
    *root == place.0
        && place.1.len() >= reach
        && (known.is_some() || place.1.len() == reach)
        && named[..reach]
            .iter()
            .zip(&place.1)
            .all(|(named, step)| match (named, step) {
                (Step::Element(Some(one)), Step::Element(Some(other))) => one == other,
                (Step::Element(_), Step::Element(_)) => true,
                (named, step) => named == step,
            })
}

/// What random runs of `program` reach.
fn reached(program: &Program, seed: u64) -> BTreeSet<(usize, Place)> {
    let mut random = Lcg(seed);
    let mut reached = BTreeSet::new();
    for _ in 0..60 {
        run(
            &program.body,
            &mut random,
            &mut program.start.clone(),
            &mut reached,
        );
    }
    reached
}

/// The writes of a function whose writes are [`Form::Aliased`], in source order, each with the
/// places the checker gives it.
fn checked_writes(kept: &KeptForm) -> Vec<BTreeSet<Place>> {
    let body = kept.function.body.as_ref().expect("a body");
    let last_reference = body[..HOLDERS.len()]
        .iter()
        .map(|statement| match statement {
            CheckedStatement::Let { binding, .. } => binding.0,
            other => panic!("a reference is formed: {other:?}"),
        })
        .max()
        .expect("references");
    let roots = ROOTS.map(|name| {
        let parameter = kept
            .function
            .parameters
            .iter()
            .find(|parameter| parameter.name == name);
        IrRootKey::Storage(CheckedPlaceRoot::Binding(
            parameter.expect("a parameter").binding,
        ))
    });
    let mut state = kept.state().expect("the state forms");
    let mut found = BTreeMap::new();
    for (block, body) in kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Write { place, .. }) = instruction
            else {
                continue;
            };
            let written = &kept.form.analysis.places[place.index()];
            let IrRootKey::Holder(BindingId(binding)) =
                kept.form.analysis.roots[written.base.index()].key
            else {
                continue;
            };
            if binding <= last_reference || written.steps.first() != Some(&IrStep::Referent) {
                continue;
            }
            let point = Point {
                block: IrBlockId(u32::try_from(block).expect("a block")),
                index,
            };
            let places = state
                .place_paths(point, *place)
                .expect("the places resolve")
                .expect("the places are known");
            let places = places
                .into_iter()
                .map(|(root, path)| {
                    let key = kept.form.analysis.roots[root.index()].key;
                    let root = roots
                        .iter()
                        .position(|root| *root == key)
                        .expect("a parameter's storage");
                    let steps = path.into_iter().map(|step| match step {
                        StateStep::Field(field) => Step::Field(field),
                        StateStep::Index(at) => Step::Element(match state.constant_value(at) {
                            Some(CheckedValue::Integer { bits, .. }) => Some(bits),
                            _ => None,
                        }),
                        StateStep::Tail(_) => Step::Tail,
                        other => panic!("no such step is written: {other:?}"),
                    });
                    (root, steps.collect())
                })
                .collect();
            assert!(
                found.insert(binding, places).is_none(),
                "one write through each alias"
            );
        }
    }
    assert_eq!(state.validate(), Ok(()));
    found.into_values().collect()
}

/// [REF-1] in the checker each write names the places the specification's rule gives it, by their
/// step kinds, and no run reaches another.
#[test]
fn each_write_of_random_loops_names_the_places_the_specifications_rule_gives() {
    let (mut compared, mut parted, mut covers) = (0, 0, 0);
    for batch in 0..8_u64 {
        let programs = (0..8).map(|at| program(8 * batch + at)).collect::<Vec<_>>();
        let names = (0..programs.len())
            .map(|at| format!("f{at}"))
            .collect::<Vec<_>>();
        let functions = names
            .iter()
            .zip(&programs)
            .map(|(name, program)| function(name, program, Form::Aliased, None));
        let source = format!("{}{}{MAIN}", types("u64"), functions.collect::<String>());
        let recording = Recording::keeping(&names.iter().map(String::as_str).collect::<Vec<_>>());
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(outcome, SemanticOutcome::Complete(_)),
                "{source}\n{outcome:?}"
            );
        });
        let (_, forms) = recording.finish();
        for (at, program) in programs.iter().enumerate() {
            let text = || function(&names[at], program, Form::Aliased, None);
            let form = forms
                .iter()
                .find(|form| form.function.name == names[at])
                .expect("the function is kept");
            let found = checked_writes(form);
            assert_eq!(found.len(), program.writes, "{}", text());
            let rule = Rule::of(program, false);
            parted += rule.parted.len();
            let kinds = |places: &BTreeSet<Place>| {
                let kinds = places.iter().map(|(root, steps)| {
                    (
                        *root,
                        steps.iter().map(|step| step.kind()).collect::<Vec<_>>(),
                    )
                });
                kinds.collect::<BTreeSet<_>>()
            };
            for (number, places) in found.iter().enumerate() {
                assert_eq!(
                    kinds(places),
                    kinds(&rule.writes[&number]),
                    "write {number} of\n{}",
                    text()
                );
                covers += usize::from(places.iter().any(|(_, steps)| steps.contains(&Step::Tail)));
                compared += 1;
            }
            for (number, place) in reached(program, batch) {
                assert!(
                    found[number].iter().any(|named| may_be(named, &place)),
                    "a run's write {number} reaches {place:?}, not one of {:?}:\n{}",
                    found[number],
                    text()
                );
            }
        }
    }
    eprintln!(
        "{compared} writes, {covers} through a cover, {parted} headers entered on several shapes of a root"
    );
    assert!(
        compared >= 100 && covers >= 20 && parted >= 15,
        "{compared}, {covers}, {parted}"
    );
}

/// `statements` with each write a rebinding of its reference to where that
/// started.
fn without_writes(statements: &[Stmt], start: &[Place]) -> Vec<Stmt> {
    statements
        .iter()
        .map(|statement| match statement {
            Stmt::Write(holder, _) => Stmt::Rebind(*holder, Named::Fresh(start[*holder].clone())),
            Stmt::If(then, other) => {
                Stmt::If(without_writes(then, start), without_writes(other, start))
            }
            Stmt::Loop(own, body) => Stmt::Loop(*own, without_writes(body, start)),
            Stmt::Rebind(..) => statement.clone(),
        })
        .collect()
}

/// [REF-1, REF-2] the structural checker refuses the read of a reference kept across random loops
/// exactly where a write may, by the rule, replace the box it names a part of, and accepts no
/// program some run of which replaces that box. In half the programs the one write stands last. In
/// the others a write in a loop may also end one of the rebound references, which is then what is
/// refused.
///
/// As many programs are checked of each kind: a run replaces the box, only
/// the rule says a write may, none may, and the rule says so only because a
/// header takes one place for the several a root is entered on.
#[test]
fn a_reference_kept_across_random_loops_ends_where_the_specifications_rule_says() {
    const EACH: usize = 12;
    let judged = |source: &str| {
        with_semantics(source.as_bytes(), |outcome| match &outcome {
            SemanticOutcome::Complete(_) => None,
            SemanticOutcome::SourceIssue { issue, .. } => {
                assert_eq!(issue.rule(), SemanticRule::Ref2, "{source}\n{outcome:?}");
                let SemanticIssueKind::InvalidReferenceUse { binder, .. } = issue.kind() else {
                    panic!("{source}\n{outcome:?}");
                };
                Some(binder.clone())
            }
            _ => panic!("{source}\n{outcome:?}"),
        })
    };
    let (mut refused, mut accepted, mut others) = (0, 0, 0);
    let mut kinds = [0; 4];
    for seed in 0..20_000_u64 {
        if kinds == [EACH; 4] {
            break;
        }
        let mut program = program(10_000 + seed);
        let written_last = seed % 2 == 0;
        if written_last {
            let last = program.body.pop().expect("a write");
            program.body = without_writes(&program.body, &program.start);
            program.body.push(last);
        }
        let mut maker = Maker {
            random: Lcg(seed),
            writes: 0,
            loops: 0,
        };
        maker.random.below(2);
        let kept = maker.place(false);
        let ends = |apart| {
            Rule::of(&program, apart)
                .writes
                .values()
                .flatten()
                .any(|named| may_be(named, &kept))
        };
        let ends_kept = ends(false);
        let kind = if ends_kept && written_last && !ends(true) {
            3
        } else if reached(&program, seed)
            .iter()
            .any(|(_, place)| *place == kept)
        {
            assert!(
                ends_kept,
                "the rule misses a run's write: {program:?}, {kept:?}"
            );
            0
        } else if ends_kept {
            1
        } else {
            2
        };
        if kinds[kind] == EACH {
            continue;
        }
        kinds[kind] += 1;
        let source = format!(
            "{}{}{MAIN}",
            types("Box<u64>"),
            function("f", &program, Form::Direct, Some(&kept))
        );
        match judged(&source).as_deref() {
            None => {
                assert!(
                    !ends_kept,
                    "accepted, though a write may end `kept`:\n{source}"
                );
                accepted += 1;
            }
            Some("kept") => {
                assert!(
                    ends_kept,
                    "refused, though no write may end `kept`:\n{source}"
                );
                refused += 1;
            }
            Some(other) => {
                assert!(!written_last, "nothing ends {other}:\n{source}");
                others += 1;
            }
        }
    }
    eprintln!("{refused} refused, {accepted} accepted, {others} where another reference ends");
    assert_eq!(kinds, [EACH; 4]);
    assert!(
        refused >= EACH && accepted >= EACH / 2,
        "{refused}, {accepted}"
    );
}

/// [REF-1, PRE-1, REF-2] the key sets a rebound reference follows have a
/// description for each root of their own, and an inner header takes the one
/// an outer iteration brings. `shared_references` holds the cover of two
/// entering key sets of one root; these are the roots kept apart and the
/// nested loop.
#[test]
fn key_sets_are_followed_by_root_and_through_an_inner_loop() {
    let two_roots = "keys: &Keys, more: &Keys, pick: Bool) -> result: u64 reads(m), reads(keys.a), reads(more.b), writes(keys.c) {\n  let chosen = &m^[keys^.a];\n  if pick {\n    set chosen = &m^[more^.b];\n  }\n  for (i in 0_u64..2_u64) {\n    set chosen = &m^[keys^.a];\n  }\n";
    let nested = |added: &str| {
        format!(
            "keys: &Keys) -> result: u64 reads(m), reads(keys.a), reads(keys.b), writes(keys.c) {{\n  let chosen = &m^[keys^.a];\n  let next = &m^[keys^.a];\n  let other = &m^[keys^.b];\n  for (i in 0_u64..2_u64) {{\n    set chosen = next;\n    for (j in 0_u64..2_u64) {{\n      set chosen = &m^[keys^.a];\n    }}\n    set next = &m^[keys^.{added}];\n  }}\n"
        )
    };
    for (body, ends) in [
        (two_roots.to_owned(), false),
        (nested("c"), true),
        (nested("a"), false),
    ] {
        let source = format!(
            "const names: Array<u8, 2> =[97_u8, 98_u8];\n\nstruct Keys {{\n  a: KeySet;\n  b: KeySet;\n  c: KeySet;\n}}\n\nfn count(m: &ConcurrentHashMap<u8>, {body}  key_set_insert(keys: &keys^.c, key: &names[0_u64..1_u64]);\n  return chosen^.len;\n}}\n\n{MAIN}"
        );
        with_semantics(source.as_bytes(), |outcome| match &outcome {
            SemanticOutcome::Complete(_) => assert!(!ends, "{source}"),
            SemanticOutcome::SourceIssue { issue, .. } => {
                assert!(ends, "{source}\n{outcome:?}");
                assert_eq!(issue.rule(), SemanticRule::Ref2, "{source}\n{outcome:?}");
            }
            _ => panic!("{source}\n{outcome:?}"),
        });
    }
}
