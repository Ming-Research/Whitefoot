//! [TYPE-2] condition 4 through the front end: which
//! field a self-containing type is refused at, the cycle the report names,
//! and the types that reach themselves only below a handle. The ledger pins
//! one place for each basic shape, passes a stop as unsupported and does not
//! read the payload. Expected answers are read off TYPE-2, OWN-15 and the
//! Parts and Layout ceiling cells of TYPE-12.

use super::{MAIN, assert_accepted, rejected};
use crate::source::SourceRole;
use crate::{CompilerLimits, SourceInput, check_module_program, form_module_graph};

/// A program's items, the field refused and the cycle from its declarer on.
type Shape = (&'static str, &'static str, &'static str);

/// Every shape of `shapes` that is not refused by TYPE-2 at its field with
/// its cycle, so that one wrong shape does not hide the next.
fn wrong(shapes: &[Shape]) -> Vec<String> {
    let mut wrong = Vec::new();
    for (items, field, cycle) in shapes {
        let source = format!("{items}{MAIN}");
        let failure = match super::judge(&source) {
            Ok(()) => {
                wrong.push(format!("{items}\n  accepted, want TYPE-2 at `{field}`"));
                continue;
            }
            Err(failure) => failure,
        };
        let at = failure
            .source_coordinate()
            .map(|_| &source[super::span(&failure)]);
        let named = failure
            .to_string()
            .contains(&format!("\n  cycle: [{cycle}]\n"));
        if failure.rule_id() != Some("TYPE-2") || at != Some(*field) || !named {
            wrong.push(format!(
                "{items}\n  want TYPE-2 at `{field}`, cycle [{cycle}]; got at {at:?}: {failure}"
            ));
        }
    }
    wrong
}

fn assert_refused(shapes: &[Shape]) {
    let wrong = wrong(shapes);
    assert!(
        wrong.is_empty(),
        "{} of {} shapes:\n{}",
        wrong.len(),
        shapes.len(),
        wrong.join("\n")
    );
}

/// The first field in source order that lies on the cycle and names a
/// nominal of it: not one off the cycle that names a type on it, and not one
/// whose written type names only a type parameter.
#[test]
fn the_field_refused_is_the_first_on_the_cycle_that_names_a_nominal_of_it() {
    assert_refused(&[
        (
            "struct Out {\n  inner: S;\n}\n\nstruct S {\n  next: S;\n}\n",
            "next: S;",
            "\"S\"",
        ),
        (
            "struct Tag {\n  v: u8;\n}\n\nstruct S {\n  tag: Tag;\n  next: S;\n}\n",
            "next: S;",
            "\"S\"",
        ),
        (
            "struct C {\n  a: A;\n}\n\nstruct A {\n  b: B;\n}\n\nstruct B {\n  c: C;\n}\n",
            "a: A;",
            "\"C\", \"A\", \"B\"",
        ),
        (
            "struct P<T: drop> {\n  x: T;\n}\n\nstruct W<T: drop> {\n  p: P<T>;\n}\n\nstruct S {\n  w: W<S>;\n}\n",
            "p: P<T>;",
            "\"W<S>\", \"P<S>\", \"S\"",
        ),
        (
            "struct Two<A: drop, B: drop> {\n  a: A;\n  b: B;\n}\n\nstruct S {\n  t: Two<u8, S>;\n}\n",
            "t: Two<u8, S>;",
            "\"S\", \"Two<u8, S>\"",
        ),
        (
            "enum E {\n  Leaf(value: u64);\n  Node(weight: u8, next: S);\n}\n\nstruct S {\n  e: E;\n}\n",
            "next: S",
            "\"E\", \"S\"",
        ),
    ]);
}

/// The prelude's enums and each inline container carry the cycle, at every
/// constant capacity.
#[test]
fn prelude_enums_and_inline_containers_carry_the_cycle() {
    assert_refused(&[
        (
            "struct S {\n  n: Option<S>;\n}\n",
            "n: Option<S>;",
            "\"S\", \"Option<S>\"",
        ),
        (
            "struct S {\n  n: Result<u8, S>;\n}\n",
            "n: Result<u8, S>;",
            "\"S\", \"Result<u8, S>\"",
        ),
        (
            "struct S {\n  n: Array<S, 2>;\n}\n",
            "n: Array<S, 2>;",
            "\"S\"",
        ),
        (
            "struct S {\n  n: Slots<S, 2>;\n}\n",
            "n: Slots<S, 2>;",
            "\"S\"",
        ),
        (
            "struct S {\n  n: Ring<S, 2>;\n}\n",
            "n: Ring<S, 2>;",
            "\"S\"",
        ),
        (
            "struct S {\n  n: Slots<S, 0>;\n}\n",
            "n: Slots<S, 0>;",
            "\"S\"",
        ),
        (
            "struct S {\n  n: Array<Option<Array<S, 0>>, 3>;\n}\n",
            "n: Array<Option<Array<S, 0>>, 3>;",
            "\"S\", \"Option<Array<S, 0>>\"",
        ),
    ]);
}

/// A generic nominal that no source instantiates holds itself at each of its
/// instances.
#[test]
fn a_generic_nominal_that_holds_itself_is_refused_uninstantiated() {
    assert_refused(&[
        (
            "struct G<T: drop> {\n  v: T;\n  n: G<T>;\n}\n",
            "n: G<T>;",
            "\"G<T>\"",
        ),
        (
            "struct G<T: drop> {\n  v: T;\n  n: G<u8>;\n}\n",
            "n: G<u8>;",
            "\"G<u8>\"",
        ),
    ]);
}

/// A declaration written before the cycle, which holds it through a `Box`, is
/// off the cycle and does not keep the report from its field.
#[test]
fn a_cycle_that_an_earlier_declaration_boxes_is_refused_at_its_own_field() {
    assert_refused(&[
        (
            "struct Outer {\n  b: Box<Bad>;\n}\n\nstruct Bad {\n  next: Bad;\n}\n",
            "next: Bad;",
            "\"Bad\"",
        ),
        (
            "enum Outer {\n  Held(b: Box<Bad>);\n}\n\nstruct Bad {\n  next: Bad;\n}\n",
            "next: Bad;",
            "\"Bad\"",
        ),
        (
            "struct Outer {\n  v: u8;\n  b: Option<Box<L>>;\n}\n\nstruct L {\n  r: R;\n}\n\nstruct R {\n  l: L;\n}\n",
            "r: R;",
            "\"L\", \"R\"",
        ),
        (
            "struct S {\n  up: Box<S>;\n  next: S;\n}\n",
            "next: S;",
            "\"S\"",
        ),
        // `A`, still being formed when the cycle is met, is a part of `B`.
        (
            "struct A {\n  up: Box<B>;\n}\n\nstruct B {\n  a: A;\n  next: B;\n}\n",
            "next: B;",
            "\"B\"",
        ),
        (
            "struct Outer<T: drop> {\n  v: T;\n  b: Box<G<T>>;\n}\n\nstruct G<T: drop> {\n  v: T;\n  next: G<T>;\n}\n\nstruct Use {\n  o: Outer<u8>;\n}\n",
            "next: G<T>;",
            "\"G<u8>\"",
        ),
    ]);
}

/// [TYPE-12] Below a `Box`, a shared or a frozen handle, whose Layout ceiling
/// cell is a pair, and at a parameter no field holds, a type is no part of
/// its own layout.
#[test]
fn a_type_that_reaches_itself_below_a_handle_is_accepted() {
    for items in [
        "struct L<T: drop> {\n  v: T;\n  rest: Option<Box<L<T>>>;\n}\n\nstruct S {\n  l: L<u8>;\n}\n",
        "struct N {\n  next: Option<Shared<N>>;\n}\n",
        "struct N {\n  next: Option<Frozen<N>>;\n}\n",
        "struct N {\n  v: u8;\n  kids: Box<Slots<N>>;\n}\n",
        "struct N {\n  v: u8;\n  kids: Box<Segments<N>>;\n}\n",
        "struct Phantom<T: drop> {\n  n: u8;\n}\n\nstruct S {\n  p: Phantom<S>;\n}\n",
    ] {
        assert_accepted(&format!("{items}{MAIN}"));
    }
}

/// [MOD-2, MOD-8] The first field of the cycle in source order is another
/// module's, `value` of `pkg::a::Wrap`, and only pkg's record closes the
/// cycle. `proof/Fixtures/LayoutCycles.lean` gives this place for the same
/// two modules.
#[test]
fn a_cycle_through_another_module_is_refused_at_that_module_s_field() {
    let limits = CompilerLimits::default();
    let graph = form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg::a: [];\npkg: [pkg::a, std::process];\n\nentry main = pkg::main;\n",
        ),
        limits,
    )
    .expect("the graph forms");
    let module = |name: &str| graph.module_named(name).expect("a registered module");
    let (wrap, root) = (module("pkg::a"), module("pkg"));
    let program = |held: &str| {
        let main = format!("struct Node {{\n  weight: u64;\n  next: {held};\n}}\n{MAIN}");
        let inputs = [
            SourceInput::new(
                "a/module.wfm",
                b"public struct Wrap<T: drop> {\n  public label: u8;\n  public value: Option<T>;\n}\n",
            )
            .in_module(wrap, SourceRole::Interface),
            SourceInput::new(
                "module.wfm",
                b"public fn main() -> status: std::process::ExitStatus pure doc \"Runs nothing.\";\n",
            )
            .in_module(root, SourceRole::Interface),
            SourceInput::new("main.wf", main.as_bytes()).in_module(root, SourceRole::Implementation),
        ];
        check_module_program(&graph, &inputs, limits)
    };
    program("pkg::a::Wrap<Box<Node>>").expect("a `Box` breaks the cycle");
    let failure = program("pkg::a::Wrap<Node>").expect_err("a type that holds itself is refused");
    assert_eq!(failure.rule_id(), Some("TYPE-2"), "{failure}");
    let at = failure.location().expect("a rejection has a location");
    assert_eq!((at.path(), at.line()), ("a/module.wfm", 3), "{failure}");
}

/// [DIAG-5] The printed repair, carried out at a cycle written after the
/// `Box` that holds it, is accepted.
#[test]
fn boxing_the_refused_field_repairs_a_cycle_an_earlier_declaration_boxes() {
    let source =
        format!("struct Outer {{\n  b: Box<Bad>;\n}}\n\nstruct Bad {{\n  next: Bad;\n}}\n{MAIN}");
    let (failure, at) = rejected(&source);
    assert!(
        failure
            .to_string()
            .contains("write its type as `next: Box<Bad>`"),
        "{failure}"
    );
    assert_accepted(&source.replace(at, "next: Box<Bad>;"));
}
