//! [REF-1, PAR-1] the checker's permission of forming a reference to an element of a ring: which
//! slot the element is in depends on the ring's `head`, so the formation reads the element and
//! cannot change order with a statement that turns the ring.

use super::{MAIN, concrete, concrete_of, grants, judged, kind, only_loop, report};

const ITEM: &str = "struct Item {\n  a: u64;\n  b: u64;\n}\n";

/// A function over a ring of items with an element and a free slot.
fn over_ring(name: &str, body: &str) -> String {
    format!(
        "\nfn {name}(r: &Ring<Item, 4>, other: &Ring<Item, 4>, s: &Slots<Item, 4>, item: Item) -> result: unit writes(r), writes(other), writes(s) contract {{\n  requires 0_u64 < r^.len;\n  requires r^.len < r^.cap;\n  requires 0_u64 < other^.len;\n  requires 0_u64 < s^.len;\n}} {{\n  set s^[0_u64].b = 3_u64;\n{body}  let left = take_front(window: r);\n  let right = take_front(window: other);\n  return unit;\n}}\n"
    )
}

const FRONT: &str = "  place_front(window: r, value: item);\n";
const FORM: &str = "  let e = &r^[0_u64];\n";

#[test]
fn forming_a_ring_element_reference_keeps_its_order_with_a_turn_of_the_ring() {
    let write = "  set r^[0_u64].a = 2_u64;\n";
    let bodies = [
        (
            "front_then_form",
            format!("{FRONT}{FORM}"),
            "place_front",
            "let e",
            false,
        ),
        (
            "form_then_front",
            format!("{FORM}{FRONT}"),
            "let e",
            "place_front",
            false,
        ),
        (
            "front_then_field",
            format!("{FRONT}  let e = &r^[0_u64].a;\n"),
            "place_front",
            "let e",
            false,
        ),
        (
            "form_then_write",
            format!("{FORM}{write}"),
            "let e",
            "set r^",
            false,
        ),
        (
            "form_then_sibling",
            format!("  let e = &r^[0_u64].b;\n{write}"),
            "let e",
            "set r^",
            true,
        ),
        (
            "front_then_other",
            format!("{FRONT}  let e = &other^[0_u64];\n"),
            "place_front",
            "let e",
            true,
        ),
        (
            "both_formed",
            format!("{FORM}  let f = &r^[0_u64];\n"),
            "let e",
            "let f",
            true,
        ),
        (
            "two_rings",
            format!("{FORM}  let f = &other^[0_u64];\n"),
            "let e",
            "let f",
            true,
        ),
        // The reference `e` already names its slot, so a field of it is
        // found without `head`.
        (
            "projected_then_front",
            format!("{FORM}  let f = &e^.a;\n{FRONT}"),
            "let f",
            "place_front",
            true,
        ),
        (
            "slots_formed",
            "  let e = &s^[0_u64];\n  set s^[0_u64].a = 2_u64;\n".to_owned(),
            "let e",
            "set s^",
            true,
        ),
    ];
    let functions = concrete(&format!(
        "{ITEM}{}",
        bodies
            .iter()
            .map(|(name, body, ..)| over_ring(name, body))
            .collect::<String>()
    ));
    let wrong = bodies
        .iter()
        .filter(|(name, _, first, second, granted)| {
            grants(&functions, name, first, second) != *granted
        })
        .map(|(name, ..)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [REF-1, REF-4] forming a range, a segment, `all` or an element of a segment
/// below a ring's element reads the place too, so a write inside it keeps its
/// order. In a `Slots` such a formation reads at most a length, which the
/// write leaves.
#[test]
fn a_run_formed_below_a_ring_element_keeps_its_order_with_a_write_inside_it() {
    let held = "struct Held {\n  cells: Array<u64, 2>;\n  runs: Box<Segments<u64>>;\n}\n";
    let formed = [
        ("range", "cells[0_u64..1_u64]", "cells[0_u64]"),
        ("segment", "runs.inner[0_u64]", "runs.inner[0_u64][0_u64]"),
        ("all", "runs.inner.all", "runs.inner[0_u64][0_u64]"),
        (
            "cell",
            "runs.inner[0_u64][0_u64]",
            "runs.inner[0_u64][0_u64]",
        ),
    ];
    let cases = [("Ring", false), ("Slots", true)]
        .into_iter()
        .flat_map(|(shape, granted)| {
            formed.map(|(name, place, written)| {
                (
                    format!("{name}_in_{}", shape.to_lowercase()),
                    shape,
                    place,
                    written,
                    granted,
                )
            })
        })
        .collect::<Vec<_>>();
    let source = cases
        .iter()
        .map(|(name, shape, place, written, _)| {
            format!("\nfn {name}(r: &{shape}<Held, 4>) -> result: unit writes(r) contract {{\n  requires 0_u64 < r^.len;\n  requires 0_u64 < r^[0_u64].runs.inner.len;\n  requires 0_u64 < r^[0_u64].runs.inner[0_u64].len;\n}} {{\n  let e = &r^[0_u64].{place};\n  set r^[0_u64].{written} = 2_u64;\n  return unit;\n}}\n")
        })
        .collect::<String>();
    let functions = concrete(&format!("{held}{source}"));
    let wrong = cases
        .iter()
        .filter(|(name, .., granted)| grants(&functions, name, "let e", "set r^") != *granted)
        .map(|(name, ..)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [EFF-2, EFF-5] a call of a function that only forms the reference reads the element through the
/// row the specification makes that function declare.
#[test]
fn a_call_that_forms_a_ring_element_reference_keeps_its_order_too() {
    let forms = "\nfn forms(r: &Ring<Item, 4>, i: u64) -> result: unit reads(r[i]) contract {\n  requires i < r^.len;\n} {\n  let e = &r^[i];\n  return unit;\n}\n";
    let call = "  forms(r: r, i: 0_u64);\n";
    let source = format!(
        "{ITEM}{forms}{}{}{}{MAIN}",
        over_ring("front_then_call", &format!("{FRONT}{call}")),
        over_ring("call_then_front", &format!("{call}{FRONT}")),
        over_ring(
            "call_beside_other",
            &format!("{FRONT}  forms(r: other, i: 0_u64);\n")
        ),
    );
    let (outcome, groups) = judged(&source);
    assert_eq!(outcome, "accepted", "the fixture is accepted");
    let functions = concrete_of(groups);
    for (name, first, second, granted) in [
        ("front_then_call", "place_front", "forms", false),
        ("call_then_front", "forms", "place_front", false),
        ("call_beside_other", "place_front", "forms", true),
    ] {
        assert_eq!(
            grants(&functions, name, first, second),
            granted,
            "{}",
            report(&functions, name)
        );
    }
}

/// [PAR-2] iteration i forms a reference to element i alone.
#[test]
fn a_loop_writing_its_own_ring_element_through_a_reference_keeps_its_permission() {
    let functions = concrete(
        "fn each(r: &Ring<u64, 4>) -> result: unit writes(r) {\n  let count = r^.len;\n  for (i in 0_u64..count) {\n    let e = &r^[i];\n    set e^ = i;\n  }\n  return unit;\n}\n",
    );
    assert_eq!(
        kind(&only_loop(&functions, "each").verdict),
        "granted",
        "{}",
        report(&functions, "each")
    );
}

/// [PAR-4, PAR-2] the read that forming a reference to a ring's element makes
/// reaches no accumulating write, so iterations that may name one element
/// overlap; a direct accumulation, and one through a reference into a window
/// or an array whose slots depend on no `head`, still accumulate.
#[test]
fn accumulating_through_a_ring_element_reference_loses_the_permission() {
    let referred = "let cell = &hist^[at];\n      set cell^ = cell^ +wrap 1_u64;";
    let cases = [
        ("ring_referred", "Ring<u64, 4>", referred, false),
        (
            "ring_argument",
            "Ring<u64, 4>",
            "bump(value: &hist^[at]);",
            false,
        ),
        (
            "ring_direct",
            "Ring<u64, 4>",
            "set hist^[at] = hist^[at] +wrap 1_u64;",
            true,
        ),
        ("slots_referred", "Slots<u64, 4>", referred, true),
        (
            "slots_argument",
            "Slots<u64, 4>",
            "bump(value: &hist^[at]);",
            true,
        ),
        ("array_referred", "Array<u64, 4>", referred, true),
    ];
    let loops = cases
        .iter()
        .map(|(name, shape, body, _)| {
            format!("\nfn {name}(hist: &{shape}, keys: &[u64]) -> result: unit reads(keys), writes(hist) {{\n  let count = keys^.len;\n  for (k in 0_u64..count) {{\n    let at = keys^[k];\n    if at < hist^.len {{\n      {body}\n    }}\n  }}\n  return unit;\n}}\n")
        })
        .collect::<String>();
    let bump = "fn bump(value: &u64) -> result: unit writes(value) {\n  set value^ = value^ +wrap 1_u64;\n  return unit;\n}\n";
    let functions = concrete(&format!("{bump}{loops}"));
    let wrong = cases
        .iter()
        .filter(|(name, .., granted)| {
            (kind(&only_loop(&functions, name).verdict) == "granted") != *granted
        })
        .map(|(name, ..)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
