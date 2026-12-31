//! [REF-1, PAR-1, PAR-2] what the read of a ring element's formation meets. The reference for each
//! verdict is the specification's own sentence: a formation reads the place it names, so it
//! overlaps exactly what a direct read of that place overlaps.

use super::{after_loop, concrete, grants, kind, only_loop, report};

/// A function over two rings, whose body starts with a write of a third
/// element so that its row is exhibited, and holds `first` before `second`.
fn beside(name: &str, first: &str, second: &str) -> String {
    format!(
        "\nfn {name}(r: &Ring<u64, 8>) -> result: unit writes(r) contract {{\n  requires 3_u64 <= r^.len;\n  requires r^.len < r^.cap;\n}} {{\n  set r^[2_u64] = 3_u64;\n  {first}\n  {second}\n  return unit;\n}}\n"
    )
}

/// Every operation on a ring beside a formation of its first element, and
/// beside a direct read of it, in both orders.
#[test]
fn a_formation_overlaps_what_a_read_of_the_element_overlaps() {
    let operations = [
        (
            "place_front",
            "place_front(window: r, value: 1_u64);",
            false,
        ),
        ("take_front", "let taken = take_front(window: r);", false),
        ("place_back", "place_back(window: r, value: 1_u64);", true),
        ("take_back", "let taken = take_back(window: r);", false),
        ("same", "set r^[0_u64] = 7_u64;", false),
        ("sibling", "set r^[1_u64] = 7_u64;", true),
        ("head", "let word = r^.head;", true),
        ("length", "let word = r^.len;", true),
        ("read", "let word = r^[0_u64];", true),
    ];
    let accesses = [
        ("form", "let e = &r^[0_u64];", "let e ="),
        ("direct", "let v = r^[0_u64];", "let v ="),
    ];
    let mut source = String::new();
    for (operation, text, _) in operations {
        for (access, formed, _) in accesses {
            source += &beside(&format!("{operation}_{access}"), text, formed);
            source += &beside(&format!("{access}_{operation}"), formed, text);
        }
    }
    let functions = concrete(source.trim_start());
    let mut wrong = Vec::new();
    for (operation, text, granted) in operations {
        let text = text.trim_end_matches(';');
        for (access, _, formed) in accesses {
            for (name, first, second) in [
                (format!("{operation}_{access}"), text, formed),
                (format!("{access}_{operation}"), formed, text),
            ] {
                if grants(&functions, &name, first, second) != granted {
                    wrong.push(format!("{name}: {}", report(&functions, &name)));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [REF-1, OWN-7] a formation through a chosen ring reads the element of each
/// ring it may name; one in a branch, as an argument, in a boxed ring, in a
/// ring below another reference or below a segment reads it as well, and one
/// of a range reads that range alone.
#[test]
fn a_formation_reads_each_place_it_may_name_wherever_it_is_written() {
    let held = "struct Held {\n  ring: Ring<u64, 4>;\n}\n\nfn ignore(value: &u64) -> result: unit pure {\n  return unit;\n}\n";
    let rings = |name: &str, body: &str| {
        format!(
            "\nfn {name}(r: &Ring<u64, 4>, other: &Ring<u64, 4>, third: &Ring<u64, 4>, flag: Bool) -> result: unit writes(r), writes(other), writes(third) contract {{\n  requires 0_u64 < r^.len;\n  requires r^.len < r^.cap;\n  requires 0_u64 < other^.len;\n  requires other^.len < other^.cap;\n  requires 0_u64 < third^.len;\n  requires third^.len < third^.cap;\n}} {{\n  set r^[0_u64] = 3_u64;\n  set other^[0_u64] = 3_u64;\n  set third^[0_u64] = 3_u64;\n{body}  return unit;\n}}\n"
        )
    };
    let chosen = |turned: &str| {
        format!(
            "  let p = r;\n  if flag {{\n    set p = other;\n  }}\n  let e = &p^[0_u64];\n  place_front(window: {turned}, value: 1_u64);\n"
        )
    };
    let front = |window: &str| format!("  place_front(window: {window}, value: 1_u64);\n");
    let branch = "  if flag {\n    let e = &r^[0_u64];\n  }\n";
    let argument = "  ignore(value: &r^[0_u64]);\n";
    let boxed = "\nfn boxed(b: &Box<Ring<u64>>) -> result: unit writes(b) contract {\n  requires 0_u64 < b^.inner.len;\n  requires b^.inner.len < b^.inner.cap;\n} {\n  let e = &b^.inner[0_u64];\n  place_front(window: &b^.inner, value: 1_u64);\n  return unit;\n}\n";
    let local = "\nfn local() -> result: unit pure {\n  let ring = ring_new::<u64, 4>();\n  place_back(window: &ring, value: 1_u64);\n  let e = &ring[0_u64];\n  place_front(window: &ring, value: 2_u64);\n  return unit;\n}\n";
    let below = "\nfn below(s: &Slots<Held, 4>) -> result: unit writes(s) contract {\n  requires 0_u64 < s^.len;\n  requires 0_u64 < s^[0_u64].ring.len;\n  requires s^[0_u64].ring.len < s^[0_u64].ring.cap;\n} {\n  let ring = &s^[0_u64].ring;\n  let e = &ring^[0_u64];\n  place_front(window: ring, value: 1_u64);\n  return unit;\n}\n";
    let segment = "\nfn segment(s: &Box<Segments<Held>>) -> result: unit writes(s) contract {\n  requires 0_u64 < s^.inner.len;\n  requires 0_u64 < s^.inner[0_u64].len;\n  requires 0_u64 < s^.inner[0_u64][0_u64].ring.len;\n  requires s^.inner[0_u64][0_u64].ring.len < s^.inner[0_u64][0_u64].ring.cap;\n} {\n  let e = &s^.inner[0_u64][0_u64].ring[0_u64];\n  place_front(window: &s^.inner[0_u64][0_u64].ring, value: 1_u64);\n  return unit;\n}\n";
    let range = "\nfn range(cells: &Ring<Array<u64, 4>, 4>) -> result: unit writes(cells) contract {\n  requires 0_u64 < cells^.len;\n} {\n  let e = &cells^[0_u64][0_u64..2_u64];\n  set cells^[0_u64][2_u64] = 1_u64;\n  return unit;\n}\n";
    let cases = [
        (
            "chosen_first",
            rings("chosen_first", &chosen("r")),
            "let e",
            "place_front",
            false,
        ),
        (
            "chosen_second",
            rings("chosen_second", &chosen("other")),
            "let e",
            "place_front",
            false,
        ),
        (
            "chosen_neither",
            rings("chosen_neither", &chosen("third")),
            "let e",
            "place_front",
            true,
        ),
        (
            "branch_front",
            rings("branch_front", &format!("{branch}{}", front("r"))),
            "if flag",
            "place_front",
            false,
        ),
        (
            "branch_other",
            rings("branch_other", &format!("{branch}{}", front("other"))),
            "if flag",
            "place_front",
            true,
        ),
        (
            "argument_front",
            rings("argument_front", &format!("{argument}{}", front("r"))),
            "ignore",
            "place_front",
            false,
        ),
        (
            "front_argument",
            rings("front_argument", &format!("{}{argument}", front("r"))),
            "place_front",
            "ignore",
            false,
        ),
        (
            "argument_other",
            rings("argument_other", &format!("{argument}{}", front("other"))),
            "ignore",
            "place_front",
            true,
        ),
        ("boxed", boxed.to_owned(), "let e", "place_front", false),
        ("local", local.to_owned(), "let e", "place_front", false),
        ("below", below.to_owned(), "let e", "place_front", false),
        ("segment", segment.to_owned(), "let e", "place_front", false),
        ("range", range.to_owned(), "let e", "set cells", true),
    ];
    let functions = concrete(&format!(
        "{held}{}",
        cases
            .iter()
            .map(|(_, source, ..)| source.as_str())
            .collect::<String>()
    ));
    let wrong = cases
        .iter()
        .filter(|(name, _, first, second, granted)| {
            grants(&functions, name, first, second) != *granted
        })
        .map(|(name, ..)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [PAR-2] an iteration that forms a reference to the element the next one
/// writes reads it, in a ring and not in a `Slots`; one that forms a
/// reference to one fixed element of a ring no iteration writes stays apart.
#[test]
fn iterations_that_form_another_iterations_ring_element_are_not_apart() {
    let next = |name: &str, shape: &str| {
        format!(
            "\nfn {name}(r: &{shape}<u64, 8>) -> result: unit writes(r) contract {{\n  requires 1_u64 <= r^.len;\n}} {{\n  let last = r^.len - 1_u64;\n  for (i in 0_u64..last) {{\n    let next = i + 1_u64;\n    let e = &r^[next];\n    set r^[i] = i;\n  }}\n  return unit;\n}}\n"
        )
    };
    let fixed = "\nfn fixed(r: &Ring<u64, 8>, out: &Ring<u64, 8>, at: u64) -> result: unit reads(r[at]), writes(out) contract {\n  requires at < r^.len;\n} {\n  let count = out^.len;\n  for (i in 0_u64..count) {\n    let e = &r^[at];\n    let v = e^;\n    set out^[i] = v;\n  }\n  return unit;\n}\n";
    let functions = concrete(
        format!(
            "{}{}{fixed}",
            next("next_in_ring", "Ring"),
            next("next_in_slots", "Slots")
        )
        .trim_start(),
    );
    for (name, granted) in [
        ("next_in_ring", false),
        ("next_in_slots", true),
        ("fixed", true),
    ] {
        assert_eq!(
            kind(&only_loop(&functions, name).verdict) == "granted",
            granted,
            "{}",
            report(&functions, name)
        );
    }
}

/// [PAR-1] a loop that only forms references to a ring's elements reads them,
/// so it keeps its order with a turn of that ring and not of another.
#[test]
fn a_loop_of_formations_keeps_its_order_with_a_turn_of_the_ring() {
    let turned = |name: &str, window: &str| {
        format!(
            "\nfn {name}(r: &Ring<u64, 4>, other: &Ring<u64, 4>) -> result: unit reads(r), writes(other) contract {{\n  requires r^.len < r^.cap;\n  requires other^.len < other^.cap;\n}} {{\n  let count = r^.len;\n  for (k in 0_u64..count) {{\n    let e = &r^[k];\n    let v = e^;\n  }}\n  place_front(window: {window}, value: 1_u64);\n  return unit;\n}}\n"
        )
    };
    let own = turned("own", "r")
        .replace("reads(r), writes(other)", "writes(r)")
        .replace("  requires other^.len < other^.cap;\n", "");
    let formed_alone = own
        .replace("fn own", "fn formed_alone")
        .replace("    let v = e^;\n", "");
    let functions =
        concrete(format!("{own}{formed_alone}{}", turned("another", "other")).trim_start());
    for (name, granted) in [("own", false), ("formed_alone", false), ("another", true)] {
        assert_eq!(
            after_loop(&functions, name, "place_front") == "granted",
            granted,
            "{}",
            report(&functions, name)
        );
    }
}
