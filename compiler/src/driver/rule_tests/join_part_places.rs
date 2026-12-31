//! [STATE-4] which integers and measures of a joined value's type are among
//! the first 512, which a join bounds: each program has one goal over the
//! integer or length at the place its declarations give it, counted by hand
//! from STATE-4's order. At place 512, the last one bounded, the goal is
//! proved; one integer more before it, and the join gives it no bound.

use std::fmt::Write as _;

use super::{MAIN, assert_accepted, rejected};

/// What the rejection of a goal on a part with no bound says [DIAG-1].
const REPAIR: &str = "on its own before the branches join";

/// Struct declarations whose last, `Block`, has `count` integers and nothing
/// else that a join bounds.
fn block(count: usize) -> String {
    let mut text = "struct Levela {\n  left: u64;\n  right: u64;\n}\n\n".to_owned();
    for (below, level) in ('a'..='h').zip('b'..='i') {
        let _ = write!(
            text,
            "struct Level{level} {{\n  left: Level{below};\n  right: Level{below};\n}}\n\n"
        );
    }
    text.push_str("struct Block {\n");
    if count % 2 == 1 {
        text.push_str("  one: u64;\n");
    }
    for (bit, level) in (1..).zip('a'..='i') {
        if (count >> bit) & 1 == 1 {
            let _ = writeln!(text, "  part{level}: Level{level};");
        }
    }
    text.push_str("}\n\n");
    text
}

/// `program` with 512 - `counted` integers before what it declares after its
/// `Block`, which are `counted` with the one its goal is on, is accepted; with
/// one more it is refused by `rule` at `at`, and told that `part` has no bound.
fn last_bounded(counted: usize, program: &str, rule: &str, at: &str, part: &str) {
    let source = |before: usize| format!("{}{program}{MAIN}", block(before));
    assert_accepted(&source(512 - counted));
    let past = source(513 - counted);
    let (failure, cited) = rejected(&past);
    assert_eq!((failure.rule_id(), cited), (Some(rule), at), "{failure}");
    let text = failure.to_string();
    assert!(text.contains(&format!("{part}{REPAIR}")), "{text}");
}

/// A `Wide` of a `Block`, `fields` and `last`, whose `last` each branch sets to
/// at most 7 and whose square reads the joined value's interval alone: a product
/// with a literal is a relation [OP-17], which each branch's value proves.
fn product_of_last(counted: usize, declarations: &str, fields: &str, taken: &str) {
    let program = format!(
        "{declarations}struct Wide {{
  block: Block;
{fields}  last: u64;
}}

fn scaled(flag: Bool, given: Wide) -> result: u64 pure {{
  let value = {taken};
  if flag {{
    set value.last = 3_u64;
  }} else {{
    set value.last = 7_u64;
  }}
  let product = value.last * value.last;
  return product;
}}
"
    );
    last_bounded(
        counted,
        &program,
        "OP-17",
        "value.last * value.last",
        "`value.last` ",
    );
}

/// [STATE-4] a payload's integers count in each variant, though a value holds
/// one variant: `kind` has three.
#[test]
fn the_payload_integers_of_every_variant_are_counted() {
    product_of_last(
        4,
        "enum Kind {\n  First(one: u64);\n  Second(two: u64, three: u64);\n  Neither();\n}\n\n",
        "  kind: Kind;\n",
        "given",
    );
}

/// [STATE-4] a part's path enters one payload, so of `outer`'s integers only
/// `beside` is counted, and not the one in the payload below its payload.
#[test]
fn an_integer_below_a_second_payload_is_not_counted() {
    product_of_last(
        2,
        "enum Slot {\n  Found(index: u64);\n  Absent();\n}\n\nenum Outer {\n  Some(inner: Slot, beside: u64);\n  Neither();\n}\n\n",
        "  outer: Outer;\n",
        "given",
    );
}

/// [STATE-4, TYPE-12] a `Box`'s content has its two integers, an `Array` of a
/// constant length its `len`, and a `Slots` of a constant capacity its `len`
/// and `cap`; the elements, a truth value and a float count for none.
#[test]
fn box_contents_and_constant_measures_are_counted_and_elements_are_not() {
    product_of_last(
        6,
        "struct Size {\n  width: u64;\n  height: u64;\n}\n\n",
        "  size: Box<Size>;\n  digits: Array<u64, 4>;\n  open: Slots<u64, 4>;\n  truth: Bool;\n  ratio: f64;\n",
        "move given",
    );
}

/// [STATE-4] a chain holds itself below its own payload, where no further
/// payload is entered, so it has one integer.
#[test]
fn a_type_inside_its_own_payload_is_counted_once() {
    product_of_last(
        2,
        "enum Chain {\n  End();\n  Link(value: u64, next: Box<Chain>);\n}\n\n",
        "  chain: Chain;\n",
        "move given",
    );
}

/// [STATE-4, CALL-6] the integers before `last` are in its own payload.
#[test]
fn a_payload_s_integer_is_bounded_up_to_the_last_place() {
    last_bounded(
        1,
        "struct Wide {
  block: Block;
  last: u64;
}

enum Held {
  Found(value: Wide);
  Absent();
}

fn make(block: Block, last: u64) -> result: Held pure contract {
  requires last <= 7_u64;
  ensures when Found(value: wide): wide.last <= 7_u64;
} {
  let wide = Wide(block: block, last: last);
  return Held::Found(value: wide);
}

fn scaled(flag: Bool, block: Block) -> result: u64 pure {
  let selected = if flag {
    give make(block: block, last: 1_u64);
  } else {
    give make(block: block, last: 2_u64);
  }
  match selected {
    Found(value: wide) => {
      let product = wide.last * wide.last;
      return product;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
",
        "OP-17",
        "wide.last * wide.last",
        "`wide.last` ",
    );
}

/// [STATE-4, MSR-1] a boxed array's length comes after the fields before it,
/// and has its bound over two joins up to the last place.
#[test]
fn a_length_is_bounded_up_to_the_last_place() {
    last_bounded(
        1,
        "struct Items {
  block: Block;
  values: Box<Array<u32>>;
}

fn make(block: Block, count: u64) -> result: Items pure contract {
  requires count <= 7_u64;
  ensures result.values.inner.len <= 7_u64;
} {
  let values = box_array_filled::<u32>(count: count, value: 0_u32);
  return Items(block: block, values: move values);
}

fn probe(flag: Bool, other: Bool, block: Block) -> result: Items pure contract {
  ensures result.values.inner.len <= 7_u64;
} {
  let selected = if other {
    let inner = if flag {
      give make(block: block, count: 1_u64);
    } else {
      give make(block: block, count: 2_u64);
    }
    give move inner;
  } else {
    let inner = if flag {
      give make(block: block, count: 3_u64);
    } else {
      give make(block: block, count: 4_u64);
    }
    give move inner;
  }
  return move selected;
}
",
        "REL-6",
        "return move selected;",
        "",
    );
}

/// [STATE-4, REF-1] the referent of a reference parameter is a joined value
/// too, and its integers have their places in its type.
#[test]
fn a_referent_s_integer_is_bounded_up_to_the_last_place() {
    last_bounded(
        1,
        "struct Wide {
  block: Block;
  last: u64;
}

fn scaled(wide: &Wide, flag: Bool) -> result: u64 writes(wide) {
  if flag {
    set wide^.last = 3_u64;
  } else {
    set wide^.last = 7_u64;
  }
  let product = wide^.last * wide^.last;
  return product;
}
",
        "OP-17",
        "wide^.last * wide^.last",
        "`wide^.last` ",
    );
}

/// [STATE-4] `lower <= upper` is a pair form of both, so it is recorded only
/// where both are among the first 512.
#[test]
fn two_integers_stay_ordered_up_to_the_last_place() {
    last_bounded(
        2,
        "struct Ends {
  block: Block;
  lower: u64;
  upper: u64;
}

fn make(block: Block, lower: u64, upper: u64) -> result: Ends pure contract {
  requires lower <= upper;
  ensures result.lower <= result.upper;
} {
  return Ends(block: block, lower: lower, upper: upper);
}

fn probe(flag: Bool, other: Bool, block: Block) -> result: Ends pure contract {
  ensures result.lower <= result.upper;
} {
  let selected = if other {
    let inner = if flag {
      give make(block: block, lower: 1_u64, upper: 2_u64);
    } else {
      give make(block: block, lower: 3_u64, upper: 4_u64);
    }
    give inner;
  } else {
    let inner = if flag {
      give make(block: block, lower: 5_u64, upper: 6_u64);
    } else {
      give make(block: block, lower: 7_u64, upper: 8_u64);
    }
    give inner;
  }
  return selected;
}
",
        "REL-6",
        "return selected;",
        "",
    );
}

/// [STATE-4, DER-1] the ceiling takes away a join's bounds and not its cases:
/// after one join each case gives `last`, however many integers come before
/// it.
#[test]
fn one_join_s_cases_prove_an_integer_past_the_last_place() {
    let source = format!(
        "{}struct Wide {{
  block: Block;
  last: u64;
}}

fn taken(flag: Bool, given: Wide) -> result: u64 pure contract {{
  ensures result <= 7_u64;
}} {{
  let value = given;
  if flag {{
    set value.last = 3_u64;
  }} else {{
    set value.last = 7_u64;
  }}
  return value.last;
}}
{MAIN}",
        block(600)
    );
    assert_accepted(&source);
}
