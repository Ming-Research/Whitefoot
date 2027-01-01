//! The repairs of an equality of more parts than a problem holds atoms [REL-1, DER-2]: of an
//! obligation beside it, another equality among them, and of one that is itself such an equality,
//! wherever a contract states it (decision `over-ceiling-goal-moves-its-computation-out`).

use super::RepairPair;

/// A program over `Wide`, a struct of 4097 parts, all but one in arrays of 512,
/// each short enough to be listed.
macro_rules! wide {
    ($items:literal) => {
        concat!(
            "struct Wide {\n",
            "  runa: Array<u8, 512>;\n",
            "  runb: Array<u8, 512>;\n",
            "  runc: Array<u8, 512>;\n",
            "  rund: Array<u8, 512>;\n",
            "  rune: Array<u8, 512>;\n",
            "  runf: Array<u8, 512>;\n",
            "  rung: Array<u8, 512>;\n",
            "  runh: Array<u8, 512>;\n",
            "  last: u64;\n}\n\n",
            $items
        )
        .as_bytes()
    };
}

pub(super) const EQUALITIES: &[RepairPair] = &[
    // An obligation the comparison only stands beside: the comparison moves
    // into a function.
    RepairPair {
        name: "equality-beside.wf",
        rejected: wide!(
            r#"fn probe(a: Wide, b: Wide, i: u64) -> r: u64 pure contract {
  requires i <= 10_u64;
} {
  if a == b {
    let next = i + 2_u64;
    return next;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        ),
        rule: "OP-17",
        sentences: &[
            "\n  disposition: OverAtoms\n",
            "\n  mechanical_fix: move the computation whose values reach `i + 2_u64` into a function of its own whose `ensures` gives only what `i +defined 2_u64` reads of its result, and call that function in its place, so that fewer facts reach the goal\n",
        ],
        repaired: &[wide!(
            r#"fn same(a: Wide, b: Wide) -> r: Bool pure {
  return a == b;
}

fn probe(a: Wide, b: Wide, i: u64) -> r: u64 pure contract {
  requires i <= 10_u64;
} {
  if same(a: a, b: b) {
    let next = i + 2_u64;
    return next;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        )],
    },
    // An equality of few parts the comparison only stands beside: it is over
    // no ceiling itself, so the comparison moves as it does for any other goal.
    RepairPair {
        name: "equality-beside-another.wf",
        rejected: wide!(
            r#"struct Pair {
  x: u64;
  y: u64;
}

fn need_pair(p: Pair, q: Pair) -> r: unit pure contract {
  requires p == q;
} {
  return unit;
}

fn probe(a: Wide, b: Wide, p: Pair, q: Pair) -> r: unit pure {
  if a == b {
    if p.x == q.x {
      if p.y == q.y {
        need_pair(p: p, q: q);
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        ),
        rule: "REL-6",
        sentences: &[
            "\n  disposition: OverAtoms\n",
            "\n  mechanical_fix: move the computation whose values reach `need_pair(p: p, q: q)` into a function of its own whose `ensures` gives only what `band(p.x == q.x, p.y == q.y)` reads of its result, and call that function in its place, so that fewer facts reach the goal\n",
        ],
        repaired: &[wide!(
            r#"struct Pair {
  x: u64;
  y: u64;
}

fn need_pair(p: Pair, q: Pair) -> r: unit pure contract {
  requires p == q;
} {
  return unit;
}

fn same(a: Wide, b: Wide) -> r: Bool pure {
  return a == b;
}

fn probe(a: Wide, b: Wide, p: Pair, q: Pair) -> r: unit pure {
  if same(a: a, b: b) {
    if p.x == q.x {
      if p.y == q.y {
        need_pair(p: p, q: q);
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        )],
    },
    // A requirement: one field, or the elements of one array.
    RepairPair {
        name: "equality-required.wf",
        rejected: wide!(
            r#"fn need(a: Wide, b: Wide) -> r: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(a: Wide, b: Wide) -> r: unit pure {
  if a == b {
    need(a: a, b: b);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        ),
        rule: "REL-6",
        sentences: &[
            "\n  disposition: OverAtoms\n",
            "\n  mechanical_fix: in place of `a == b`, state only the equality of each part that is relied on, such as one field of the two values, or a range clause over the elements of an array, and compare only those parts where it is proved, since the equality of the whole values takes every goal it reaches over the ceiling; where a type parameter's function states `a == b`, call one written for this type\n",
        ],
        repaired: &[
            wide!(
                r#"fn need(a: Wide, b: Wide) -> r: unit pure contract {
  requires a.last == b.last;
} {
  return unit;
}

fn probe(a: Wide, b: Wide) -> r: unit pure {
  if a.last == b.last {
    need(a: a, b: b);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
            ),
            wide!(
                r#"fn need(a: Wide, b: Wide) -> r: unit pure contract {
  requires forall same(k in 0_u64..512_u64): a.runa[k] == b.runa[k];
} {
  return unit;
}

fn probe(a: Wide, b: Wide) -> r: unit pure contract {
  requires forall same(k in 0_u64..512_u64): a.runa[k] == b.runa[k];
} {
  need(a: a, b: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
            ),
        ],
    },
    // A requirement over a type parameter: a function for the type.
    RepairPair {
        name: "equality-of-a-type-parameter.wf",
        rejected: wide!(
            r#"fn need<T: copy>(a: T, b: T) -> r: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(a: Wide, b: Wide) -> r: unit pure {
  if a == b {
    need::<Wide>(a: a, b: b);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        ),
        rule: "REL-6",
        sentences: &[
            "\n  disposition: OverAtoms\n",
            "\n  mechanical_fix: in place of `a == b`, state only the equality of each part that is relied on, such as one field of the two values, or a range clause over the elements of an array, and compare only those parts where it is proved, since the equality of the whole values takes every goal it reaches over the ceiling; where a type parameter's function states `a == b`, call one written for this type\n",
        ],
        repaired: &[wide!(
            r#"fn need_wide(a: Wide, b: Wide) -> r: unit pure contract {
  requires a.last == b.last;
} {
  return unit;
}

fn probe(a: Wide, b: Wide) -> r: unit pure {
  if a.last == b.last {
    need_wide(a: a, b: b);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        )],
    },
    // A postcondition: `b == a` is owed, and an equality of two whole values is
    // spelled in one order.
    RepairPair {
        name: "equality-ensured.wf",
        rejected: wide!(
            r#"fn probe(a: Wide, b: Wide) -> r: Wide pure contract {
  ensures r == a;
} {
  if a == b {
    return b;
  }
  return a;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        ),
        rule: "REL-6",
        sentences: &[
            "\n  disposition: OverAtoms\n",
            "\n  mechanical_fix: in place of `a == b`, state only the equality of each part that is relied on, such as one field of the two values, or a range clause over the elements of an array, and compare only those parts where it is proved, since the equality of the whole values takes every goal it reaches over the ceiling; where a type parameter's function states `a == b`, call one written for this type\n",
        ],
        repaired: &[wide!(
            r#"fn probe(a: Wide, b: Wide) -> r: Wide pure contract {
  ensures r.last == a.last;
} {
  if a.last == b.last {
    return b;
  }
  return a;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
        )],
    },
];
