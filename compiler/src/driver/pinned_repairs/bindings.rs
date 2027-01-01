//! The repairs of a function that does not meet the contract of the formal it is supplied for
//! [REL-6], pinned with the program each one produces.

use super::RepairPair;

pub(super) const BINDINGS: &[RepairPair] = &[
    RepairPair {
        name: "binding-invariant.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/rel6-neg-binding-invariant-over-ceiling.wf"
        ),
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  instance: s.x == s.y\n",
            "\n  atom: s.x == s.y\n",
            "\n  disposition: OverAtoms\n",
            "\n  mechanical_fix: split `invariant same(s): s.x == s.y;` (line 16) into smaller invariants on the parts it relates so each can be proved when binding `take_back` to `take`\n",
        ],
        repaired: &[br#"struct Part {
  p0: Array<u64, 500>;
  p1: Array<u64, 500>;
  p2: Array<u64, 500>;
  p3: Array<u64, 500>;
  p4: Array<u64, 500>;
  p5: Array<u64, 500>;
  p6: Array<u64, 500>;
  p7: Array<u64, 500>;
  p8: Array<u64, 500>;
}

struct Span {
  x: Part;
  y: Part;
  invariant same0(s): s.x.p0 == s.y.p0;
  invariant same1(s): s.x.p1 == s.y.p1;
  invariant same2(s): s.x.p2 == s.y.p2;
  invariant same3(s): s.x.p3 == s.y.p3;
  invariant same4(s): s.x.p4 == s.y.p4;
  invariant same5(s): s.x.p5 == s.y.p5;
  invariant same6(s): s.x.p6 == s.y.p6;
  invariant same7(s): s.x.p7 == s.y.p7;
  invariant same8(s): s.x.p8 == s.y.p8;
}

interface Take {
  fn take(window: &Slots<Span, 4>) -> value: Span writes(window) contract {
    requires window^.len > 0_u64;
  };
}

binding Bound : Take {
  take = take_back::<Slots<Span, 4>, Span>;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // A requirement of the supplied function the formal does not give.
    RepairPair {
        name: "binding-requirement.wf",
        rejected: br#"interface Make {
  fn make(n: u64) -> r: u64 pure;
}

fn same(n: u64) -> r: u64 pure contract {
  requires n <= 10_u64;
} {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: n <= 10_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires n <= 10_u64;` to the contract of the formal `make`, which each call through it then establishes; or weaken or remove `requires n <= 10_u64;` (line 6) in the contract of the supplied `same`\n",
        ],
        repaired: &[
            // Required by the formal.
            br#"interface Make {
  fn make(n: u64) -> r: u64 pure contract {
    requires n <= 10_u64;
  };
}

fn same(n: u64) -> r: u64 pure contract {
  requires n <= 10_u64;
} {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Removed.
            br#"interface Make {
  fn make(n: u64) -> r: u64 pure;
}

fn same(n: u64) -> r: u64 pure {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // A postcondition of the formal the supplied function does not give.
    RepairPair {
        name: "binding-postcondition.wf",
        rejected: br#"interface Make {
  fn make(n: u64) -> r: u64 pure contract {
    requires n <= 10_u64;
    ensures r <= 10_u64;
  };
}

fn same(n: u64) -> r: u64 pure contract {
  ensures r >= n;
} {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: r <= 10_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: state in the contract of the supplied `same` a postcondition from which `ensures r <= 10_u64;` (line 4) follows, and make its body establish it; or weaken or remove `ensures r <= 10_u64;` (line 4) in the contract of the formal `make`\n",
        ],
        repaired: &[
            // Promised by the supplied function.
            br#"interface Make {
  fn make(n: u64) -> r: u64 pure contract {
    requires n <= 10_u64;
    ensures r <= 10_u64;
  };
}

fn same(n: u64) -> r: u64 pure contract {
  ensures r >= n;
  ensures r <= n;
} {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Weakened.
            br#"interface Make {
  fn make(n: u64) -> r: u64 pure contract {
    requires n <= 10_u64;
    ensures r >= 0_u64;
  };
}

fn same(n: u64) -> r: u64 pure contract {
  ensures r >= n;
} {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Removed.
            br#"interface Make {
  fn make(n: u64) -> r: u64 pure contract {
    requires n <= 10_u64;
  };
}

fn same(n: u64) -> r: u64 pure contract {
  ensures r >= n;
} {
  return n;
}

binding Bound : Make {
  make = same;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // A read of the formal's postcondition whose bound nothing gives.
    RepairPair {
        name: "binding-read.wf",
        rejected: br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: Option<u64> reads(rows) contract {
    ensures when Some(value: v): v <= rows^[i].len;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: Option<u64> reads(rows.len) contract {
  ensures when Some(value: v): v == 0_u64;
} {
  if i < rows^.len {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: i < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the contract of the formal `find`, where the supplied function leaves both sides as they were; or state in the contract of the supplied `first` a postcondition that gives `i < rows^.len`, and make its body establish it\n",
        ],
        repaired: &[
            // Required by the formal.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: Option<u64> reads(rows) contract {
    requires i < rows^.len;
    ensures when Some(value: v): v <= rows^[i].len;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: Option<u64> reads(rows.len) contract {
  ensures when Some(value: v): v == 0_u64;
} {
  if i < rows^.len {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Given by the supplied function.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: Option<u64> reads(rows) contract {
    ensures when Some(value: v): v <= rows^[i].len;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: Option<u64> reads(rows.len) contract {
  ensures when Some(value: v): v == 0_u64;
  ensures when Some(value: v): i < rows^.len;
} {
  if i < rows^.len {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // The same of a read in a range clause's ranges.
    RepairPair {
        name: "binding-range-read.wf",
        rejected: br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    ensures forall low(k in 0_u64..rows^[i].len): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: i < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the contract of the formal `find`, where the supplied function leaves both sides as they were; or state in the contract of the supplied `first` a postcondition that gives `i < rows^.len`, and make its body establish it\n",
        ],
        repaired: &[
            // Required by the formal.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    requires i < rows^.len;
    ensures forall low(k in 0_u64..rows^[i].len): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Given by the supplied function.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    ensures forall low(k in 0_u64..rows^[i].len): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows.len) contract {
  ensures i < rows^.len;
  ensures r == 0_u64;
} {
  if i < rows^.len {
    return 0_u64;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // One under a variable an earlier range binds.
    RepairPair {
        name: "binding-ranged-read.wf",
        rejected: br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    ensures forall low(j in 0_u64..i, k in 0_u64..rows^[j].len): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: j < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add to the contract of the formal `find` a requirement on the ends of the variable's range from which `j < rows^.len` follows, where the supplied function leaves what it reads as it was; or state such a relation as a postcondition of the supplied `first`, and make its body establish it; or remove the read from the ranges of `ensures forall low(j in 0_u64..i, k in 0_u64..rows^[j].len): r <= k;` (line 3)\n",
        ],
        repaired: &[
            // Required by the formal.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    requires i <= rows^.len;
    ensures forall low(j in 0_u64..i, k in 0_u64..rows^[j].len): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Given by the supplied function.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    ensures forall low(j in 0_u64..i, k in 0_u64..rows^[j].len): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows.len) contract {
  ensures i <= rows^.len;
  ensures r == 0_u64;
} {
  if i <= rows^.len {
    return 0_u64;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Removed.
            br#"interface Find {
  fn find(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract {
    ensures forall low(j in 0_u64..i, k in 0_u64..8_u64): r <= k;
  };
}

fn first(rows: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding Bound : Find {
  find = first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
