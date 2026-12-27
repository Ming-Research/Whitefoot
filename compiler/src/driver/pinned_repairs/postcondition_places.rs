//! [STATE-1, REL-3] the repairs of a subscript in a place a postcondition
//! forms at its selected returns, pinned with the programs they produce. The
//! pair form and the harness that compiles every pair are
//! `driver::pinned_repairs`'s; the family lives apart only to keep each file
//! readable.

use super::RepairPair;

pub(super) const POSTCONDITION_PLACES: &[RepairPair] = &[
    RepairPair {
        // A postcondition forms its places at every return that selects it,
        // in the state that return leaves with: a requirement establishes
        // the bound at all of them, and a guard establishes it at the returns
        // it encloses, which here are all the routed clause selects. The
        // repair names the selecting return the subscript failed at.
        name: "bounds-of-a-place-a-postcondition-forms.wf",
        rejected: br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> reads(rows) contract {
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return None<u64>();
  }
  return Some<u64>(value: 0_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before `return Some<u64>(value: 0_u64);` and before every other exit that this postcondition covers\n",
        ],
        repaired: &[
            br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> reads(rows) contract {
  requires i < rows^.len;
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return None<u64>();
  }
  return Some<u64>(value: 0_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> reads(rows) contract {
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return None<u64>();
  }
  if i < rows^.len {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // A definition that only a postcondition reaches is formed at that
        // postcondition's selected returns, not at body entry, so its repair
        // is the postcondition's and names the selecting return; before, it
        // was the requirement repair, which offered no return to guard. The
        // clause is unrouted and so selects every return, so only the
        // requirement is carried out here; the guard alternative is the
        // first pair's.
        name: "bounds-of-a-definition-only-a-postcondition-reaches.wf",
        rejected: br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 reads(rows) contract {
  define w = rows^[i].len;
  ensures r <= w;
} {
  let z = rows^[0_u64].len;
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before `return 0_u64;` and before every other exit that this postcondition covers\n",
        ],
        repaired: &[br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 reads(rows) contract {
  define w = rows^[i].len;
  requires i < rows^.len;
  ensures r <= w;
} {
  let z = rows^[0_u64].len;
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // The place `entry(rows)^[i]` reads the base at function entry, so its
        // subscript is refuted against the entry length although the append
        // makes the element exist at the return; the residual spells the entry
        // image and the repair names which value is meant.
        name: "bounds-of-an-entry-image-place-refuted.wf",
        rejected: br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i == rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `entry(rows)^[i]`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `i < entry(rows)^.len` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i < rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // A test of the length after the append is no evidence for the entry
        // image's length: the repair asks for the bound at entry, which a
        // requirement gives, or a test made before the body changes it.
        name: "bounds-of-an-entry-image-place-unproved.wf",
        rejected: br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  if i < rows^.len {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before the body changes a value it reads, on the way to `return 0_u64;` and to every other exit that this postcondition covers: the postcondition reads the values at function entry, and a test after the change reads the later ones\n",
        ],
        repaired: &[
            br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i < rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  if i < rows^.len {
    let fresh = slots_new::<u8, 8>();
    place_back(window: rows, value: move fresh);
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The place reads `i` at function entry; once the body rebinds `i` the
        // clause is unavailable at the return whatever bounds it, so the repair
        // gives the new value its own name besides bounding the entry value.
        name: "bounds-of-a-place-below-a-rebound-offset.wf",
        rejected: br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: u64 pure contract {
  ensures r <= rows^[i].len;
} {
  set i = j;
  if i < 4_u64 {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before the body changes a value it reads, on the way to `return 0_u64;` and to every other exit that this postcondition covers: the postcondition reads the values at function entry, and a test after the change reads the later ones\n",
        ],
        repaired: &[br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: u64 pure contract {
  requires i < rows^.len;
  ensures r <= rows^[i].len;
} {
  let k = j;
  if k < 4_u64 {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // A range parameter the row only reads denotes the range it received,
        // so a test of the range it is rebound to is no evidence: the repair
        // asks for the bound on the entry length, which a requirement or a test
        // made before the rebinding gives.
        name: "bounds-of-a-range-place-after-rebinding.wf",
        rejected: br#"fn span(rows: &[Slots<u8, 8>], other: &[Slots<u8, 8>], i: u64) -> r: u64 reads(other.len) contract {
  ensures r <= rows^[i].len;
} {
  set rows = other;
  if i < rows^.len {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before the body changes a value it reads, on the way to `return 0_u64;` and to every other exit that this postcondition covers: the postcondition reads the values at function entry, and a test after the change reads the later ones\n",
        ],
        repaired: &[
            br#"fn span(rows: &[Slots<u8, 8>], other: &[Slots<u8, 8>], i: u64) -> r: u64 reads(other.len) contract {
  requires i < rows^.len;
  ensures r <= rows^[i].len;
} {
  set rows = other;
  if i < rows^.len {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn span(rows: &[Slots<u8, 8>], other: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows.len) contract {
  ensures r <= rows^[i].len;
} {
  if i < rows^.len {
    set rows = other;
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // A page selected in the clause from an entry image is bounded by
        // the page count at entry, so a selector equal to that count is
        // refuted at the return however the body changes the window, and
        // the repair names the return and the value meant.
        name: "bounds-of-a-page-selector-in-an-entry-image-place.wf",
        rejected: br#"fn f(p: &Paged<Slots<u8, 8>>, k: u64, i: u64) -> r: u64 writes(p) contract {
  requires k == p^.pages.len;
  requires p^.len > 0_u64;
  ensures r <= entry(p)^.pages[k][i].len;
} {
  let last = take_back(window: p);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `entry(p)^.pages[k]`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `k < entry(p)^.pages.len` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[br#"fn f(p: &Paged<Slots<u8, 8>>, k: u64, i: u64) -> r: u64 writes(p) contract {
  requires k + 1_u64 == p^.pages.len;
  requires i + 1_u64 == p^.pages[k].len;
  requires p^.len > 0_u64;
  ensures r <= entry(p)^.pages[k][i].len;
} {
  let last = take_back(window: p);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
