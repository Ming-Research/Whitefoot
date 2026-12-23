//! The repairs of a contract the new checker finds contradictory at its
//! declaration [CALL-6], pinned with the program each one produces under the
//! draft's rules [`crate::RuleSet::Draft`].

use super::RepairPair;

pub(super) const DRAFT_CONTRADICTORY_CONTRACTS: &[RepairPair] = &[
    // One route's bounds and a requirement.
    RepairPair {
        name: "draft-contradictory-route.wf",
        rejected: br#"fn reserve(size: u64) -> given: Result<u64, u64> pure contract {
  requires 5_u64 <= size;
  ensures when Ok(value: v): size <= v;
  ensures when Ok(value: v): v <= 3_u64;
} {
  return Ok<u64, u64>(value: size);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "CALL-6",
        sentences: &[
            "]: ContradictoryPublishedRelations\n",
            "\n  relations: [\"ensures when Ok(value: v): size <= v;\", \"ensures when Ok(value: v): v <= 3_u64;\"]\n  route: Ok\n",
            "\n  mechanical_fix: weaken or remove a postcondition, so that the listed ones can hold together where every requirement does; a type's invariant holds of every value of the type\n",
        ],
        repaired: &[
            // One weakened.
            br#"fn reserve(size: u64) -> given: Result<u64, u64> pure contract {
  requires 5_u64 <= size;
  ensures when Ok(value: v): size <= v;
  ensures when Ok(value: v): v <= size;
} {
  return Ok<u64, u64>(value: size);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // One removed.
            br#"fn reserve(size: u64) -> given: Result<u64, u64> pure contract {
  requires 5_u64 <= size;
  ensures when Ok(value: v): size <= v;
} {
  return Ok<u64, u64>(value: size);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // A postcondition and the invariant of the result's type.
    RepairPair {
        name: "draft-contradictory-type-invariant.wf",
        rejected: br#"struct Span {
  start: u64;
  end: u64;
  invariant ordered(span): span.start <= span.end;
}

fn empty(at: u64) -> made: Span pure contract {
  ensures made.end < made.start;
} {
  let made = Span(start: at, end: at);
  return made;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "CALL-6",
        sentences: &[
            "]: ContradictoryPublishedRelations\n",
            "\n  relations: [\"ensures made.end < made.start;\", \"invariant ordered of Span: span.start <= span.end\"]\n",
            "\n  mechanical_fix: weaken or remove a postcondition, so that the listed ones can hold together where every requirement does; a type's invariant holds of every value of the type\n",
        ],
        repaired: &[br#"struct Span {
  start: u64;
  end: u64;
  invariant ordered(span): span.start <= span.end;
}

fn empty(at: u64) -> made: Span pure contract {
  ensures made.end <= made.start;
} {
  let made = Span(start: at, end: at);
  return made;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
