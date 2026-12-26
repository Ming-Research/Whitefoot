//! The repairs of the draft's relation formation [REL-5], printed under the
//! draft's rules [`crate::RuleSet::Draft`], pinned with the programs they
//! produce and judged under those rules by the draft run: one pair for each
//! reason a relation is not formed, its rejected source a conformance case
//! the active checker refuses at the same relation where one writes it, or
//! a source of its own where the case also declares a row its body does not
//! need [EFF-2], which the alternatives could not keep. A relation of too many
//! nodes has its pairs in `draft_oversized`. The last pairs are of a
//! range step over a base with no range kind [REF-4] and of a reference or a
//! run a relation reads whole [TYPE-7].

use super::RepairPair;

/// A program whose one requirement compares with the place given, after an
/// operation the active formation refuses before it reads the place.
macro_rules! read_whole {
    ($relation:literal) => {
        concat!(
            "fn probe(xs: &[u64], n: &u64, p: &Paged<u64>, m: u64) -> result: unit pure contract {\n  requires 4_u64 <= xs^.len;\n  requires 0_u64 < p^.pages.len;\n  requires 0_u64 < p^.pages[0_u64].len;\n  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= ",
            $relation,
            ";\n} {\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
        )
        .as_bytes()
    };
}

pub(super) const DRAFT_RELATIONS: &[RepairPair] = &[
    RepairPair {
        name: "draft-pending-spawn-result.wf",
        rejected: super::proof_place_spellings::PENDING.rejected,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: PendingSpawnResult\n",
            "\n  binding: pending\n",
            "\n  mechanical_fix: a proof does not join a spawned call. Use its result in the proof only where executable code has joined it, moving a local invariant immediately before that statement if its other operands are available there\n",
        ],
        repaired: super::proof_place_spellings::PENDING.repaired,
    },
    RepairPair {
        name: "draft-relation-product.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/range1-neg-define-nonlinear-requirement-index.wf"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: Product\n",
            "\n  mechanical_fix: multiply only by a constant expression: write one factor as an integer literal, a named integer const or an integer const generic\n",
        ],
        repaired: &[br#"fn need_small(source: &[u64], i: u64, j: u64) -> result: unit pure contract {
  define next = i * 2_u64;
  requires forall small(k in 0_u64..1_u64): source^[next] <= 7_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-not-a-value.wf",
        rejected: br#"fn twice(value: u64) -> result: u64 pure contract {
  requires value <= 1000_u64;
} {
  let doubled = value * 2_u64;
  return doubled;
}

fn cells_small(cells: &[u64]) -> result: unit pure contract {
  requires forall small(k in 0_u64..cells^.len): cells^[k] < twice(value: k);
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: NotAValue\n",
            "\n  mechanical_fix: replace it with a value a relation reads: a parameter, a binding or a constant, a field, element or measure of one, or a total operation over such values; a relation calls no function and moves or borrows nothing\n",
        ],
        repaired: &[br#"fn twice(value: u64) -> result: u64 pure contract {
  requires value <= 1000_u64;
} {
  let doubled = value * 2_u64;
  return doubled;
}

fn cells_small(cells: &[u64]) -> result: unit pure contract {
  requires forall small(k in 0_u64..cells^.len): cells^[k] < 2_u64 * k;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-not-an-integer.wf",
        rejected: br#"struct Span {
  low: u64;
  high: u64;
}

fn widen(first: Span, second: Span) -> result: unit pure contract {
  requires first < second;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: NotAnInteger\n",
            "\n  mechanical_fix: compare and add integers only: read an integer field, element or measure of the value, or compare two values of one equality type with `==` or `!=`\n",
        ],
        repaired: &[
            br#"struct Span {
  low: u64;
  high: u64;
}

fn widen(first: Span, second: Span) -> result: unit pure contract {
  requires first.high < second.high;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Span {
  low: u64;
  high: u64;
}

fn widen(first: Span, second: Span) -> result: unit pure contract {
  requires first != second;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "draft-relation-bare-truth.wf",
        rejected: br#"fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: BareTruth\n",
            "\n  form: flag\n",
            "\n  mechanical_fix: name the truth value the relation states: write it followed by `is True`, or by `is False` for its negation\n",
        ],
        repaired: &[
            br#"fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag is True;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag is False;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "draft-relation-as-value.wf",
        rejected: br#"fn agree(low: u64, high: u64, flag: Bool) -> result: unit pure contract {
  define below = low < high;
  requires below == flag;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: RelationAsValue\n",
            "\n  form: below == flag\n",
            "\n  mechanical_fix: combine relations with truth rows, each side being a relation such as `flag is True`: write `bnot(bxor(a, b))` for `a == b`, and `bxor(a, b)` for `a != b`\n",
        ],
        repaired: &[br#"fn agree(low: u64, high: u64, flag: Bool) -> result: unit pure contract {
  define below = low < high;
  requires bnot(bxor(below, flag is True));
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-not-a-relation.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/fn8-neg-requires-non-bool-check.wf"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: NotARelation\n",
            "\n  mechanical_fix: state a comparison of the value in its place, such as with `<=` against a bound or with `!=` against zero\n",
        ],
        repaired: &[br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn non_bool(x: i32) -> result: i32 pure contract {
  requires x != 0_i32;
} {
  return x;
}

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-no-such-step.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/range1-neg-index-below-element.wf"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: NoSuchStep\n",
            "\n  mechanical_fix: write only the steps the value's type has: a field it declares, a payload field of one of its variants, a subscript of a value with elements, and a measure its type has as the last step\n",
        ],
        repaired: &[br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn inspect(rows: &[u64]) -> result: unit pure contract {
  requires forall observed(k in 0_u64..rows^.len): rows^[k] == 0_u64;
} {
  return unit;
}

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-unbound-root.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/fn9-neg-range-routed-whole-result.wf"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: UnboundRoot\n",
            "\n  mechanical_fix: read only the roots this place binds: a requirement reads the parameters, named consts, const generics and its block's definitions, a postcondition also the results or its route's field binders, and an invariant the bindings live where it is written\n",
        ],
        repaired: &[br#"fn ramp(n: u64) -> result: Option<Box<Array<u64>>> pure contract {
  ensures when Some(value: cells): forall up(k in 0_u64..cells.inner.len): cells.inner[k] == k;
} {
  let cells = box_array_filled::<u64>(count: n, value: 0_u64);
  for (
    k in 0_u64..n,
    invariant forall built(q in 0_u64..k): cells.inner[q] == q
  ) {
    set cells.inner[k] = k;
  }
  let some = Some<Box<Array<u64>>>(value: move cells);
  return move some;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-no-two-versions.wf",
        rejected: br#"fn append_one(window: &Slots<u64, 1>) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len == 0_u64;
  requires forall kept(k in 0_u64..window^.len): window^[k] unchanged;
} {
  place_back(window: window, value: 7_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 2\n",
            "\n  reason: NoTwoVersions\n",
            "\n  mechanical_fix: write `entry` and `unchanged` only in an `ensures`, over a place below a reference parameter whose effect row writes it\n",
        ],
        repaired: &[br#"fn append_one(window: &Slots<u64, 1>) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len == 0_u64;
  ensures forall kept(k in 0_u64..window^.len): window^[k] unchanged;
} {
  place_back(window: window, value: 7_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-not-a-variant.wf",
        rejected: br#"enum Step {
  Next();
  Stop();
}

fn inspect(steps: &Slots<Step, 4>) -> result: unit pure contract {
  requires forall ends(j in 0_u64..steps^.len): steps^[j] is Halt;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 2\n",
            "\n  reason: NotAVariant\n",
            "\n  mechanical_fix: test with `is` a value whose type has variants, naming a variant its type declares\n",
        ],
        repaired: &[br#"enum Step {
  Next();
  Stop();
}

fn inspect(steps: &Slots<Step, 4>) -> result: unit pure contract {
  requires forall ends(j in 0_u64..steps^.len): steps^[j] is Stop;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-not-an-equality-type.wf",
        rejected: br#"struct Sample {
  index: u64;
  fraction: f64;
}

fn need(first: Sample, second: Sample) -> result: unit pure contract {
  requires first == second;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 2\n",
            "\n  reason: NotAnEqualityType\n",
            "\n  mechanical_fix: compare with `==` or `!=` only two values of one equality type, whose parts are integers and variant tags, and compare an integer field of other values on its own\n",
        ],
        repaired: &[br#"struct Sample {
  index: u64;
  fraction: f64;
}

fn need(first: Sample, second: Sample) -> result: unit pure contract {
  requires first.index == second.index;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-binder-unread.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/type11-neg-no-binder-datum.wf"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 4\n",
            "\n  reason: BinderUnread\n",
            "\n  mechanical_fix: read the invariant's binder in its relation, such as a field of it, or delete an invariant that states nothing about the type's values\n",
        ],
        repaired: &[
            br#"struct Pair {
  first: u64;
  second: u64;
  invariant ordered(pair): pair.first <= pair.second;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Pair {
  first: u64;
  second: u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "draft-relation-many-binders.wf",
        rejected: br#"fn cube(cells: &[u64]) -> result: unit pure contract {
  requires forall all(a in 0_u64..cells^.len, b in 0_u64..cells^.len, c in 0_u64..cells^.len): cells^[a] + cells^[b] >= cells^[c];
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 5\n",
            "\n  reason: ManyBinders\n",
            "\n  mechanical_fix: state the fact over at most two bound variables, or split it into facts over fewer\n",
        ],
        repaired: &[br#"fn cube(cells: &[u64]) -> result: unit pure contract {
  requires forall all(a in 0_u64..cells^.len, c in 0_u64..cells^.len): cells^[a] + cells^[a] >= cells^[c];
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-binder-operand.wf",
        rejected: br#"fn low(cells: &[u64], high: u64) -> result: unit pure contract {
  requires forall fits(k in 0_u64..cells^.len): imin(k, high) <= 4_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: BinderOperand\n",
            "\n  mechanical_fix: apply the operation to an element the range variable selects, such as `v^[k]`, or compare the range variable itself: it has no integer type, so it is no operand of an operation\n",
        ],
        repaired: &[
            br#"fn low(cells: &[u64], high: u64) -> result: unit pure contract {
  requires forall fits(k in 0_u64..cells^.len): imin(cells^[k], high) <= 4_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn low(cells: &[u64], high: u64) -> result: unit pure contract {
  requires forall fits(k in 0_u64..cells^.len) when 4_u64 < high: k <= 4_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "draft-relation-conflicting-variants.wf",
        rejected: br#"enum Instr {
  Jump(t: u64);
  Branch(t: u64, c: u64);
  Halt();
}

fn follow(code: &Box<Slots<Instr>>, pc: u64) -> r: u64 pure contract {
  requires pc < code^.inner.len;
  requires forall order(j in 0_u64..code^.inner.len): code^.inner[j].Jump.t < code^.inner[j].Branch.t;
} {
  return pc;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 5\n",
            "\n  reason: ConflictingVariants\n",
            "\n  mechanical_fix: read one variant of an element in a conclusion with its guards, and state each other variant in a conclusion of its own\n",
        ],
        repaired: &[br#"enum Instr {
  Jump(t: u64);
  Branch(t: u64, c: u64);
  Halt();
}

fn follow(code: &Box<Slots<Instr>>, pc: u64) -> r: u64 pure contract {
  requires pc < code^.inner.len;
  requires forall order(j in 0_u64..code^.inner.len): code^.inner[j].Jump.t < code^.inner.len, code^.inner[j].Branch.t < code^.inner.len;
} {
  return pc;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-syntax-relation-conjunction.wf",
        rejected: br#"fn probe(low: u64, high: u64, open: Bool) -> result: unit pure contract {
  requires low < high && open is True;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-1",
        sentences: &["\n  mechanical_fix: there is no `&&`: over values write `band(a, b)`, whose operands are atoms, so bind a computed one first with `let`; over relations, in a contract, an invariant or a range clause, write `band(a, b)`, whose operands are relations, nested to any depth [OP-17, REL-1, GRAM-9]\n"],
        repaired: &[br#"fn probe(low: u64, high: u64, open: Bool) -> result: unit pure contract {
  requires band(low < high, open is True);
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-syntax-value-conjunction.wf",
        rejected: br#"fn both(a: Bool, b: Bool) -> result: Bool pure {
  return a && b;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "GRAM-5",
        sentences: &["\n  mechanical_fix: there is no `&&`: over values write `band(a, b)`, whose operands are atoms, so bind a computed one first with `let`; over relations, in a contract, an invariant or a range clause, write `band(a, b)`, whose operands are relations, nested to any depth [OP-17, REL-1, GRAM-9]\n"],
        repaired: &[br#"fn both(a: Bool, b: Bool) -> result: Bool pure {
  return band(a, b);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-syntax-relation-disjunction.wf",
        rejected: br#"fn probe(low: u64, high: u64, open: Bool) -> result: unit pure contract {
  requires low < high || open is True;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "FORM-1",
        sentences: &["\n  mechanical_fix: there is no `||`: over values write `bor(a, b)`, whose operands are atoms, so bind a computed one first with `let`; over relations, in a contract, an invariant or a range clause, write `bor(a, b)`, whose operands are relations, nested to any depth [OP-17, REL-1, GRAM-9]\n"],
        repaired: &[br#"fn probe(low: u64, high: u64, open: Bool) -> result: unit pure contract {
  requires bor(low < high, open is True);
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-syntax-value-disjunction.wf",
        rejected: br#"fn both(a: Bool, b: Bool) -> result: Bool pure {
  return a || b;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "FORM-1",
        sentences: &["\n  mechanical_fix: there is no `||`: over values write `bor(a, b)`, whose operands are atoms, so bind a computed one first with `let`; over relations, in a contract, an invariant or a range clause, write `bor(a, b)`, whose operands are relations, nested to any depth [OP-17, REL-1, GRAM-9]\n"],
        repaired: &[br#"fn both(a: Bool, b: Bool) -> result: Bool pure {
  return bor(a, b);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-syntax-definition-operand.wf",
        rejected: br#"fn wide(value: u8, limit: u64) -> result: unit pure contract {
  define wide = cvt::<u32, u64>(cvt::<u8, u32>(value));
  requires wide <= limit;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "GRAM-9",
        sentences: &["\n  mechanical_fix: bind the inner operation with a preceding `define` of this contract block, an affine expression or a call of a total operation, and write its name in the atom position: split `define wide = cvt::<u32, u64>(cvt::<u8, u32>(value));` into `define inner = cvt::<u8, u32>(value); define wide = cvt::<u32, u64>(inner);` [REL-1, GRAM-9]\n"],
        repaired: &[br#"fn wide(value: u8, limit: u64) -> result: unit pure contract {
  define inner = cvt::<u8, u32>(value);
  define wide = cvt::<u32, u64>(inner);
  requires wide <= limit;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-range-step-over-a-struct.wf",
        rejected: br#"struct Row {
  small: u64;
}

fn probe(a: Row) -> result: unit pure contract {
  requires a[0_u64..1_u64].len == 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-4",
        sentences: &[
            "]: RangeStepOverNoRun\n",
            "\n  base: Row\n",
            "\n  mechanical_fix: delete the range step: a relation reads the value itself, or a field, an element or a measure its type has\n",
        ],
        repaired: &[br#"struct Row {
  small: u64;
}

fn probe(a: Row) -> result: unit pure contract {
  requires a.small == 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-range-step-over-an-integer.wf",
        rejected: br#"fn probe(a: u64) -> result: unit pure contract {
  requires a[0_u64..1_u64].len == 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-4",
        sentences: &[
            "]: RangeStepOverNoRun\n",
            "\n  base: u64\n",
            "\n  mechanical_fix: delete the range step: a relation reads the value itself, or a field, an element or a measure its type has\n",
        ],
        repaired: &[br#"fn probe(a: u64) -> result: unit pure contract {
  requires a == 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-relation-reference.wf",
        rejected: read_whole!("n"),
        rule: "TYPE-7",
        sentences: &["]: MissingDereference\n", "\n  mechanical_fix: write `n^`\n"],
        repaired: &[read_whole!("n^")],
    },
    RepairPair {
        name: "draft-relation-length-of-a-reference.wf",
        rejected: read_whole!("xs.len"),
        rule: "TYPE-7",
        sentences: &["]: MissingDereference\n", "\n  mechanical_fix: write `xs^.len`\n"],
        repaired: &[read_whole!("xs^.len")],
    },
    RepairPair {
        name: "draft-relation-range-reference.wf",
        rejected: read_whole!("xs"),
        rule: "TYPE-7",
        sentences: &["]: MissingDereference\n", "\n  mechanical_fix: read one element of the run, such as `xs^[i]`, or its length `xs^.len`\n"],
        repaired: &[read_whole!("xs^[j]"), read_whole!("xs^.len")],
    },
    RepairPair {
        name: "draft-relation-run.wf",
        rejected: read_whole!("xs^"),
        rule: "TYPE-7",
        sentences: &["]: RangeReferentUse\n", "\n  mechanical_fix: read one element of the run, such as `xs^[i]`, or its length `xs^.len`\n"],
        repaired: &[read_whole!("xs^[j]"), read_whole!("xs^.len")],
    },
    RepairPair {
        name: "draft-relation-page.wf",
        rejected: read_whole!("p^.pages[0_u64]"),
        rule: "TYPE-7",
        sentences: &["]: RangeReferentUse\n", "\n  mechanical_fix: read one element of the run, such as `p^.pages[0_u64][i]`, or its length `p^.pages[0_u64].len`\n"],
        repaired: &[read_whole!("p^.pages[0_u64][0_u64]"), read_whole!("p^.pages[0_u64].len")],
    },
    RepairPair {
        name: "draft-relation-pages.wf",
        rejected: read_whole!("p^.pages"),
        rule: "TYPE-7",
        sentences: &["]: RangeReferentUse\n", "\n  mechanical_fix: read one element of a page, such as `p^.pages[k][i]`, or the number of pages `p^.pages.len`\n"],
        repaired: &[read_whole!("p^.pages[0_u64][0_u64]"), read_whole!("p^.pages.len")],
    },
    RepairPair {
        name: "draft-invariant-run.wf",
        rejected: br#"fn probe(xs: &[u64], m: u64) -> result: unit pure contract {
  requires 1_u64 <= xs^.len;
  requires m == 0_u64;
} {
  invariant below: m <= xs^;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "TYPE-7",
        sentences: &["]: RangeReferentUse\n", "\n  mechanical_fix: read one element of the run, such as `xs^[i]`, or its length `xs^.len`\n"],
        repaired: &[
            br#"fn probe(xs: &[u64], m: u64) -> result: unit pure contract {
  requires 1_u64 <= xs^.len;
  requires m == 0_u64;
} {
  invariant below: m <= xs^[0_u64];
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn probe(xs: &[u64], m: u64) -> result: unit pure contract {
  requires 1_u64 <= xs^.len;
  requires m == 0_u64;
} {
  invariant below: m <= xs^.len;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
