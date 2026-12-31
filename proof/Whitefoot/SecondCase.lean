module

public meta import Whitefoot.FirstCase
public import Whitefoot.ArrayRows
public import Whitefoot.FirstCase

/-!
# The second whole program: its source and the rows' reading

The conformance case
`tests/conformance/cases/op4-pos-subscript-bound-by-caller-requirement.wf`
fills a four-element array through a reference with a function whose
requirement bounds its count, sums the array through another reference, and
exits with status 0 when the sum is 18. Its subscript `values^[i]` in `fill`
is in bounds only through the requirement: the loop gives `i < count`, the
requirement `count <= 4`, and the array's type `len == 4`. Chapter 8 checks
the bound in part L8's state inside the loop. Chapter 7's ownership
conclusions use it. The caller's state must derive the requirement.

This file holds the program's bytes and tree, as literals the model's own
judgment computes once (`lit%`), as the first concurrent case's are
(`FirstCase.lean`), and its first reading: the construct table's rows over
its source (`secondCaseCode`). `SecondCaseState.lean` gives part L8's
reading, `SecondCaseBodies.lean` chapter 7's, and
`SecondCaseStatements.lean` the statements of the three.
`research/investigations/places-and-progress/SECOND-CASE.md` lists every
stand-in with its rule, owner and the points it is used at. `lake exe runs`
compares the literal bytes with the file and the literal tree with the
judgment's tree, and runs the code to its status.
-/

@[expose] public section


namespace Kernel

/-- The lines of
`tests/conformance/cases/op4-pos-subscript-bound-by-caller-requirement.wf`,
without their line ends. -/
def secondCaseLines : List String := [
  "alias ExitStatus = std::process::ExitStatus;",
  "alias exit_status = std::process::exit_status;",
  "",
  "fn fill(values: &Array<u64, 4>, count: u64, base: u64) -> result: unit writes(values) contract {",
  "  requires count <= 4_u64;",
  "} {",
  "  for (i in 0_u64..count) {",
  "    let v = base +wrap i;",
  "    set values^[i] = v;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn total(values: &Array<u64, 4>) -> sum: u64 reads(values) {",
  "  let sum = 0_u64;",
  "  for (i in 0_u64..4_u64) {",
  "    let v = values^[i];",
  "    set sum = sum +wrap v;",
  "  }",
  "  return sum;",
  "}",
  "",
  "fn main() -> status: ExitStatus pure {",
  "  let values = array_filled::<u64, 4>(value: 0_u64);",
  "  fill(values: &values, count: 4_u64, base: 3_u64);",
  "  let sum = total(values: &values);",
  "  if sum == 18_u64 {",
  "    return exit_status(code: 0_u8);",
  "  }",
  "  return exit_status(code: 1_u8);",
  "}"
]

/-- The program's bytes, as a literal. -/
def secondCaseBytes : Bytes := nats% linesBytes secondCaseLines

/-- The items of the program's derivation tree, as a literal. -/
def secondCaseItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes secondCaseLines))

/-- The program's derivation tree. -/
def secondCaseTree : Tree := .node "program" (CTree.toTreeList secondCaseItems)

/-- The program as the views, the rows and part L8's symbolic code read it. -/
def secondCaseSource : Source := readSource secondCaseTree

/-! ## Two variants, which the statements and fixtures compare it with -/

/-- The program without `fill`'s requirement: its contract block left out,
every statement where it was. -/
def secondCaseUnboundLines : List String :=
  secondCaseLines.take 3 ++
    ["fn fill(values: &Array<u64, 4>, count: u64, base: u64) -> result: unit writes(values) {"] ++
    secondCaseLines.drop 6

/-- The items of the variant's derivation tree, as a literal. -/
def secondCaseUnboundItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes secondCaseUnboundLines))

/-- The variant without `fill`'s requirement, as its readings read it. -/
def secondCaseUnboundTree : Tree := .node "program" (CTree.toTreeList secondCaseUnboundItems)

/-- Source read from the variant's own tree. -/
def secondCaseUnboundSource : Source := readSource secondCaseUnboundTree

/-- The program with `main` passing `fill` the count 5, which its
requirement refuses: `fill`'s fifth subscript is past the array's end. -/
def secondCaseOverLines : List String :=
  secondCaseLines.map fun l =>
    if l == "  fill(values: &values, count: 4_u64, base: 3_u64);" then "  fill(values: &values, count: 5_u64, base: 3_u64);"
    else l

/-- The items of the variant's derivation tree, as a literal. -/
def secondCaseOverItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes secondCaseOverLines))

/-- The variant passing the count 5, as its readings read it. -/
def secondCaseOverSource : Source := readSource (.node "program" (CTree.toTreeList secondCaseOverItems))

/-- The program's own bindings, each with its function; `values` of `fill` and
of `total` is a reference and has no release. -/
def secondCaseLive : List (String × String) :=
  [("fill", "count"), ("fill", "base"), ("fill", hiddenName "lower" [0]), ("fill", hiddenName "upper" [0]),
   ("fill", binderName "i" [0, 0]), ("fill", binderName "v" [0, 0, 0]),
   ("total", binderName "sum" [0]), ("total", hiddenName "lower" [1]), ("total", hiddenName "upper" [1]),
   ("total", binderName "i" [1, 0]), ("total", binderName "v" [1, 0, 0]),
   ("main", binderName "values" [0]), ("main", binderName "sum" [2])]

/-- The derived release's walk at the program's types, which are `u64`,
`unit` and an array of `u64`s: no value of them holds a handle. -/
def secondCaseWalk : Owned → List ObjId := firstCaseWalk

/-- The parameters the rows of the program run with, each standing in for
the part that will give it. -/
def secondCaseParams : RowParams where
  -- Part L5's operation table (`tableOperation`);
  -- the row of the host function `std::process::exit_status`, which appendix
  -- B declares [HOST-1]; and the prelude's `array_filled` (`arrayFilledRow`).
  operation := fun row targs xs =>
    match row, targs, xs with
    | "std::process::exit_status", [], [.int 8 false c] => .ok (exitStatusValue c)
    | "array_filled", _, _ => arrayFilledRow targs xs
    | _, _, _ => tableOperation row targs xs
  -- Part L13's resolution (#762): after the source's aliases, a function of
  -- the source by its name, the prelude's `array_filled` and
  -- `std::process::exit_status`. No other name resolves.
  callee := fun src path =>
    match src.expand path with
    | [n] =>
      if (src.fn? n).isSome then .function n
      else if n == "array_filled" then .operation "array_filled"
      else .unresolved s!"the callee {n} is outside the second case's resolution"
    | ["std", "process", "exit_status"] => .operation "std::process::exit_status"
    | p => .unresolved s!"the callee {"::".intercalate p} is outside the second case's resolution"
  -- Part L4's releases [STOR-3]: each own binding live on the edge takes its
  -- release, none of which does work. The owned values of the program are
  -- `u64`s, `unit`, the exit status and the array of `u64`s, which owns no
  -- storage of its own.
  release := fun pt act gone =>
    (gone.filter fun b => secondCaseLive.contains (pt.fn, b)).map fun b => (Place.binding act b, secondCaseWalk)
  -- Part L4's liveness [WIN-4]: every assignment, the counted binders'
  -- updates among them, is over a `u64` its target holds.
  displaced := fun _ _ _ => some (.held secondCaseWalk)
  -- Part L3's properties: the declared results, `unit`, `u64` and the exit
  -- status, have copy.
  copyResult := fun g i => if i < g.results.length then some true else none
  -- Part L4's releases of a call statement's results: the one call that
  -- stands alone returns `unit`.
  discarded := fun _ g => if g.name == "fill" then some [secondCaseWalk] else none
  -- Part L4's path steps: the program selects no field.
  step := fun _ _ => none
  subscript := fun _ _ => some directSubscript
  -- Part L6's `propagate` [ERR-3]: the program propagates nothing.
  outcome := fun _ _ => .error "the second case propagates nothing"

/-- The program's code: the construct table's rows over its source, each
statement position's data read off the derivation tree (`posInfo`). -/
def secondCaseCode : SourceCodeK := { source := secondCaseSource, params := secondCaseParams }

/-- The same rows over the source passing 5 to `fill`. -/
def secondCaseOverCode : SourceCodeK := { source := secondCaseOverSource, params := secondCaseParams }

/-- What chapter 12's views read of typing: the program starts no call and
has no atomic statement and no shared object, so the views read none of
it, and the first case's typing stands in. -/
def secondCaseTyping : SourceTyping := firstCaseTyping

end Kernel
