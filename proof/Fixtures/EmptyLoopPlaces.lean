import Fixtures.DeclaredPlaces
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.StateAcceptance
import Whitefoot.StateJudgments

/-!
# Loops whose body runs no statement, in the places a loop can stand

A `loop_stmt` whose body holds no statement to run is a correct program
(spec, the `loop_stmt` edges after [FN-1]'s successor table: it reaches its
body's normal exit, which reaches itself). Beside `EmptyLoopOrder`, the loop
stands here in the arms of a conditional and a match, in a value
initializer, in counted and atomic blocks, under a header invariant, in a
called function, and where two edges meet before it.

For each program: the order of its code lists no point twice and is ordered,
the lists of `Accepts.complete` that no derivation decides are empty, and no
step or continuation is missing. A run of the program is checked against the
code by `factsFrom` (STATE-1 at every machine, an arrival over no edge
reported), the run's own execution being what the code is compared with.
-/

namespace EmptyLoopPlacesProbe

open Kernel Fixture DeclaredPlaces

/-- What is wrong with the code of a program, a source that does not parse
among it: a program that is not read has a code with nothing in it, which
every list passes. -/
def wrong (text : String) (prm : RowParams := DeclaredPlaces.params) : List String :=
  match treeOf text with
  | none => ["the source does not parse"]
  | some tree =>
    let src := readSource tree
    let sp := declaredParams tree none
    let c := symOf tree none prm
    let states := statesOf c srcDerives
    let note := fun (name : String) (n : Nat) => if n == 0 then [] else [s!"{name}: {n}"]
    note "points listed twice" (c.order.length - c.order.eraseDups.length) ++
      note "not ordered" (if SymCode.orderedOn c (c.table.map (·.1)) then 0 else 1) ++
      note "empty code" (if c.order.isEmpty then 1 else 0) ++
      note "incompleteFlow" (incompleteFlow prm src c states).length ++
      note "missingCalls" (missingCalls prm sp src c).length ++
      note "unformedCalls" (unformedCalls c states).length ++
      note "unformedSteps" (unformedSteps c srcDerives states).length ++
      note "joins with an input twice" (c.joins.filter fun j => !decide (c.preds j.1).Nodup).length ++
      codeProblems prm src c srcDerives

/-- Report every program whose problems differ from those expected, at once. -/
def check (cases : List (String × List String × List String)) : IO Unit := do
  let bad := cases.filterMap fun (what, got, expected) =>
    if got == expected then none else some s!"{what}: {got}, expected {expected}"
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- A program whose `main` holds `body` and then returns, the return dead
where the body never ends. -/
def main_ (body : List String) (decls : String := "") : String := program decls body

/-- The run of a program that reaches an empty loop does not end, and nothing
else is wrong with it. -/
def diverges (what : String) : List String := [s!"{what}: the run does not end with status 0"]

/-- A run that does not end walks all of `machines`' 900 steps. One that
stops because no strand has a step gives the report of `diverges` too, so the
two are told apart here. -/
def stops (what text : String) : List String :=
  match treeOf text with
  | none => [s!"{what}: the source does not parse"]
  | some tree =>
    let ms := machines { source := readSource tree, params := DeclaredPlaces.params }
    if ms.length == 901 then [] else [s!"{what}: the run stops after {ms.length} machines"]

/-! ## Conditionals, taken and not taken -/

def ifTaken := main_ ["  let a = 1_u64;", "  if a == 1_u64 {", "    loop {", "    }", "  }"]
def ifSkipped := main_ ["  let a = 1_u64;", "  if a == 2_u64 {", "    loop {", "    }", "  }"]
def ifBoth := main_ ["  let a = 1_u64;", "  if a == 1_u64 {", "    loop {", "    }", "  } else {",
  "    loop {", "    }", "  }"]
/-- Two edges meet at the loop's own point, before the loop. -/
def afterJoin := main_ ["  let a = 1_u64;", "  if a == 1_u64 {", "    let b = 1_u64;", "  } else {",
  "    let c = 2_u64;", "  }", "  loop {", "  }"]
def afterBreaks := main_ ["  let a = 1_u64;", "  loop {", "    if a == 1_u64 {", "      break;",
  "    }", "    break;", "  }", "  loop {", "  }"]
def inLoopIf := main_ ["  let a = 1_u64;", "  loop {", "    if a == 1_u64 {", "      loop {",
  "      }", "    }", "  }"]
def initializer := main_ ["  let a = 1_u64;", "  let x = if a == 2_u64 {", "    loop {", "    }",
  "  } else {", "    give 1_u64;", "  }"]
def initializerTaken := main_ ["  let a = 1_u64;", "  let x = if a == 1_u64 {", "    loop {", "    }",
  "  } else {", "    give 1_u64;", "  }"]

/-! ## Match, counted loop, header invariant and call -/

def inMatch := main_ ["  let c = choose(count: 0_u64);", "  match c {", "    Missing() => {",
  "      loop {", "      }", "    }", "    Taken(amount: x, spare: y) => {", "    }", "  }"] choiceDecl
def inFor := main_ ["  for (i in 0_u64..1_u64) {", "    loop {", "    }", "  }"]
def forSkipped := main_ ["  for (i in 0_u64..0_u64) {", "    loop {", "    }", "  }"]
/-- Controls, of which the model without a point for an empty body was right:
a counted loop whose own body is empty, and a loop with a statement. -/
def forEmpty := main_ ["  for (i in 0_u64..1_u64) {", "  }"]
def withStatement := main_ ["  loop {", "    let a = 1_u64;", "  }"]
def headed := main_ ["  let a = 1_u64;", "  loop (", "    invariant one: a <= 1_u64", "  ) {", "  }"]
def headedNested := main_ ["  let a = 1_u64;", "  loop (", "    invariant one: a <= 1_u64", "  ) {",
  "    loop (", "      invariant two: a <= 1_u64", "    ) {", "    }", "  }"]
def spinDecl := "fn spin(n: u64) -> made: u64 pure {\n  loop {\n  }\n}\n\n"
def called := main_ ["  let x = spin(n: 1_u64);"] spinDecl

def structural : List (String × String) :=
  [("if taken", ifTaken), ("if skipped", ifSkipped), ("both branches", ifBoth), ("after a join", afterJoin),
    ("after breaks", afterBreaks), ("in a loop's conditional", inLoopIf), ("initializer", initializer),
    ("initializer taken", initializerTaken), ("match arm", inMatch), ("counted body", inFor),
    ("counted body not run", forSkipped), ("header invariant", headed), ("nested headers", headedNested),
    ("called function", called), ("empty counted loop", forEmpty), ("loop with a statement", withStatement)]

#eval check (structural.map fun (what, text) => (what, wrong text, []))

/-! ## Runs -/

#eval check (
  [("if taken", ifTaken), ("both branches", ifBoth), ("after a join", afterJoin),
    ("after breaks", afterBreaks), ("in a loop's conditional", inLoopIf),
    ("initializer taken", initializerTaken), ("match arm", inMatch), ("counted body", inFor),
    ("header invariant", headed), ("nested headers", headedNested), ("called function", called),
    ("loop with a statement", withStatement)].map
      (fun (what, text) => (what, problems what text ++ stops what text, diverges what)) ++
  [("if skipped", ifSkipped), ("initializer", initializer), ("counted body not run", forSkipped),
    ("empty counted loop", forEmpty)].map
    (fun (what, text) => (what, problems what text, [])))

-- The control of `stops`: a run that ends takes fewer steps.
#guard !(stops "if skipped" ifSkipped).isEmpty

/-! ## In an atomic block -/

/-- The full lists of `Accepts.complete` under the first case's parameters,
for a `main` that opens an atomic block over `block`. -/
def atomicProbe (block : List String) : Option (Bool × Bool × List Nat) :=
  match judgeRecord .source (linesBytes (
      ["fn main() -> status: std::process::ExitStatus pure waits {",
        "  let cell = shared_new::<u64>(value: 0_u64);", "  atomic value = &cell {"] ++ block ++
        ["  }", "  return std::process::exit_status(code: 0_u8);", "}"])) with
  | .derived tree _ =>
    let src := readSource tree
    let prm := firstCaseParams
    let sp := stateParamsOf prm src
    let c := srcCode prm sp src
    let states := statesOf c firstCaseDerives
    some (decide (c.order.eraseDups.length < c.order.length), SymCode.orderedOn c (c.table.map (·.1)),
      [(incompleteFlow prm src c states).length, (missingCalls prm sp src c).length,
        (unformedCalls c states).length, (unformedSteps c firstCaseDerives states).length,
        (callRejections c firstCaseDerives).length,
        (stateRejections sp src c firstCaseDerives).length])
  | _ => none

-- The block with a statement is the control: the loop's lists are its lists.
#eval show IO Unit from do
  let control := atomicProbe ["    set value^ = 1_u64;", "    loop {", "      let a = 1_u64;", "    }"]
  let empty := atomicProbe ["    set value^ = 1_u64;", "    loop {", "    }"]
  unless control.isSome && empty == control && (empty.map fun (r : Bool × Bool × List Nat) => (r.1, r.2.1)) == some (false, true) do
    throw (IO.userError s!"atomic block: {empty}, control {control}")

end EmptyLoopPlacesProbe
