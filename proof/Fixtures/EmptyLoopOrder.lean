import Fixtures.DeclaredPlaces
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.StateAcceptance
import Whitefoot.StateJudgments

/-!
# The order of the symbolic code of a loop whose body runs no statement

A loop whose body holds no statement that runs has a point of its own for
that body (`emptyBodyPhase`). Without it, entering the loop goes from the
loop's point through its header back to the same point, and the code's order
lists that point twice. Each program here has an ordered code and nothing in
the lists of `Accepts.complete`.
-/

namespace EmptyLoopOrderProbe

open Kernel

/-- Whether the order of the code of a `main` with the body `body` lists a
point twice, whether it is ordered over the table's points, and what the
lists of `Accepts.complete` name. -/
def probe (body : List String) : Bool × Bool × List Nat :=
  let src := readSource (.node "program" (judgedItems (linesBytes (
    ["fn main() -> status: std::process::ExitStatus pure {"] ++ body ++ ["}"]))))
  let prm := firstCaseParams
  let sp := stateParamsOf prm src
  let c := srcCode prm sp src
  let states := statesOf c firstCaseDerives
  (decide (c.order.eraseDups.length < c.order.length), SymCode.orderedOn c (c.table.map (·.1)),
    [(incompleteFlow prm src c states).length, (missingCalls prm sp src c).length,
      (unformedCalls c states).length, (unformedSteps c firstCaseDerives states).length,
      (sharedInputs c).length, (callRejections c firstCaseDerives).length,
      (stateRejections sp src c firstCaseDerives).length])

def clean : List Nat := [0, 0, 0, 0, 0, 0, 0]

def ordered : Bool × Bool × List Nat := (false, true, clean)

#eval probe ["  for (i in 0_u64..1_u64) {", "  }",
  "  return std::process::exit_status(code: 0_u8);"]
#eval probe ["  for (i in 0_u64..1_u64) {", "  }"]
#eval probe ["  for (i in 0_u64..1_u64) {", "    let a = 1_u64;", "  }"]

-- A body with a statement, and a counted loop with an empty one.
#guard probe ["  loop {", "    let a = 1_u64;", "  }"] == ordered
#guard probe ["  for (i in 0_u64..1_u64) {", "  }",
  "  return std::process::exit_status(code: 0_u8);"] == ordered

-- An empty body: first in the function, after a statement, nested, and one
-- that holds only an invariant statement.
#guard probe ["  loop {", "  }"] == ordered
#guard probe ["  let a = 1_u64;", "  loop {", "  }"] == ordered
#guard probe ["  loop {", "    loop {", "    }", "  }"] == ordered
#guard probe ["  let a = 1_u64;", "  loop {", "    invariant one: a <= 1_u64;", "  }"] == ordered

end EmptyLoopOrderProbe
