import Fixtures.DeclaredPlaces
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.StateAcceptance
import Whitefoot.StateJudgments

/-!
# The order of the symbolic code of a loop whose body runs no statement

Entering a loop whose body holds no statement that runs goes from the loop's
machine point through its header back to that point. The header's part then
lists the machine point a second time, so the code's order lists it twice,
while none of the lists acceptance asks to be empty names anything.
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

-- A body with a statement: the order is ordered.
#guard probe ["  loop {", "    let a = 1_u64;", "  }"] == (false, true, clean)

-- An empty body, with the change under trial.
#eval probe ["  loop {", "  }"]
#eval probe ["  let a = 1_u64;", "  loop {", "  }"]
#eval probe ["  loop {", "    loop {", "    }", "  }"]
#guard probe ["  loop {", "  }"] == (false, true, clean)
#guard probe ["  let a = 1_u64;", "  loop {", "  }"] == (false, true, clean)
#guard probe ["  loop {", "    loop {", "    }", "  }"] == (false, true, clean)

end EmptyLoopOrderProbe
