import Fixtures.DeclaredPlaces
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.StateAcceptance

/-!
# A conditional whose block is empty

A block that runs no statement has a point of its own, its normal exit
[FN-11], so the join after the conditional has an input from each of two
points, as it has where the block holds a statement.
-/

namespace SharedInputsProbe

open Kernel

/-- The joins with a shared input of a program whose `main` has a conditional
with the block `body`. -/
def joins (body : List String) : Nat × List SourcePt :=
  let src := readSource (.node "program" (judgedItems (linesBytes ([
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let a = 1_u64;",
    "  if a == 1_u64 {"] ++ body ++ [
    "  }",
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))))
  let c := srcCode firstCaseParams (stateParamsOf firstCaseParams src) src
  (c.joins.length, sharedInputs c)

#guard joins ["    let b = a;"] == (1, [])
#guard joins [] == (1, [])

end SharedInputsProbe
