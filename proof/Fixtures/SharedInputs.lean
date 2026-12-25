import Fixtures.DeclaredPlaces
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.StateAcceptance

/-!
# A join two edges from one point reach

A conditional whose block is empty goes to its join from its test either way,
so both of the join's inputs come from one point. The record an arrival is
read from tells an input by the point it comes from and would name the first
one for both, so a program with such a join gets no verdict (`sharedInputs`).
The same conditional with a statement in its block has an input from each of
two points.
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
#guard (joins []).1 == 1 && (joins []).2.length == 1

end SharedInputsProbe
