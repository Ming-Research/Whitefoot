import Whitefoot.FirstCaseDivisionFacts
import Whitefoot.StateAcceptance

/-!
# An operation in the value of a return

A return that releases nothing and joins nothing ends its activation at once,
so `returning` gives it no edge, and the acts that evaluate its value stand
nowhere in the symbolic code. The division of `return a / b;` is therefore in
no edge, start or call, and no check of the code says so, while the division
of a `let` before the return is on that statement's edge. A judgment that
reads the obligations of a source off its symbolic code [OP-17] has to be
given a return's acts as well.
-/

namespace ReturnedOperationsProbe

open Kernel

/-- A program whose function `half` has the body `body`. -/
def halved (body : List String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn half(a: u64, b: u64) -> r: u64 pure {"] ++ body ++ [
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let q = half(a: 6_u64, b: 0_u64);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))))

def sym (src : Source) : SrcCode firstCaseStateSetting :=
  srcCode firstCaseParams (stateParamsOf firstCaseParams src) src

/-- How many points have an edge that applies `/`. -/
def divisions (src : Source) : Nat :=
  (((sym src).table.map (·.1)).filter fun p =>
    ((sym src).actsFrom p).any fun acts => (actsBeforeRow "/" acts).isSome).length

def flow (src : Source) : List SourcePt :=
  incompleteFlow firstCaseParams src (sym src) (statesOf (sym src) firstCaseDerives)

def returned : Source := halved ["  return a / b;"]
def bound : Source := halved ["  let q = a / b;", "  return q;"]

/-- Whether the source runs to a division stuck at its domain. -/
def stuck (src : Source) : Bool :=
  let c : SourceCodeK := { source := src, params := firstCaseParams }
  (List.range 8).any fun n =>
    match divisionAfter c (List.replicate n []) with
    | some m => stuckFor c m [] divisionDomainFails
    | none => false

#guard stuck returned && stuck bound
#guard divisions bound == 1
#guard divisions returned == 0
#guard flow returned == [] && flow bound == []

end ReturnedOperationsProbe
