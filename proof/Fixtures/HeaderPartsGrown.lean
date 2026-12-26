import Fixtures.CallValues
import Whitefoot.DescribeStatements

/-!
# A loop that grows a parameter's window, where the row gives nothing

A loop grows the window of the cell `w` refers to, so its header lists the
capacity alone. The call's version holds what the row gives at the version
before the call, and a value of its own where the row gives nothing there
(`evalNode`). `HeaderPartsFollow` takes any valuation that covers the arrival
over the back edge, and what a valuation gives the header's own version of the
iteration before is no part of that. Where it gives a cell the row does not
grow, the version after the call is any value at all, the listed place or not:
the next header's version keeps the entering elements and the store holds
others.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderPartsGrown

open HeaderChanges (cell capacity)
open CallValues (tables)

def sig : EntrySig tables :=
  { fn := "f", params := [("w", T.ref T.pair, true), ("c", u64, false)],
    ctx := { params := [("w", T.ref T.pair), ("c", u64)] },
    contract := { params := ["w", "c"], result := "result", requires := [], ensures := [] } }

def entering : State tables := stateAtEntry tables sig
def loop : HeaderInfo := { name := "L", writes := [("w^", capacity)] }
def atHeader : State tables := (header tables (fun _ _ => false) entering loop).readMeasures

/-- `grow(cell: w, capacity: c);`, the loop's body. -/
def call : CallInfo tables :=
  { CallValues.calling "grow" T.pair "s" with refs := [("w", "&w")], values := [("c", "vc")] }
def called : State tables := atHeader.applyAll [.read "vc" "c" []]
def input : State tables := callContinuation tables called call

/-- The cell before the loop, and an arrival over the back edge whose cell
holds `now`. -/
def before : Owned := cell [7, 8] 2
def arrival (now : Owned) : ArrivalAt tables :=
  { store := storeOf [("cell", .owned now), ("w", .ref (pl "cell")), ("c", .owned (u64V 5))]
    entry := storeOf [("cell", .owned before), ("w", .ref (pl "cell")), ("c", .owned (u64V 5))]
    history := [], took := fun _ => none, place := fun r => some (pl (if r == "w^" then "cell" else r)) }

/-- A valuation that gives the header's version `head` of its own and the
place the call writes `written`. -/
def valued (now head written : Owned) : SValuation :=
  { base := fun x => if x == "entry w^" then some before else if x == "entry c" then some (u64V 5) else none
    own := fun x => some (.owned (if x == "L w^" then head else if x == "sed" then .unit else written))
    took := fun _ => none, place := (arrival now).place }

def covers (st : State tables) (now : Owned) (v : SValuation) : List String :=
  (checkCovers tables st (arrival now) v fun _ => "").problems

def report (now head written : Owned) : List (String × String) :=
  let v := valued now head written
  let next := valued now now written
  [("input covers", reprStr (covers input now v)),
   ("input follows", reprStr (versionsFollow tables input v (arrival now))),
   ("header covers", reprStr (covers atHeader now next)),
   ("header follows", reprStr (versionsFollow tables atHeader next (arrival now))),
   ("own", reprStr (sameHeld (next.own "L w^") (rootContent entering (arrival now) "w^")))]

/-- A cell whose capacity word is not the number of its slots, which the row
does not grow, and one with more slots than the call asks for. -/
def torn : Owned := (cell [7, 8] 2).setAt [0, Layout.cap] (some (u64V 3)) |>.getD .unit

#eval IO.println (repr [("wellFormed", entering.WellFormed), ("formed", loop.formedIn entering [input]),
  ("formal", (entering.formal? "w^").isSome), ("call", call.formedIn called), ("input", input.WellFormed)])
#eval IO.println (repr (input.nodes.map (·.name)))
-- The execution's own valuation, and those that give the header another cell.
#eval IO.println (repr (report (cell [7, 8] 5) before (cell [7, 8] 5)))
#eval IO.println (repr (report (cell [1, 2] 5) torn (cell [1, 2] 5)))
#eval IO.println (repr (report (cell [1, 2] 5) (cell [] 9) (cell [1, 2] 5)))

end HeaderPartsGrown

end StateCounter
