import Fixtures.CallValues
import Fixtures.SourceStates
import Whitefoot.DescribeStatements.Headers

/-!
# A loop that grows a parameter's window, where the row gives nothing

A loop grows the window of the cell `w` refers to, so its header lists the
capacity alone. `HeaderPartsFollow` takes any valuation that covers the arrival
over the back edge, and what a valuation gives the header's own version of the
iteration before is no part of that. Where it gives a cell the row does not
grow, the call's version has no content (`TableCall.lacks`), so the valuation
covers no arrival. A value of its own there would be any value at all, the
listed place or not: the next header's version keeps the entering elements and
the store would hold others.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderPartsGrown

open HeaderChanges (cell capacity)
open CallValues (tables)

def sig : EntrySig tables :=
  { fn := "rewrites", params := [("w", T.ref T.pair, true), ("c", u64, false)],
    ctx := { params := [("w", T.ref T.pair), ("c", u64)] },
    contract := { params := ["w", "c"], result := "result", requires := [], ensures := [] } }

def entering : State tables := stateAtEntry tables sig
def loop : HeaderInfo := { name := "L", writes := [("w^", capacity)] }
def atHeader : State tables := (header tables (fun _ _ => false) entering loop).readMeasures

/-- `grow(cell: w, capacity: c);`, the loop's body. -/
def call : CallInfo tables :=
  { CallValues.calling "grow" T.pair "s" with refs := [("w", "&w")], values := [("c", "vc")] }
def arguments (head : State tables) : State tables := head.readMeasures.applyAll [.read "vc" "c" []]
def replay (op : CallInfo tables) (head : State tables) : State tables := callContinuation tables (arguments head) op
def called : State tables := arguments (header tables (fun _ _ => false) entering loop)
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

def covers (st : State tables) (now : Owned) (v : SValuation) : Bool :=
  (checkCovers tables st (arrival now) v fun _ => "").problems.isEmpty

/-- What `HeaderPartsFollow` asks of the two valuations at an arrival whose
cell holds `now`, and whether the header's versions then follow the store. -/
def follows (now head written : Owned) : Bool × Bool :=
  let v := valued now head written
  let w := valued now now written
  (covers input now v && versionsFollow tables input v (arrival now) && covers atHeader now w &&
      sameHeld (w.own "L w^") (rootContent entering (arrival now) "w^") &&
      entering.nodes.all (fun n =>
        sameHeld (contentIn (evalAll tables v entering) n.name) (contentIn (evalAll tables w entering) n.name)),
    versionsFollow tables atHeader w (arrival now))

#guard entering.WellFormed && loop.formedIn entering [input] && (entering.formal? "w^").isSome &&
  call.formedIn called && input.WellFormed
-- A cell the row grows: the header's version follows the store.
#guard follows (cell [7, 8] 5) before (cell [7, 8] 5) == (true, true)
-- A cell with more slots than the call asks for, which the row does not grow:
-- the version after the call has no content, so the valuation covers no
-- arrival.
#guard follows (cell [1, 2] 5) (cell [] 9) (cell [1, 2] 5) == (false, false)

-- The iteration writes the capacity and nothing else that the header has to
-- list, though the call gives the whole cell a version of its own.
#guard Fixture.listsExactly loop entering (replay call)
#guard
  let wrong := { loop with writes := [("w^", { path := [.field "inner"], word := some "len" })] }
  let base := header tables (fun _ _ => false) entering wrong
  (wrong.unlisted entering base, wrong.unlisted entering (replay call base)) == ([], ["w^"])

/-! ## A ring's front row -/

namespace Ring

def sig : EntrySig tables :=
  { fn := "rewrites", params := [("w", T.ref (T.arr u64), true), ("c", u64, false)],
    ctx := { params := [("w", T.ref (T.arr u64)), ("c", u64)] },
    contract := { params := ["w", "c"], result := "result", requires := [], ensures := [] } }

def entering : State tables := stateAtEntry tables sig
def loop : HeaderInfo :=
  { name := "L", writes := [("w^", { path := [], word := some "len" }), ("w^", { path := [], word := some "head" }),
      ("w^", { path := [.index "*"] })] }

/-- `place_front(w: w, v: c);`, the loop's body. -/
def call : CallInfo tables :=
  { CallValues.calling "place_front" (T.arr u64) "s" with refs := [("w", "&w")], values := [("v", "vc")] }
def called : State tables := arguments (header tables (fun _ _ => false) entering loop)
def input : State tables := callContinuation tables called call

#guard entering.WellFormed && loop.formedIn entering [input] && call.formedIn called && input.WellFormed
-- The row keeps the ring's capacity, which the header does not list.
#guard Fixture.listsExactly loop entering (replay call)

end Ring

end HeaderPartsGrown

end StateCounter
