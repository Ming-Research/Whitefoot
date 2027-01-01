import Fixtures.CallPremises

/-!
# A run below a window parameter across an operation table call [STATE-3]

The version and the store disagree on the first element. The call
writes another slot and the length. Check the actual version computed
by the row, including that the first slot is still named there.
-/

namespace SavedWindow

open Kernel RelProbe StateProbe StateCounter
open StateCounter.CallValues (slots list)
open StateCounter.CallPremises

def first : HeaderLoc := { root := "p^", steps := [.run .range], mode := some .contiguous }

/-- The version the call leaves, and whether the run names its first slot there and a
part of the word of its length. -/
def checked (op : String) (old before post out : Owned) : Option (Owned × Bool × Bool) := do
  let tests := judged op old before post out
  guard (tests.premises && tests.agrees && tests.covers)
  let st := callValued formals (calling op) (info op)
  let v := { valued before post out with base := fun x => some (if x == "p1" then old else before) }
  let ver ← st.rootVer first.root
  let w ← contentValue (evalAll formals v st) ver
  let names := fun z k => first.names formals false z list u64 [Layout.slots, k]
  guard (names old 0 && names before 0 && names post 0)
  return (w, names w 0, first.names formals false w list u64 [Layout.len, 0])

-- The table computes its result from the version's first slot.
#guard checked "place_back" (slots [5, 8] 4) (slots [7, 8] 4) (slots [7, 8, 4] 4) .unit ==
  some (slots [5, 8, 4] 4, true, false)
#guard checked "take_back" (slots [5, 8, 9] 4) (slots [7, 8, 9] 4) (slots [7, 8] 4) (u 9) ==
  some (slots [5, 8] 4, true, false)

-- Neither window is the one returned in the store.
#guard checked "place_back" (slots [5, 8] 4) (slots [7, 8] 4) (slots [7, 8, 4] 4) .unit !=
  some (slots [7, 8, 4] 4, true, false)
#guard checked "take_back" (slots [5, 8, 9] 4) (slots [7, 8, 9] 4) (slots [7, 8] 4) (u 9) !=
  some (slots [7, 8] 4, true, false)

end SavedWindow
