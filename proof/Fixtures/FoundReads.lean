import Fixtures.EndedTemporaries
import Fixtures.StoreWays

/-!
# What a read at a found place takes

`FormsProof.place_read` takes the read of a place below a root or through a reference
where the value it names is what the store has there and the reference is valid. Each of
the two is needed: `ActTaken` refuses the read with another value, and through a
reference that has ended.
-/

namespace FoundReads

open Kernel RelProbe StateProbe StateCounter StatementInstances

/-! ## Below a parameter's referent

The row of `StoreWays` names nothing of `r`, so what a read of `r^[0]` names is an input
of the read. The store has 1 there. -/

def named (k : Int) : SValuation :=
  { StoreWays.values [] with own := fun y => if y == "e" then some (.owned (u k)) else none }

/-- Whether the read of `r^[0]` is taken with the value `k`, the bindings in `valid` being
those whose references are valid. -/
def below (k : Int) (valid : List Root) : Bool :=
  (takeActs (named k) StoreWays.start [.lit "i" (u 0) u64, .read "e" "r^" [.index "i"]]
    { StoreWays.entered with history := valid } (named k)).isSome

#guard below 1 [rootOf "x", rootOf "r"]
#guard !below 7 [rootOf "x", rootOf "r"]
#guard !below 1 [rootOf "x"]

/-! ## Through a reference a binding holds

`r` holds `&x^[0]`, which the acts of `EndedTemporaries` make. -/

/-- Whether the read through it is taken, where the store has the array `zs` when it is
made, and the bindings in `valid` have valid references. The state has the entry's array,
whose first element is 1. -/
def through (zs : List Int) (valid : List Root) : Option Bool :=
  let acts := EndedTemporaries.literals [5, 6] ++ [EndedTemporaries.element, EndedTemporaries.kept]
  let vs := EndedTemporaries.values [5, 6]
  let all : List Root := [rootOf "x", rootOf "b", rootOf "r"]
  (takeActs vs EndedTemporaries.start acts { EndedTemporaries.entered with history := all } vs).map fun (a, v) =>
    let st := EndedTemporaries.start.applyAll acts
    let there := { a with store := a.store.setRoot (pl "obj").root (some (.owned (arrV zs))), history := valid }
    (takeActs vs st [.readThrough "e" "b" []] there v).isSome

#guard through [1, 2] [rootOf "x", rootOf "b", rootOf "r"] == some true
#guard through [5, 6] [rootOf "x", rootOf "b", rootOf "r"] == some false
#guard through [1, 2] [rootOf "x"] == some false

end FoundReads
