import Fixtures.CallPremises

/-!
# The second exchange write belongs to its own prefix [OP-11]

Both invocations use identical acts. A valuation from another execution
can still select one target and give a value of the right type.
-/

namespace StateCounter.ExchangePrefix

open Kernel RelProbe StateProbe CallPremises

private def slot (i : Nat) : Place := { pl "xs" with path := Layout.slotPath i }

private def middle (i j : Int) :
    Option (State (elements true) × ArrivalAt (elements true) × SValuation) := do
  let acts := exchange true
  let before := acts.take (acts.length - 2)
  before.foldlM taken (exchanging i j)

/-- Keep the first arrival and substitute only the valuation at the cut.
Report the destination and saved value even when coverage fails. -/
private def observe (i j k l : Int) : Option (Place × Held × Bool) := do
  let (st, a, _) ← middle i j
  let (_, _, v) ← middle k l
  let acts := exchange true
  let .through ref path (.value name) _ ← acts[acts.length - 2]? | none
  let memo := evalAll (elements true) v st
  let [t] := (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo) | none
  let q ← throughPlace (elements true) st v a.store ref t path
  let x ← contentIn memo (st.canon name)
  return (q, x, WriteGaps.coveredBy st a v)

#guard observe 0 2 0 2 == some (slot 2, .owned (u 7), true)
#guard observe 0 1 0 1 == some (slot 1, .owned (u 7), true)
#guard observe 1 2 1 2 == some (slot 2, .owned (u 8), true)
-- Same saved value, wrong destination.
#guard observe 0 2 0 1 == some (slot 1, .owned (u 7), false)
-- Same destination, wrong saved value.
#guard observe 0 2 1 2 == some (slot 2, .owned (u 8), false)

end StateCounter.ExchangePrefix
