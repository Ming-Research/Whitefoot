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

namespace StateCounter.ExchangePrefix

open Kernel RelProbe StateProbe CallPremises

-- Reuse the value read from p in a second binding. The list of
-- holders is independent of which bindings the history keeps live.
private def aliases (history : List Root) (input := false) : Option (Nat × Bool × Bool) := do
  let (initial,a,v) := exchanging 0 2
  let read := initial.perform (.read "saved" "p" [])
  let st := read.perform (.declare "alias" "alias" "saved" "bound")
  let s ← a.store.put (pl "alias") (some (.ref (pl "xs")))
  let arrival := { a with store := s, history := history }
  guard (WriteGaps.coveredBy st arrival v)
  if input then return ((st.holdersOf "saved").length,referenceValid st arrival v "saved",
    formalValid st arrival "p^")
  let acts := exchange true
  let (mid,b,w) ← (acts.take (acts.length - 2)).foldlM taken (st,arrival,v)
  let .through ref _ _ _ ← acts[acts.length - 2]? | none
  let final := (acts.drop (acts.length - 2)).foldlM taken (mid,b,w)
  return ((mid.holdersOf ref).length, referenceValid mid b w ref,
    (final.bind fun y => y.2.1.store.get? (pl "xs")) == exchanged 0 2)

#guard aliases [rootOf "p",rootOf "alias"] == some (2,true,true)
#guard aliases [rootOf "p"] == some (2,true,true)
-- A live alias alone passes the holder test but cannot replace
-- the formal parameter in the attribution of a write.
#guard aliases [rootOf "alias"] true == some (2,true,false)
#guard (aliases [rootOf "alias"]).isNone
#guard aliases [] true == some (2,false,false)
#guard (aliases []).isNone

-- After both writes the copy counts as valid while a binding of it is, and no longer
-- once both have ended. It has been held, so it is no temporary.
private def afterBoth (history : List Root) : Option (Bool × Bool) := do
  let (initial, a, v) := exchanging 0 2
  let read := initial.perform (.read "saved" "p" [])
  let st := read.perform (.declare "alias" "alias" "saved" "bound")
  let s ← a.store.put (pl "alias") (some (.ref (pl "xs")))
  let arrival := { a with store := s, history := [rootOf "p", rootOf "alias"] }
  let (final, b, w) ← (exchange true).foldlM taken (st, arrival, v)
  return (referenceValid final { b with history := history } w "saved",
    final.temporaryReference (final.canon "saved"))

#guard afterBoth [rootOf "p"] == some (true, false)
#guard afterBoth [rootOf "alias"] == some (true, false)
#guard afterBoth [] == some (false, false)

end StateCounter.ExchangePrefix
