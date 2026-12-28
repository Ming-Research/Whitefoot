import Fixtures.StateCounterexamples

/-!
# A referent the state observes nothing of, taken away by the loop

`q` refers to an array of pairs, and `p` to the array's second pair. The function's row
writes `q` and names no part of `p`, and no clause reads `p`, so no call compares the
two arguments [EFF-5]. The loop vacates the second pair through `q`. The states before
and after cover their arrivals, and the header the later one, but the referent of `p`
has a value before and none after. `UnwrittenKept` asked that a referent keep its
presence unless the loop replaces its binding. It asks that now only where the state
observes something of the referent.

This shows what the states say of the two arrivals. No program is run here.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace UnobservedReferent

open VacatedSlot (arr ty)

def full : Owned := arr [some (pairV 1 2 3), some (pairV 4 5 6)]
def vacated : Owned := arr [some (pairV 1 2 3), none]

/-- The state at entry of a function that observes `q`, and `p` where `both`. -/
def entering (both : Bool) : Cx :=
  let st := stateAtEntry cx (sigOf [("q", T.ref ty, true), ("p", T.ref T.pair, true)])
  { st with known := st.known.map fun (r, d) =>
      (r, if r == "q^" || both then { d with reads := [{ path := [] }] } else d) }

def h : HeaderInfo := { name := "L", writes := [("q^", { path := [] })] }
def next (both : Bool) : Cx :=
  (entering both).applyAll [.lit "left" vacated ty, .write "q^" [] (.value "left") "q1"]

def element : Place := (pl "obj").below [3, 1]
def at_ (w : Owned) : ArrivalAt cx :=
  let refs := [("q", Held.ref (pl "obj")), ("p", .ref element)]
  { store := storeOf (("obj", .owned w) :: refs), entry := storeOf (("obj", .owned full) :: refs),
    history := ([] : List Root), took := fun _ => none
    place := fun r => some (if r == "q^" then pl "obj" else if r == "p^" then element else pl r) }
def v (w : Owned) : SValuation :=
  val (at_ w) [("entry q^", full), ("entry p^", pairV 4 5 6)]
    [("&q", .ref (pl "obj")), ("&p", .ref element), ("L q^", .owned w)]

#guard [false, true].all fun both =>
  (entering both).WellFormed && (next both).WellFormed && h.formedIn (entering both) [next both] &&
    h.keptByNexts (entering both) [next both] && !h.replacesBinding "p^"
#guard (captureContents (at_ full).store (.ref element)).isSome
#guard (captureContents (at_ vacated).store (.ref element)).isNone

-- Where the state observes nothing of `p`, each state covers its arrival.
#guard covers (entering false) (at_ full) (v full) && covers (next false) (at_ vacated) (v vacated)
#guard covers (header cx never (entering false) h) (at_ vacated) (v vacated)
-- Where it observes the pair, no state after the write covers the arrival without it.
#guard covers (entering true) (at_ full) (v full) && contentBad (next true) (at_ vacated) (v vacated)

end UnobservedReferent

end StateCounter
