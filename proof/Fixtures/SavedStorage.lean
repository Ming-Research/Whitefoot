import Fixtures.SavedPlaces
import Fixtures.HeaderPartsPlaced
import Fixtures.HeaderFactsTesting

/-!
# Slots and payloads named by a saved reference [REF-1, REF-4, STATE-5]

These instances supply the acts, layout and arrival directly. Each checks the
places of the holder in the header's own version with the same judgment as the
whole programs in `SavedPlaces`.
-/

namespace SavedStorage

open Kernel RelProbe StateProbe StateCounter
open StateCounter.EqualExtents (machine storage refTy slot)

/-- The second page, the second segment or all the segments. Check the
selector against the store before asking about the header's version. -/
def run (pages : Bool) (sel : Capture) (step : RangeStep) (indices : List Nat) : Bool :=
  let σ := TerminalIndex.env pages
  let data := if pages then TerminalIndex.full else storage 7
  let held := RangeChoice.cap "xs" indices
  let count := Int.ofNat indices.length
  let a : ArrivalAt σ := { entry := machine.entry, history := [rootOf "r"], took := machine.took,
    place := machine.place, store := storeOf [("xs", .owned data), ("r", held)] }
  let v := val machine [] [("run", held), ("size", o count)]
  let base := ({} : State σ).applyAll
    [.lit "data" data T.wordStorage, .declare "xs" "xs" "data" "xs0", .lit "one" (u 1) u64]
  let acts : List (Act σ) :=
    [.formRange "run" "size" "xs" [] refTy sel (lit count), .declare "r" "r" "run" "binding"]
  let st := base.applyAll acts
  let h : HeaderInfo := { name := "H", writes := [("r", { path := [] })], summaries := [("r", [runOf "xs" step])] }
  let ps := SavedPlaces.placesAt st st h v a
  base.actsFormed acts && h.describesInput st && rangeAt σ base v a "run" "xs" [] refTy sel (lit count) &&
    !indices.isEmpty && ps.map (·.placed) == List.replicate indices.length true

#guard run true (.page "one") .page [2, 3]
#guard run false (.segment "one") .segment [1]
#guard run false .all .segAll [0, 1]

/-- The first two logical elements of a full ring with head 2 have physical
slots 2 and 0. The header knows only a prefix, so it saves the place. -/
def ring (i k : Nat) : Bool :=
  let σ := { cx with toRelSetting := HeaderFactsTesting.Windows.rel .ring }
  let data := HeaderFactsTesting.Windows.window [5, 6, 7] 3 2
  let held := Held.ref (slot k)
  let a : ArrivalAt σ := { entry := machine.entry, history := [rootOf "r"], took := machine.took,
    place := machine.place, store := storeOf [("xs", .owned data), ("r", held)] }
  let v := val machine [] []
  let st := ({} : State σ).applyAll
    [.lit "data" data (T.arr u64), .declare "xs" "xs" "data" "xs0", .lit "i" (u (Int.ofNat i)) u64,
     .form "item" "xs" [.index "i"] (T.ref u64) none, .declare "r" "r" "item" "binding"]
  let l : HeaderLoc := { root := "xs", steps := [], cover := true }
  let h : HeaderInfo := { name := "H", writes := [("r", { path := [] })], summaries := [("r", [l])] }
  h.describesInput st && sameHeld (contentIn (evalAll σ v st) "binding") (some held) &&
    (SavedPlaces.placesAt st st h v a).map (·.placed) == [true]

#guard ring 0 2 && ring 1 0 && !ring 1 1

open HeaderPartsPlaced

/-- Keep the location and the chosen target. Change just the slot in the
store, or the variant in the version. Both variants put the array at the
same physical offset. -/
def placed {σ : StateSetting} (c : Case σ) (g : Held) (q : Place) (version : Owned) : Bool :=
  let a := c.arrival g c.before
  let v := c.valued g c.before
  let w := c.loop.atArrival c.entering c.entering a v (c.loop.indexValues c.entering v)
  let t := c.loop.target (headerBases c.entering c.loop) "p" c.loc
  let w := { w with base := fun x => if x == "entry w^" then some version else w.base x }
  (SavedPlaces.judge (headerSummaries c.entering c.loop) w "p" c.loc t g q).placed

def slotAt (q : Place) : Bool :=
  placed slice (.range (cell.below [1]).run [q]) q slice.before

def variant (tag : Nat) : Bool := placed (payload 1) (reference leaf) leaf (tree tag 2)

#guard slotAt (item 1 cell) && !slotAt (item 0 (item 1 cell))
#guard variant 1 && !variant 0

-- Reverse the negative expectations in this trial.
#eval SavedPlaces.expect (SavedPlaces.controls.flatMap fun (label, source, alter) =>
  match SavedPlaces.placesAlong source alter with
  | .error e => [s!"{label}: {e}"]
  | .ok ps =>
    let rejected := (ps.filter (!·.placed)).length
    if rejected == 0 then [] else [s!"{label}: {rejected} of {ps.length} places not named"])
#guard slotAt (item 0 (item 1 cell))
#guard variant 0

end SavedStorage
