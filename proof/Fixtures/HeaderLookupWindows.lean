import Fixtures.HeaderLookup
import Fixtures.HeaderChanges

/-! # Window rows and plain paths in a constructed header

The program fragment lacks a ring layout. Use the machine row's output
and the physical slot expected from the operation, independently of the
symbolic version. Both formal roots denote the same window.
-/

namespace HeaderLookupTesting.Windows

open Kernel StateCounter StateCounter.HeaderChanges RelProbe StateProbe StateProof.WindowChanges

private def σ : StateSetting :=
  { GrownBeside.rings with measurePath := fun _ _ m => (measureWord m).map fun i => [i] }

private def entry : State σ :=
  let s := GrownBeside.rows
  entryRoots σ ⟨s.fn, s.params, s.contract, s.ctx, s.ranges⟩

private def input (root : String) (st : State σ) : State σ :=
  st.applyAll
    [.lit "zero" (u 0) u64, .form "item" root [.index "zero"] (T.ref u64) none,
     .declare "r" "r" "item" "binding"]

private def resolve (old now : Owned) (root : String) (slot : Nat) (changes : List ChangedPlace) : Bool :=
  let ref := Held.ref ((pl "w").below (Layout.slotPath slot))
  let a : ArrivalAt σ :=
    { GrownBeside.arrival now with
      history := [rootOf "r", rootOf "a", rootOf "b"]
      store := storeOf [("w", .owned now), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o 0), ("r", ref)] }
  let v : SValuation :=
    { base := fun k => if k == "entry i" then some (u 0) else some old
      own := fun _ => some (.ref (pl "w")), took := a.took, place := a.place }
  let h : HeaderInfo :=
    { name := "L", writes := ("r", { path := [] }) :: changes.map (fun c => ("b^", c))
      summaries := [("r", [{ root, steps := [.place (.index "*")] }])] }
  let E := input root entry
  let I := input root (entry.applyAll [.lit "post" now (T.arr u64), .write "b^" [] (.value "post") "after"])
  let w := { v with base := fun k => if k == "entry b^" then some now else v.base k }
  (incomingTargets I v "r").length == 1 &&
    inspect E E h w a false .original == [.selected false false true] &&
    inspect E I h v a true .original == [.selected true false true]

/-- Appending through b changes the length but preserves a's slot 3.
Prepending moves the head to 2. Form the new reference through b there. -/
private def rowsAgree : Bool := Id.run do
  let some [back] := (winPlaceBack.eval Layouts.machine [ringTy, Ty.u64] [ring, u 6]).map (·.windows) | return false
  let some [front] := (winPlaceFront.eval Layouts.machine [ringTy, Ty.u64] [ring, u 6]).map (·.windows) | return false
  let changes := argumentChanges "place_front"
  return back == window [u 7, u 8, u 6] 4 3 && front == window [u 6, u 7, u 8] 4 2 &&
    resolve ring back "a^" 3 (argumentChanges "place_back") &&
    resolve ring front "b^" 2 changes &&
    !resolve ring front "b^" 2 (changes.filter fun c => c.word != some "head")

#guard rowsAgree

end HeaderLookupTesting.Windows
