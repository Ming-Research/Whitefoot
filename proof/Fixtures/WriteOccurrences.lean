import Whitefoot.CallProof.WriteOccurrences
import Whitefoot.PhysicalReading

/-! # Repeated events in a turn and repeated keys in a view [PAR-1] -/

namespace WriteOccurrences
open Kernel Kernel.CallProof

private def put : Event :=
  ⟨[], .access { kind := .write, place := .binding ([], 0) "p" }, [], false⟩

private def takeRoot : Event :=
  ⟨[], .access { kind := .consume, place := .binding ([], 0) "p" }, [], false⟩

-- Synthetic trace. The old event is outside the step. The free is
-- inside it but has no access ordinal.
private def history (m : Machine Nat) : Nat → Machine Nat
  | 0 => { m with trace := #[put] }
  | _ => { m with trace := #[put, takeRoot, put, ⟨[], .free 1, [], false⟩, put] }

example (m : Machine Nat) : accessOrdinal (history m 0) (history m 1) 2 = 1 := rfl
example (m : Machine Nat) : accessOrdinal (history m 0) (history m 1) 4 = 2 := rfl
example (m : Machine Nat) : accessOrdinal (history m 0) (history m 1) 4 ≠ 1 := by
  change 2 ≠ (1 : Nat)
  decide

example {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
    {p t i : Nat} {e : Event} {a : Access} (run : RunTo c env ms p) (lt : t < p)
    (turn : AtTurn ms t i e) (kind : e.kind = .access a) :
    ∃ x st, MadeAt ms t (accessOrdinal (ms t) (ms (t+1)) i) e.strand x a ∧
      (ms t).strand? e.strand = some st ∧ st.origin = e.origin :=
  turn.made_indexed run lt kind

private def cell : FootAccess Nat :=
  { use := .opWrite 0 "add" true true, place := some 0 }

private def sharedKey : SiteView Nat :=
  .loop { accesses := [{ use := .write, place := some 0 }, cell] }

example : Physical.Ordinary sharedKey 0 0 0 := fun _ _ _ _ _ => Nat.zero_le _

example {r : List (CellPlaces × Place)} {p x : Place} (copy : CopyRoot x.root) :
    ¬ Physical.Image r (Physical.Ordinary sharedKey 1 0 0) p x := by
  intro image
  cases image with
  | plain outside => exact outside copy
  | copy allowed _ _ _ _ _ =>
    exact Nat.not_succ_le_self 0 (allowed cell (by simp [sharedKey, SiteView.member]) rfl 0 rfl)

end WriteOccurrences
