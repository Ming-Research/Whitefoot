import Fixtures.NestedSteps

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

theorem formedAt : PrefixAt 2 := by
  let empty : Watch := fun _ _ _ => False
  have start : Checked subject env (machine 0) (ledger 0) ⟨fun _ => False, fun _ => False⟩ :=
    .start ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  have array := start.step (runs (i := 0) (by decide +kernel)) empty (fun _ h => False.elim h)
  refine advance (i := 1) (act := parent) array (by decide +kernel) (by decide +kernel) ?_ ?_
  · refine RowChange.form parent r a (homes 2) [.index arrayCell (.at 1)] (.ref slot) [base]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    have owned : owner (focus 2) a = parent := by decide +kernel
    change Operands _ (.ref (Place.binding (owner (focus 2) a) a)) _ _ _
    rw [owned]
    exact .cons (.index base [] arrayCell directSubscript 1 2 0 2 rfl (by decide +kernel)
      (by decide) rfl) (.nil _)
  · exact .supplied 2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem carry {i : Nat} {act : ActId} (old : PrefixAt i)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (before : matchesAt i act = true) (after : matchesAt (i+1) act = true)
    (quiet : rebound (machine i) (machine (i+1)) (.binding act r) = false)
    (read : (machine (i+1)).store.root? (.binding act r) = (machine i).store.root? (.binding act r))
    (kept : descriptor (machine (i+1)).store base = descriptor (machine i).store base)
    (same : owner (focus i) a = owner (focus (i+1)) a) : PrefixAt (i+1) := by
  exact advance old ok after (.kept (req i act) (homes (i+1)) (prior before) quiet read same)
    (.kept (word i) kept)

end NestedSelection
