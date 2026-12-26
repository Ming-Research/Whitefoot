import Whitefoot.TypeProof.CopiedWhole

/-!
# A table that lets a window be copied

`OwnershipPremises.copied` asks that a value of a copied type of a place has
every part. A runtime `Slots` value of capacity 1 and length 0 has an empty
slot. A type table that said such a value is copied would give a read of it a
value the acts need not have, so the premise refuses that table. The draft's
table says `Slots` has no copy (`copiedPlacesWhole`).
-/

namespace CopiedWholeCounterexample

open Kernel

/-- The draft's cells, but with every type copied. -/
def table : TypeCells Ty :=
  { L3.actualCells ⟨Prelude.decls⟩ (fun _ => none) with copy := fun _ => true }

def slots : Ty := Ty.prelude "Slots" [Ty.u64]

/-- Capacity 1 and no element. -/
def empty : Owned :=
  .agg false 0 (.full (.int 64 false 0) (.full (.int 64 false 1) (.full (.int 64 false 0)
    (.full (.agg false 0 (.vacant .nil)) .nil))))

theorem fits : fitsTy table slots empty = true := by decide +kernel

theorem not_whole : ¬ CopiedWhole table slots := fun whole =>
  absurd (whole rfl empty fits) (by decide)

/-- A body with a place of the type refuses the table. -/
theorem refused {b : Body Ty} (named : b.consts = [("c", slots)]) : ¬ CopiedPlacesWhole table [b] := by
  intro premise
  refine not_whole (premise b (by simp) ⟨.constant "c", []⟩ slots ?_)
  simp [Body.placeTy, named, stepsTy]

/-- The draft's table gives the type no copy. -/
theorem kept_out : (L3.actualCells ⟨Prelude.decls⟩ fun _ => none).copy slots = false := by decide +kernel

end CopiedWholeCounterexample
