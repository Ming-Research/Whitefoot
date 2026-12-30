import Whitefoot.CallProof.WriteSupplied

/-! # A declared length write and observations of the same word [PAR-1] -/

namespace WriteSupplied
open Kernel Kernel.CallProof

private def length : ComparedPart :=
  { argument := "window", place := (Place.binding ([], 0) "r").below [Layout.len],
    writes := true, declared := some { path := [], selection := .measure "len" } }

example : writingPart length length.place = true := by
  simp [writingPart, length, ov_covers_refl]
example : writingPart { length with contractRead := true } length.place = false := rfl
example : writingPart { length with descriptor := true } length.place = false := rfl
example : writingPart { length with support := true } length.place = false := rfl
example : writingPart { length with declared := none } length.place = false := rfl
example : writingPart { length with writes := false } length.place = false := rfl

end WriteSupplied
