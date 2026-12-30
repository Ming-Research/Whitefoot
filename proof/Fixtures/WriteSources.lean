import Whitefoot.CallProof.WriteSources

/-! # Keep declared writes distinct at the same supplied parameter [PAR-1] -/

namespace WriteSources
open Kernel Kernel.CallProof Kernel.Prelude

private def appendRow : EffRow :=
  [{ cat := .writes, root := "window", steps := [.measure "len"] },
   { cat := .writes, root := "window", steps := [.part .next] }]

private def len : RowRegion := { path := [], selection := .measure "len" }
private def next : RowRegion := { path := [], selection := .window "next" }

example : projectedRow appendRow = some [(true, "window", len), (true, "window", next)] := rfl
example : projectedWrite appendRow 1 "window" next := by decide
example : ¬ projectedWrite appendRow 0 "window" next := by decide
example : ¬ projectedWrite appendRow 1 "value" next := by decide
example : ¬ projectedWrite appendRow 1 "window" len := by decide
example : ¬ projectedWrite [{ cat := .reads, root := "window", steps := [.part .next] }]
    0 "window" next := by decide

example {effects : List (Bool × String × RowRegion)} (h : projectedRow appendRow = some effects) :
    effects[1]? = some (true, "window", next) :=
  projectedWrite_at h (by decide)

end WriteSources
