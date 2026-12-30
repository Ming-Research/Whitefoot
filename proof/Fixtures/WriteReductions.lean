import Whitefoot.CallProof.WriteReductions

/-! # A scalar reduction with no supplied contribution [PAR-4] -/

namespace WriteReductions
open Kernel Kernel.CallProof

variable {P : Type} {m n : Machine P} {s : StrandId} {r : StrandReach}
  {p : Place} {v : Owned} {combine : Owned → Owned → Owned}

example (record : m.record = true)
    (step : reduceCell m s r [] ⟨0, [], p, .op v combine⟩ = .ok n) :
    StepUses.Lists m n [.access { kind := .read, place := p.redirectBy r.redirect },
      .access { kind := .write, place := p.redirectBy r.redirect }] :=
  reduction_events record step

example (record : m.record = true)
    (step : reduceCell m s r [] ⟨0, [], p, .mark v⟩ = .ok n) :
    StepUses.Lists m n [] :=
  reduction_events record step

example {children : List ActId} {part : CellPart}
    (record : m.record = true) (step : reduceCell m s r children part = .ok n)
    (op : part.family = .op v combine) :
    (stepAccesses m n)[children.length + 1]?.map Prod.snd =
      some { kind := .write, place := part.cell.redirectBy r.redirect } :=
  reduction_write_at record step op

end WriteReductions
