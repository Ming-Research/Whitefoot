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

example {children : List ActId} {part : CellPart}
    {cells : List Cell} {idx : Nat}
    (record : m.record = true) (step : reduceCells m s r children 0 cells = .ok n)
    (atPart : (joinedParts m.store children 0 cells)[idx]? = some part)
    (op : part.family = .op v combine) :
    part.In cells ∧ ∃ before after prefixEvents,
      reduceParts (m.emit s (familyReads children 0 cells)) s r children
        ((joinedParts m.store children 0 cells).take idx) = .ok before ∧
      reduceCell before s r children part = .ok after ∧
      StepUses.Lists m before prefixEvents ∧
      (stepAccesses m n)[(prefixEvents.filterMap access?).length + (children.length + 1)]?.map Prod.snd =
        some { kind := .write, place := part.cell.redirectBy r.redirect } :=
  joined_write_at record step atPart op

end WriteReductions
