module

public import Whitefoot.Places
public import Whitefoot.RootNames

/-!
# Selections under other names [REF-1]

A selection holds machine places, so it is given the other names of their
roots as a value is (`Held.renamed`).
-/

@[expose] public section


namespace Kernel.MemberSelections

def renamed (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (Place.renamed g))

theorem renamed_id (x : Sel) : renamed id x = x := by
  cases x with
  | one p => rfl
  | elems b es =>
    show Sel.elems b (es.map id) = _
    rw [List.map_id]

end Kernel.MemberSelections

namespace Kernel

/-- Where every name already belongs to the activation, no root changes its
name. -/
theorem swapOwner_same (act : ActId) (owner : String → ActId) (own : ∀ x, owner x = act) :
    swapOwner act owner = id := by
  funext r
  cases r with
  | binding a n =>
    by_cases h : a = act
    · simp [swapOwner, own, h]
    · simp [swapOwner, own, h]
  | _ => rfl

end Kernel
