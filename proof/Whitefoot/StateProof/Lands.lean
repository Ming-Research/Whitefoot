module

public import Whitefoot.StateProof.Writes
public import Whitefoot.StateProof.Selections

/-! # Identifying a place by its path in a root version [REF-1] -/

@[expose] public section

namespace Kernel.StateProof.SavedInput

variable {q : Path} {σ : StateSetting} {projection : Option String} {base : Option Place}
  {parent : Option Held} {p z : Place}

theorem lands_unique (h : LandsFrom projection base parent p q) (h' : LandsFrom projection base parent z q) :
    p = z := by
  cases projection with
  | none =>
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := h'
    obtain rfl := Option.some.inj (hb.symm.trans hc)
    rfl
  | some _ =>
    obtain ⟨b, es, ks, i, e, tail_, hp, he, rfl, rfl⟩ := h
    obtain ⟨b', es', ks', i', e', tail', hp', he', eq, rfl⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (hp.symm.trans hp'))
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain rfl := Option.some.inj (he.symm.trans he')
    rfl

theorem landsFrom_of {S : State σ} {memo : List (String × Option Held)} {p0 : Place} {root : String}
    (h : Writes.Lands S memo p0 root p q) :
    LandsFrom (S.projectionOf root) (some p0) ((S.projectionOf root).bind (contentIn memo)) p q := by
  unfold Writes.Lands at h
  cases proj : S.projectionOf root with
  | none =>
    rw [proj] at h
    exact ⟨p0, rfl, h⟩
  | some c =>
    rw [proj] at h
    exact h

end Kernel.StateProof.SavedInput
