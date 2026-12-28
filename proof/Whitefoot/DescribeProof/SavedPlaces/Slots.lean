import Whitefoot.DescribeProof.SavedPlaces.Slice
import Whitefoot.DescribeProof.HeldReferences.Settle

/-!
# Reading a slot below a saved place [REF-4]

The store uses physical addresses. A projected parameter starts instead
with an index into its entry capture. Relate the two before asking for
space at a slot, so only the formal's version can need a separate bound.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.NamedPlaces StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root ev : String}

/-- The current value under a root is the store viewed from the
places of the entry capture, even after the parameter was rebound. -/
theorem root_storeView (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    (ver : S.rootVer root = some ev) :
    ownedOf (rootContent S a root) = storeView (S.projectionOf root) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) a.store := by
  have mem : (root, ev) ∈ S.roots := mem_of_lookup _ ver
  unfold rootContent
  rw [cover.2.1]
  cases formal : S.formal? root with
  | none =>
    have proj : S.projectionOf root = none := by unfold State.projectionOf; rw [formal]; rfl
    rw [proj]
    obtain ⟨p, pos, _⟩ := cover.2.2.2.1 (root, ev) mem
    change a.place root = some p at pos
    rw [pos]
    change ownedOf (a.store.get? p) = ownedAt a.store p
    unfold ownedAt
    cases a.store.get? p with
    | none => rfl
    | some g => cases g <;> rfl
  | some d =>
    obtain ⟨p, g, ty, pos, value, _, typed⟩ := formal_captured cover mem formal
    have captured := (capture_held cover rooted mem formal).symm.trans value
    rw [projection_of_formal formal, pos]
    dsimp only
    rw [captured, Option.bind_some]
    cases g with
    | owned => cases typed
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨mode, eq⟩, _⟩ := typed
      subst q
      rw [Option.isNone_iff_eq_none.1 mode]
      cases h : captureContents a.store (.ref p ks) with
      | none =>
        change ownedAt a.store p = none at h
        exact h.symm
      | some y =>
        change ownedAt a.store p = some y at h
        exact h.symm
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      rw [typed.1.1.1, ite_eq_left rfl]
      change some (projectRange a.store es) =
        (contentIn (evalAll σ v S) d.capture).bind (captureContents a.store)
      rw [value]
      rfl

/-- For an ordinary root, the current version supplies exactly the
store's content, including when the whole root is vacant. -/
theorem ordinary_content (cover : CoversUnder σ S a v) (ver : S.rootVer root = some ev)
    (ordinary : S.formal? root = none) :
    contentValue (evalAll σ v S) ev = ownedOf (rootContent S a root) := by
  obtain ⟨p, pos, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  change a.place root = some p at pos
  dsimp only at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  unfold rootContent contentValue
  rw [ordinary, pos, Option.bind_some, ← agree.1]
  cases a.store.get? p with
  | none => rfl
  | some g => cases g <;> rfl

theorem slotsPresent_of_store (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {base : RunBase} {es : List Place} {ty : σ.Ty}
    (physical : ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      Stands (ownedAt a.store base.toPlace) (σ.toRelSetting.slotPath ty k))
    (older : ∀ d, S.formal? root = some d → ∀ x, S.rootVer root = some x → ∀ q,
      LandsFrom (S.projectionOf root) (v.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ v S))) base.toPlace q →
      ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      ∀ y, contentValue (evalAll σ v S) x = some y →
        Stands (y.at? q) (σ.toRelSetting.slotPath ty k)) :
    SlotsPresent S v a root base es ty := by
  intro x ver q lands k mem y hy
  have store : some y = ownedOf (rootContent S a root) → Stands (y.at? q) (σ.toRelSetting.slotPath ty k) := by
    intro same
    have h := landed_content lands a.store
    rw [← root_storeView cover rooted ver, ← same, Option.bind_some] at h
    rw [h]
    exact physical k mem
  rcases List.mem_cons.1 hy with now | actual
  · cases formal : S.formal? root with
    | none => exact store (now.trans (ordinary_content cover ver formal))
    | some d => exact older d formal x ver q lands k mem y now.symm
  · exact store (List.mem_singleton.1 actual)

end Kernel.DescribeProof.SavedPlaces
