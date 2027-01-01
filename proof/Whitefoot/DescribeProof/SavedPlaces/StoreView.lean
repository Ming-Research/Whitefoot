module

public import Whitefoot.DescribeProof.HeldReferences.FormalCapture
public import Whitefoot.StateProof.Header.HeldLocations

/-! # The store viewed through a root's capture [STATE-2, REF-3] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root ev : String}

/-- Each referent root of the state is read of the capture its parameter
had at the activation's entry. -/
def Captured (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ r k d, (r, k) ∈ S.roots → S.formal? r = some d → contentIn (evalAll σ v S) d.capture = a.capture d

/-- The current value under a root is the store viewed from the
places of the entry capture, even after the parameter was rebound. -/
theorem root_storeView (cover : CoversUnder σ S a v) (caps : Captured S v a)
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
    have captured := (caps root ev d mem formal).symm.trans value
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
      rw [typed.1.1.1.1, ite_eq_left rfl]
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

/-- Where a projected root starts in an entry capture, its slots are
disjoint. This also applies to a reference below one of those slots. -/
theorem capture_apart (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    {root ev : String} (ver : S.rootVer root = some ev) :
    StateProof.SavedInput.Apart (S.projectionOf root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) := by
  intro c hp b es ks value
  obtain ⟨d, formal, _, rfl⟩ := projection_formal hp
  rw [hp] at value
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  exact versionOf_apart (versionOf_of_agreement laws agree) formal value

end Kernel.DescribeProof.SavedPlaces
