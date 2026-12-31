module

import all Whitefoot.LayoutSearch
public import Whitefoot.TypeProof.Domains
public import Whitefoot.LayoutSearch

/-! # Recorded paths are dependency paths (TYPE-2 condition 4)

`route` returns the reverse path that `saturate` stored with the
destination. Every stored path is a dependency path from the start,
since `frontier` extends a path only along an arc. Field retention
(#1562) and the obstruction law of the search (#1563) both read it. -/

@[expose] public section


namespace Kernel.L3.LayoutSearch

private theorem saturate_keeps {inv : Inventory} {P : DeclId × List DeclId → Prop}
    (step : ∀ v prev w, P (v, prev) → Arc inv v w → P (w, v :: prev)) (rs : Routes) :
    (∀ a ∈ rs, P a) → ∀ a ∈ (saturate inv rs).val, P a := by
  refine saturate.induct (inv := inv)
    (motive := fun rs => (∀ a ∈ rs, P a) → ∀ a ∈ (saturate inv rs).val, P a) ?_ ?_ rs
  · intro rs hn start a ha
    unfold saturate at ha
    split at ha
    · exact start a ha
    · rename_i r hs
      cases hn.symm.trans hs
  · intro rs r hs ih start a ha
    have new : P r := by
      obtain ⟨⟨v, prev⟩, hv, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hs)
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      exact step v prev w (start _ hv) hw
    unfold saturate at ha
    split at ha
    · rename_i hn
      cases hn.symm.trans hs
    · rename_i r' hs'
      cases hs.symm.trans hs'
      refine ih (fun b hb => ?_) a ha
      rcases List.mem_cons.mp hb with e | hb
      · rw [e]
        exact new
      · exact start b hb

/-- The path `route` returns leads back along dependency arcs. -/
theorem route_dependencyBack {inv : Inventory} {x y : DeclId} {path : List DeclId}
    (h : route inv x y = some path) : DependencyBack inv x path y := by
  unfold route at h
  obtain ⟨⟨v, prev⟩, get, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  have hv := List.find?_some get
  have hvy : v = y := eq_of_beq hv
  subst hvy
  exact saturate_keeps (P := fun a => DependencyBack inv x a.2 a.1)
    (fun _ _ _ hp arc => ⟨arc, hp⟩) [(x, [])]
    (fun a ha => by
      rw [List.mem_singleton] at ha
      subst ha
      exact (rfl : x = x))
    _ (List.mem_of_find?_eq_some get)

end Kernel.L3.LayoutSearch
