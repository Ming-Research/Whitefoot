module

public import Whitefoot.SiteTypes
public import Whitefoot.CarriedLimitProofs
public import Whitefoot.ChapterSettingProof.Parts

/-! # The carried list used at an overlap site -/

@[expose] public section


namespace Kernel.SiteTypes

variable (d : SiteTypes) (inp : CarryInputs d.base) (t : MT)

theorem sameTypes : SameTypes d.base :=
  fun a b => (MT.same_iff a b).mp

theorem covered (h : d.covers inp t = true) :
    Closed d.base inp ∧ t ∈ inp.instances := by
  have found : ∀ u : MT, (inp.instances.any fun v => v.same u) = true → u ∈ inp.instances := by
    intro u hu
    obtain ⟨v, hv, eq⟩ := List.any_eq_true.mp hu
    exact (MT.same_iff v u).mp eq ▸ hv
  obtain ⟨root, children⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨?_, fun u => (MT.same_iff u u).mpr rfl⟩, found t root⟩
  intro u hu s hs
  exact found s.ty (List.all_eq_true.mp (List.all_eq_true.mp children u hu) s hs)

/-- Every admitted list has exactly the order and contents of INV-2.
The unpruned list appears only in the proof. -/
theorem checked_list {xs : List (Lifted MT)} (h : d.checked inp t = some (.ok xs)) :
    WithinCarryLimit d.base inp t ∧ xs = carried d.base inp t := by
  unfold checked at h
  split at h
  · rename_i hc
    obtain ⟨cl, mem⟩ := d.covered inp t hc
    dsimp only at h
    split at h
    · cases h
    · rename_i ok
      cases h
      exact ⟨(carryLimitDecides d.base inp t d.sameTypes cl mem).1.mp ok,
        prunedListSame d.base inp t d.sameTypes cl mem⟩
  · cases h

/-- The failure identifies the first excess and retains its distinct ways. -/
theorem checked_excess {r : CarryLimit.Refusal MT} (h : d.checked inp t = some (.error r)) :
    CarryExcess d.base inp t r.item ∧ Ways d.base inp t r.item.owner r.ways ∧
    r.paths.length = carryFactor * r.ways + 1 ∧ r.paths.Nodup := by
  unfold checked at h
  split at h
  · rename_i hc
    obtain ⟨cl, mem⟩ := d.covered inp t hc
    dsimp only at h
    split at h
    · rename_i no
      cases h
      obtain ⟨excess, ways, count, distinct, _⟩ :=
        (carryLimitDecides d.base inp t d.sameTypes cl mem).2 _ no
      exact ⟨excess, ways, count, distinct⟩
    · cases h
  · cases h

/-- Sharing the list at an instance preserves both its order and the
distinction between instances with different arguments. -/
theorem byInstance_eq : d.byInstance = d.carries := by
  funext u
  unfold byInstance
  try dsimp only
  split
  · rename_i key items found
    have hit := List.find?_some found
    have same : key = u := (MT.same_iff key u).mp hit
    obtain ⟨v, _, made⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
    subst u
    rfl
  · rfl

end Kernel.SiteTypes
