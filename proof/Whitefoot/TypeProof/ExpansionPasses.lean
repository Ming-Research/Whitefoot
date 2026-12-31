module

public import Whitefoot.TypeProof.ExpansionCover
public import Whitefoot.TypeProof.Interfaces

/-! # The limit in a passing unit

Each module's check has the limit as a judgment, so a unit that passes gives
every module the premises that the bound on its input's instances takes. -/

@[expose] public section


namespace Kernel

open L3.ExpansionLimit

theorem expansionLimitPasses : ExpansionLimitPasses := by
  intro pr l3 sel p u h m hm
  have passed := ((L3.ModuleInput.checked h).modules m hm).2
  have recursion : L3.WrittenGraph.faults
      (L3.WrittenGraph.build pr l3 (L3.ModuleInput.read p m).program [m]) m = [] := passed.clean.recursion
  have none_reported := passed.expansion
  unfold reports at none_reported
  rw [recursion] at none_reported
  simp only [List.isEmpty_nil, ↓reduceIte] at none_reported
  cases reads : readsRefusal pr l3 p m with
  | some r => simp [reads] at none_reported
  | none =>
    cases own : moduleRefusal pr l3 p m with
    | some r => simp [reads, own] at none_reported
    | none => exact ⟨rfl, rfl⟩

theorem passingModulesBounded : PassingModulesBounded := by
  intro pr l3 sel p u m cs ds passes hm
  dsimp only
  intro constants preludes fits
  obtain ⟨own, reads⟩ := expansionLimitPasses pr l3 sel p u passes m hm
  obtain ⟨_, sources, few, all⟩ := expansionCoversInstances pr l3 p m cs own reads constants fits
  obtain ⟨found, bounded, each⟩ := expansionBoundsPrelude pr l3 p m ds preludes sources all
  exact ⟨sources, few, all, found, bounded, each⟩

end Kernel
