module

public import Whitefoot.ReadProgram.InventoryNames
public import Whitefoot.ReadProgram.ReaderLinks
public import Whitefoot.ReadProgram.AcceptedSignatures

@[expose] public section

namespace Kernel.ReadProgram

attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- TYPE-6 covers the inventory of the same projection used for execution,
including declarations with no calls and the structs of result lists. -/
theorem acceptedNames (ok : (reader g std).Accepts p) :
    Laws.DistinctNames (project g p).input := by
  obtain ⟨built,outer,_⟩ := parallelSource (projected ok).1
  unfold Parallel.input
  rw [outer,built]
  exact checkedNames (fun _ mem => inventory_clean ok mem) _

/-- Constant lookup uses the projected table even for a rewritten binder. -/
theorem acceptedConstantNames (_ok : (reader g std).Accepts p) :
    ∀ x, ((project g p).input.consts x).isSome = true →
      ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&'] :=
  programConstNames (project g p).built (project g p).outer (project g p).code.base.params

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.acceptedNames
#print axioms Kernel.ReadProgram.acceptedConstantNames
