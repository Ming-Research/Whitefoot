module

public import Whitefoot.ThirdCaseProof.Selection
public import Whitefoot.ThirdCaseProof.Binding

@[expose] public section

namespace Kernel.HeapCase
open Modules

def firstReport : Select := fun xs => xs.head?.map (·.2)

private theorem firstReport_none (xs : List (Modules.Stage × Rejection)) :
    firstReport xs = none ↔ xs = [] := by
  cases xs <;> simp [firstReport]

/-- One completed, accepting walk suffices for all diagnostic choices. -/
theorem modules_iff : ThirdCaseModules ↔ ∃ fuel, verdict fuel firstReport = .accept := by
  constructor
  · rintro ⟨fuel, accepts⟩
    exact ⟨fuel, accepts firstReport firstReport_none⟩
  · rintro ⟨fuel, accepts⟩
    refine ⟨fuel, fun sel valid => ?_⟩
    have same : ∀ xs, firstReport xs = none ↔ sel xs = none :=
      fun xs => (firstReport_none xs).trans (valid xs).symm
    exact (check_accept_iff same moduleParams fuel (chapter6Judgments moduleParams types)
      instances supplied (program.typed moduleParams types)).mp accepts

end Kernel.HeapCase
