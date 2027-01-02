module

public import Whitefoot.ThirdCaseProof.Selection
public import Whitefoot.ThirdCaseProof.Entry
public import Whitefoot.ThirdCaseProof.Judgments

@[expose] public section

namespace Kernel.HeapCase
open Modules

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

set_option maxHeartbeats 4000000

private theorem concrete : verdict 64 firstReport = .accept := by
  unfold verdict
  rewrite [projected_eq]
  change check moduleParams 64 firstReport (chapter6Judgments moduleParams types) instances supplied typedProgram = _
  unfold check
  rewrite [boundUnit_eq]
  have front : ((namedEntries typedProgram).filterMap (entryFunctionFailure typedProgram)).map
      (fun r => (Modules.Stage.resolution, r)) = [] := rfl
  have names : namedEntries typedProgram = [entry] := rfl
  have initial := ownModules
  unfold moduleReports at initial
  simp only [front, entrySignatures, List.nil_append, initial]
  rewrite [names]
  change composeEntries moduleParams 64 firstReport (chapter6Judgments moduleParams types)
    instances supplied typedProgram heapUnit [entry] = _
  unfold composeEntries
  have quiet := allModules
  unfold moduleReports at quiet
  rewrite [quiet]
  have ended := reachableFunctions.2
  have empty := inspected
  unfold entryWalk at ended empty
  simp [ended, empty, firstReport]

theorem modules : ThirdCaseModules :=
  modules_iff.mpr ⟨64, concrete⟩

end Kernel.HeapCase
