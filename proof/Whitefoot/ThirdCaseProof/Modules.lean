module

public import Whitefoot.ThirdCaseProof.Selection
public import Whitefoot.ThirdCaseProof.Entry
public import Whitefoot.ThirdCaseProof.Judgments

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

private theorem concrete : verdict 64 firstReport = .accept := by
  refine (congrArg (fun p : Program => check moduleParams 64 firstReport (chapter6Judgments moduleParams types)
    instances supplied (p.typed moduleParams types)) projected_eq).trans ?_
  change check moduleParams 64 firstReport (chapter6Judgments moduleParams types) instances supplied typedProgram = _
  unfold check
  rw [boundUnit_eq]
  have front : ((namedEntries typedProgram).filterMap (entryFunctionFailure typedProgram)).map
      (fun r => (Stage.resolution, r)) = [] := rfl
  have names : namedEntries typedProgram = [entry] := rfl
  have initial := ownModules
  unfold moduleReports at initial
  simp only [front, initial]
  rw [names]
  change composeEntries moduleParams 64 firstReport (chapter6Judgments moduleParams types)
    instances supplied typedProgram heapUnit [entry] = _
  unfold composeEntries
  have quiet := allModules
  unfold moduleReports at quiet
  rw [quiet]
  have ended := reachableFunctions.2
  have empty := inspected
  unfold entryWalk at ended empty
  simp [ended, empty, firstReport]

theorem modules : ThirdCaseModules := by
  refine ⟨64, fun sel valid => ?_⟩
  have same : ∀ xs, firstReport xs = none ↔ sel xs = none := by
    intro xs
    rw [valid xs]
    cases xs <;> simp [firstReport]
  exact (check_accept_iff same moduleParams 64 (chapter6Judgments moduleParams types)
    instances supplied (program.typed moduleParams types)).mp concrete

end Kernel.HeapCase
