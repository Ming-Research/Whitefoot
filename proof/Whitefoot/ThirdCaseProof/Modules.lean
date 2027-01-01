module

public import Whitefoot.ThirdCaseProof.Selection
public import Whitefoot.ThirdCaseProof.Entry
public import Whitefoot.ThirdCaseProof.Judgments

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

private theorem concrete : verdict 64 first = .accept := by
  refine (congrArg (fun p : Program => check moduleParams 64 first (chapter6Judgments moduleParams types)
    instances supplied (p.typed moduleParams types)) projected_eq).trans ?_
  change check moduleParams 64 first (chapter6Judgments moduleParams types) instances supplied typed = _
  unfold check
  rw [bound]
  have front : ((namedEntries typed).filterMap (entryFunctionFailure typed)).map
      (fun r => (Stage.resolution, r)) = [] := rfl
  have names : namedEntries typed = [entry] := rfl
  have initial := ownModules
  unfold reports at initial
  simp only [front, initial]
  rw [names]
  change composeEntries moduleParams 64 first (chapter6Judgments moduleParams types)
    instances supplied typed unit [entry] = _
  unfold composeEntries
  have quiet := allModules
  unfold reports at quiet
  rw [quiet]
  have ended := reachable.2
  have empty := inspected
  unfold entryWalk at ended empty
  simp [ended, empty, first]

theorem modules : ThirdCaseModules := by
  refine ⟨64, fun sel valid => ?_⟩
  have same : ∀ xs, first xs = none ↔ sel xs = none := by
    intro xs
    rw [valid xs]
    cases xs <;> simp [first]
  exact (check_accept_iff same moduleParams 64 (chapter6Judgments moduleParams types)
    instances supplied (program.typed moduleParams types)).mp concrete

end Kernel.HeapCase
