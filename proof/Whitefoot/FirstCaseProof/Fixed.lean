import Whitefoot.MachineKeyProof
import Whitefoot.FirstCaseDivision

/-! # The functions of the first case and its guarded division variant -/

namespace Kernel

theorem firstCase_walks (src : Source) : firstCaseParams.Walks src Owned.handles where
  create := by
    intro path k w eq
    simp only [firstCaseParams] at eq
    repeat' split at eq
    all_goals cases eq
    rename_i h
    exact Prelude.objectOp_create h
  release := by
    intro pt act gone e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl
  remaining := by simp [firstCaseParams]
  resultRelease := by simp [firstCaseParams]
  object := fun _ _ _ => rfl

theorem firstCase_codeFixed :
    CodeFixed firstCaseCode (atomicHeaderAt firstCaseParams firstCaseSource) Owned.handles :=
  codeFixed_of_rows (sourceRowsFixed firstCaseCode (firstCase_walks _)) (fun _ h => absurd h List.not_mem_nil)

theorem guardedDivision_codeFixed :
    CodeFixed guardedDivisionCode (atomicHeaderAt firstCaseParams guardedDivisionCode.source) Owned.handles :=
  codeFixed_of_rows (sourceRowsFixed guardedDivisionCode (firstCase_walks _)) (fun _ h => absurd h List.not_mem_nil)

end Kernel
