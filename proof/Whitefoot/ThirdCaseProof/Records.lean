module

import all Init.Data.String.Defs
public import Whitefoot.SecondCaseProof.Canonical
public import Whitefoot.ThirdCaseStatements

@[expose] public section

namespace Kernel.HeapCase

/-- Compare the rendering as text, then take the bytes one line at a time. -/
theorem rendering_eq :
    rendering thirdCaseTree = String.join (thirdCaseLines.map (· ++ "\n")) := by
  decide +kernel

theorem bytes_eq : linesBytes thirdCaseLines = thirdCaseBytes := by
  decide +kernel

theorem records : ThirdCaseRecords := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  unfold canonical
  rw [rendering_eq, bytesOf_joinLines, bytes_eq]
  exact beq_self_eq_true _

end Kernel.HeapCase
