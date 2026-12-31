module

import all Init.Data.String.Defs
public import Whitefoot.SyntaxProof.WorkedData

/-!
# The worked example's rendering

The kernel computes the canonical rendering of the worked example's tree and
compares it with the example's lines as strings, which needs no byte of
either (`WorkedData.lean`).
-/

@[expose] public section


namespace Kernel

/-- The canonical rendering of the worked example's tree is its text. -/
theorem rendering_ex : rendering exTree = String.join (workedExampleLines.map (· ++ "\n")) := by
  decide +kernel

end Kernel
