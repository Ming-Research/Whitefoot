import Whitefoot.SyntaxProof.WorkedData

/-!
# The worked example's rendering and deliveries

The kernel computes the canonical rendering of the worked example's tree and
compares it with the example's lines as strings, which needs no byte of
either (`WorkedData.lean`), and computes its GIVE-1 failures.
-/

namespace Kernel

/-- The canonical rendering of the worked example's tree is its text. -/
theorem rendering_ex : rendering exTree = String.join (workedExampleLines.map (· ++ "\n")) := by
  decide +kernel

/-- The worked example's tree meets GIVE-1. -/
theorem giveFailures_ex : giveFailures exTree = [] := by decide +kernel

end Kernel
