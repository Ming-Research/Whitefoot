module

public import Whitefoot.SyntaxProof.WorkedData

/-!
# The worked example's deliveries

The kernel computes the GIVE-1 failures of the worked example's tree.
-/

@[expose] public section


namespace Kernel

/-- The worked example's tree meets GIVE-1. -/
theorem giveFailures_ex : giveFailures exTree = [] := by decide +kernel

end Kernel
