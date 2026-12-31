module

public import Whitefoot.FirstCase

/-!
# The first case's deliveries

The kernel computes the GIVE-1 failures of the first case's tree.
-/

@[expose] public section


namespace Kernel

/-- The first case's tree meets GIVE-1. -/
theorem firstCase_give : giveFailures firstCaseTree = [] := by decide +kernel

end Kernel
