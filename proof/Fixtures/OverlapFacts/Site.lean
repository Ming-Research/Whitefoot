import Fixtures.OverlapFacts.Program

/-!
# The site of the two calls, and that the execution takes it
-/

namespace Kernel.OverlapFacts

/-- The site is the one the judgment derives. -/
theorem sites_derived : sitesOf overlapCaseParams storedSource = overlapCaseSites := by decide +kernel

theorem overlapped_noneTaken : OverlapStatesProbe.noneTaken overlapped = false := by decide +kernel

end Kernel.OverlapFacts
