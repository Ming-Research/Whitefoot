import Fixtures.OverlapFacts.Program

/-!
# The sites of the program, and that the execution takes it
-/

namespace Kernel.OverlapFacts

/-- The judgment derives the site of the two calls, and that of the two `let`
statements, which `storedCode` leaves out as the first overlap case's code does. -/
theorem sites_derived : sitesOf params storedSource = overlapCaseLets :: overlapCaseSites := by decide +kernel

theorem overlapped_noneTaken : OverlapStatesProbe.noneTaken overlapped = false := by decide +kernel

end Kernel.OverlapFacts
