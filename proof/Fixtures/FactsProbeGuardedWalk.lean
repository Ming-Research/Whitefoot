import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel's facts walk of every interleaving of the guarded division variant. -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeGuardedWalk begins" (cpu := true)

example : walkOf guardedDivisionCode = true := by
  decide +kernel

#eval stamp "FactsProbeGuardedWalk ends"

end FactsProbe
