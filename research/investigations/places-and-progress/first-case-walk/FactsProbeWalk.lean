import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel's facts walk of every interleaving of the first case (W). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeWalk begins" (cpu := true)

example : walkOf firstCaseCode = true := by
  decide +kernel

#eval stamp "FactsProbeWalk ends"

end FactsProbe
