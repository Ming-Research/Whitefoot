import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel's walk of the first case with `walkWith true true`, only the strands that arrived at each step checked. -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeWalkArrivals begins" (cpu := true)

#eval report s!"natively walkWith true true: {walkWith true true firstCaseCode}"

example : walkWith true true firstCaseCode = true := by
  decide +kernel

#eval stamp "FactsProbeWalkArrivals ends"

end FactsProbe
