import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel's walk of the first case with `walkWith false false`, the records and witnesses carried and no cover checked. -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeWalkNoCover begins" (cpu := true)

#eval report s!"natively walkWith false false: {walkWith false false firstCaseCode}"

example : walkWith false false firstCaseCode = true := by
  decide +kernel

#eval stamp "FactsProbeWalkNoCover ends"

end FactsProbe
