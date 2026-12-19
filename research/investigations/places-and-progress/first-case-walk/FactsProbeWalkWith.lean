import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel's walk of the first case with `walkWith check arrOnly`, run once with `true true`, only the strands that arrived at each step checked, and once with `false false`, the records and witnesses carried and no cover checked. -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeWalkWith begins" (cpu := true)

#eval report s!"natively walkWith true true: {walkWith true true firstCaseCode}"

example : walkWith true true firstCaseCode = true := by
  decide +kernel

#eval stamp "FactsProbeWalkWith ends"

end FactsProbe
