import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel carries the facts walk's check along the first strand's first 16 steps (K3). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeCarry16 begins" (cpu := true)

example : (problemsFirst firstCaseCode 16).isEmpty = true := by
  decide +kernel

#eval stamp "FactsProbeCarry16 ends"

end FactsProbe
