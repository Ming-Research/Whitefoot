import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel takes the steps alone (K1). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeSteps begins"

example : 0 < countFirst firstCaseCode 40 (Machine.start firstCaseCode) := by
  decide +kernel

#eval stamp "FactsProbeSteps ends"

end FactsProbe
