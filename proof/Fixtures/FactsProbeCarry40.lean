import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel carries the facts walk's check along 40 step(s) (K3). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeCarry40 begins"

example : (problemsFirst firstCaseCode 40).isEmpty = true := by
  decide +kernel

#eval stamp "FactsProbeCarry40 ends"

end FactsProbe
