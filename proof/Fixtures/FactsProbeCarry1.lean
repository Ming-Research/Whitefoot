import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel carries the facts walk's check along 1 step(s) (K3). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeCarry1 begins"

example : (problemsFirst firstCaseCode 1).isEmpty = true := by
  decide +kernel

#eval stamp "FactsProbeCarry1 ends"

end FactsProbe
