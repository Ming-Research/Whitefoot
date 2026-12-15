import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel carries the facts walk's check along 4 step(s) (K3). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeCarry4 begins"

example : (problemsFirst firstCaseCode 4).isEmpty = true := by
  decide +kernel

#eval stamp "FactsProbeCarry4 ends"

end FactsProbe
