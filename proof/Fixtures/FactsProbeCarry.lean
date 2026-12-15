import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel carries the facts walk's check along the first strand's 28 steps (K3). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeCarry begins"

example : (problemsFirst firstCaseCode 40).isEmpty = true := by
  decide +kernel

#eval stamp "FactsProbeCarry ends"

end FactsProbe
