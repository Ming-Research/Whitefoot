import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel builds the symbolic code, then its states (K2). -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeStates begins"

example : 0 < firstCaseSym.table.length := by
  decide +kernel

#eval stamp "FactsProbeStates: the code is built"

example : 0 < (statesOf firstCaseSym firstCaseDerives).length := by
  decide +kernel

#eval stamp "FactsProbeStates ends"

end FactsProbe
