import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the kernel's answer for each part of the facts step at the first strand's steps 13 to 17, the row names split structurally, and `String.splitOn` in the kernel. -/

namespace FactsProbe

example : ("!= x".splitOn " ") = ["!=", "x"] := by
  decide +kernel

#eval probeSteps [13, 14, 15, 16, 17]

end FactsProbe
