import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the facts walks' machines and first problems, natively. -/

namespace FactsProbe

open Kernel

#eval report s!"first case: walk {walkOf firstCaseCode}; {(wholeTree firstCaseCode).1} machines; first problem {problemText (wholeTree firstCaseCode).2}"
#eval report s!"guarded division: walk {walkOf guardedDivisionCode}; {(wholeTree guardedDivisionCode).1} machines; first problem {problemText (wholeTree guardedDivisionCode).2}"

end FactsProbe
