import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: what the kernel says of the first case's facts walk, asked directly rather than through `decide`. -/

namespace FactsProbe

open Lean Meta

#eval stamp "FactsProbeKernel begins" (cpu := true)

#eval show MetaM Unit from do
  let ty := mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Bool)
    (mkApp (mkConst ``FactsProbe.walkOf) (mkConst ``Kernel.firstCaseCode)) (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)
  try
    addDecl (.thmDecl { name := `FactsProbe.kernelWalk, levelParams := [], type := ty, value := pf })
  catch e => throwError m!"the kernel: {e.toMessageData}"
  throwError "the kernel accepted the walk"

#eval stamp "FactsProbeKernel ends"

end FactsProbe
