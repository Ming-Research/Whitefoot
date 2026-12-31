module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.OverlapCaseProof.PremisesTest

/-! # Parts 0 to 5 of the overlap case's walk with the premises' forms (`PremisesTest.lean`) -/

@[expose] public section


set_option Elab.async false

namespace Kernel

theorem overlapPremises_part_0 : overlapPremisesPart 0 = true := by decide +kernel
theorem overlapPremises_part_1 : overlapPremisesPart 1 = true := by decide +kernel
theorem overlapPremises_part_2 : overlapPremisesPart 2 = true := by decide +kernel
theorem overlapPremises_part_3 : overlapPremisesPart 3 = true := by decide +kernel
theorem overlapPremises_part_4 : overlapPremisesPart 4 = true := by decide +kernel
theorem overlapPremises_part_5 : overlapPremisesPart 5 = true := by decide +kernel

end Kernel
