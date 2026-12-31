module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.OverlapCaseProof.PremisesTest

/-! # Parts 6 to 11 of the overlap case's walk with the premises' forms (`PremisesTest.lean`) -/

@[expose] public section


set_option Elab.async false

namespace Kernel

theorem overlapPremises_part_6 : overlapPremisesPart 6 = true := by decide +kernel
theorem overlapPremises_part_7 : overlapPremisesPart 7 = true := by decide +kernel
theorem overlapPremises_part_8 : overlapPremisesPart 8 = true := by decide +kernel
theorem overlapPremises_part_9 : overlapPremisesPart 9 = true := by decide +kernel
theorem overlapPremises_part_10 : overlapPremisesPart 10 = true := by decide +kernel
theorem overlapPremises_part_11 : overlapPremisesPart 11 = true := by decide +kernel

end Kernel
