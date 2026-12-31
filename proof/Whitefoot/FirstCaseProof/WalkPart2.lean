module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseProof.WalkTest

/-! # Parts 12 to 17 of the walk of the first concurrent case (`WalkTest.lean`) -/

@[expose] public section


set_option Elab.async false

namespace Kernel

theorem firstCase_part_12 : firstCasePart 12 = true := by decide +kernel
theorem firstCase_part_13 : firstCasePart 13 = true := by decide +kernel
theorem firstCase_part_14 : firstCasePart 14 = true := by decide +kernel
theorem firstCase_part_15 : firstCasePart 15 = true := by decide +kernel
theorem firstCase_part_16 : firstCasePart 16 = true := by decide +kernel
theorem firstCase_part_17 : firstCasePart 17 = true := by decide +kernel

end Kernel
