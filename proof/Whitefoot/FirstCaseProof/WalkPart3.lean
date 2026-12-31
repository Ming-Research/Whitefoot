module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseProof.WalkTest

/-! # Parts 18 to 23 of the walk of the first concurrent case (`WalkTest.lean`) -/

@[expose] public section


set_option Elab.async false

namespace Kernel

theorem firstCase_part_18 : firstCasePart 18 = true := by decide +kernel
theorem firstCase_part_19 : firstCasePart 19 = true := by decide +kernel
theorem firstCase_part_20 : firstCasePart 20 = true := by decide +kernel
theorem firstCase_part_21 : firstCasePart 21 = true := by decide +kernel
theorem firstCase_part_22 : firstCasePart 22 = true := by decide +kernel
theorem firstCase_part_23 : firstCasePart 23 = true := by decide +kernel

end Kernel
