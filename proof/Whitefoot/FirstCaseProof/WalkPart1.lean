module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseProof.WalkTest

/-! # Parts 6 to 11 of the walk of the first concurrent case (`WalkTest.lean`) -/

@[expose] public section


set_option Elab.async false

namespace Kernel

theorem firstCase_part_6 : firstCasePart 6 = true := by decide +kernel
theorem firstCase_part_7 : firstCasePart 7 = true := by decide +kernel
theorem firstCase_part_8 : firstCasePart 8 = true := by decide +kernel
theorem firstCase_part_9 : firstCasePart 9 = true := by decide +kernel
theorem firstCase_part_10 : firstCasePart 10 = true := by decide +kernel
theorem firstCase_part_11 : firstCasePart 11 = true := by decide +kernel

end Kernel
