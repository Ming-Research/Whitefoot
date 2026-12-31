module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseProof.WalkTest

/-! # Parts 0 to 5 of the walk of the first concurrent case (`WalkTest.lean`) -/

@[expose] public section


set_option Elab.async false

namespace Kernel

theorem firstCase_part_0 : firstCasePart 0 = true := by decide +kernel
theorem firstCase_part_1 : firstCasePart 1 = true := by decide +kernel
theorem firstCase_part_2 : firstCasePart 2 = true := by decide +kernel
theorem firstCase_part_3 : firstCasePart 3 = true := by decide +kernel
theorem firstCase_part_4 : firstCasePart 4 = true := by decide +kernel
theorem firstCase_part_5 : firstCasePart 5 = true := by decide +kernel

end Kernel
