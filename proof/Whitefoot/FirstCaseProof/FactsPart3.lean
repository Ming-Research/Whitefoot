module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.FirstCaseProof.FactsPart2

/-! # Part 3 of the coverage check of the first concurrent case (`FactsParts.lean`) -/

@[expose] public section


namespace Kernel

theorem firstCaseFacts_part_3 : firstCaseFactsPart 3 = true := by decide +kernel

end Kernel
