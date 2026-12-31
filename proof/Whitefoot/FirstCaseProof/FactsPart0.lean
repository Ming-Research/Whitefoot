module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.FirstCaseProof.FactsParts

/-! # Part 0 of the coverage check of the first concurrent case (`FactsParts.lean`) -/

@[expose] public section


namespace Kernel

theorem firstCaseFacts_part_0 : firstCaseFactsPart 0 = true := by decide +kernel

end Kernel
