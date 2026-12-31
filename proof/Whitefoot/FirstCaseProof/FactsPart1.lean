module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.FirstCaseProof.FactsPart0

/-! # Part 1 of the coverage check of the first concurrent case (`FactsParts.lean`) -/

@[expose] public section


namespace Kernel

theorem firstCaseFacts_part_1 : firstCaseFactsPart 1 = true := by decide +kernel

end Kernel
