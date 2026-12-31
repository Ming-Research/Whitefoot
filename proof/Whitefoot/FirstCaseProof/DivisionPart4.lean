module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.FirstCaseProof.DivisionPart3

/-! # Part 4 of the coverage check of the guarded division (`FactsParts.lean`) -/

@[expose] public section


namespace Kernel

theorem guardedDivisionFacts_part_4 : guardedDivisionFactsPart 4 = true := by decide +kernel

end Kernel
