module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.FirstCaseProof.DivisionPart0

/-! # Part 1 of the coverage check of the guarded division (`FactsParts.lean`) -/

@[expose] public section


namespace Kernel

theorem guardedDivisionFacts_part_1 : guardedDivisionFactsPart 1 = true := by decide +kernel

end Kernel
