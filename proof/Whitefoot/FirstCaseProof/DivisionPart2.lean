import Whitefoot.FirstCaseProof.DivisionPart1

/-! # Part 2 of the coverage check of the guarded division (`FactsParts.lean`) -/

namespace Kernel

theorem guardedDivisionFacts_part_2 : guardedDivisionFactsPart 2 = true := by decide +kernel

end Kernel
