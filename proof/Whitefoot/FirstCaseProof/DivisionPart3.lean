import Whitefoot.FirstCaseProof.DivisionPart2

/-! # Part 3 of the coverage check of the guarded division (`FactsParts.lean`) -/

namespace Kernel

theorem guardedDivisionFacts_part_3 : guardedDivisionFactsPart 3 = true := by decide +kernel

end Kernel
