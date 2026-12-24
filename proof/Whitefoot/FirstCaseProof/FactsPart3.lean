import Whitefoot.FirstCaseProof.FactsPart2

/-! # Part 3 of the coverage check of the first concurrent case (`FactsParts.lean`) -/

namespace Kernel

theorem firstCaseFacts_part_3 : firstCaseFactsPart 3 = true := by decide +kernel

end Kernel
