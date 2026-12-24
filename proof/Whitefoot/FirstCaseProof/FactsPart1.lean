import Whitefoot.FirstCaseProof.FactsParts

/-! # Part 1 of the coverage check of the first concurrent case (`FactsParts.lean`) -/

namespace Kernel

theorem firstCaseFacts_part_1 : firstCaseFactsPart 1 = true := by decide +kernel

end Kernel
