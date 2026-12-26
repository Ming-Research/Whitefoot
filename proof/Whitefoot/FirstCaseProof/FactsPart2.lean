import Whitefoot.FirstCaseProof.FactsPart1

/-! # Part 2 of the coverage check of the first concurrent case (`FactsParts.lean`) -/

namespace Kernel

theorem firstCaseFacts_part_2 : firstCaseFactsPart 2 = true := by decide +kernel

end Kernel
