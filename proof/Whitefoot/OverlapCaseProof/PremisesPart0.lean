import Whitefoot.OverlapCaseProof.PremisesTest

/-! # Parts 0 to 5 of the overlap case's walk with the premises' forms (`PremisesTest.lean`) -/

set_option Elab.async false

namespace Kernel

theorem overlapPremises_part_0 : overlapPremisesPart 0 = true := by decide +kernel
theorem overlapPremises_part_1 : overlapPremisesPart 1 = true := by decide +kernel
theorem overlapPremises_part_2 : overlapPremisesPart 2 = true := by decide +kernel
theorem overlapPremises_part_3 : overlapPremisesPart 3 = true := by decide +kernel
theorem overlapPremises_part_4 : overlapPremisesPart 4 = true := by decide +kernel
theorem overlapPremises_part_5 : overlapPremisesPart 5 = true := by decide +kernel

end Kernel
