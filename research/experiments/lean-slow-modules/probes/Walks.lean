import Whitefoot.FirstCaseProof.WalkTest
namespace Kernel
set_option Elab.async false
theorem p0 : firstCasePart 0 = true := by decide +kernel
theorem p1 : firstCasePart 1 = true := by decide +kernel
theorem p2 : firstCasePart 2 = true := by decide +kernel
theorem p3 : firstCasePart 3 = true := by decide +kernel
theorem p4 : firstCasePart 4 = true := by decide +kernel
theorem p5 : firstCasePart 5 = true := by decide +kernel
end Kernel
