import Fixtures.TwoStateTypes

/-!
# The kernel's walk of `branchTypes` (#1943): parts 0 to 9

One of two files that do not import each other (`TwoStateTypes.lean`). The
checks run one after another, so that no more than one part's walk is in a
process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem branchTypes_part0 : branchPart 0 = true := by decide +kernel
theorem branchTypes_part1 : branchPart 1 = true := by decide +kernel
theorem branchTypes_part2 : branchPart 2 = true := by decide +kernel
theorem branchTypes_part3 : branchPart 3 = true := by decide +kernel
theorem branchTypes_part4 : branchPart 4 = true := by decide +kernel
theorem branchTypes_part5 : branchPart 5 = true := by decide +kernel
theorem branchTypes_part6 : branchPart 6 = true := by decide +kernel
theorem branchTypes_part7 : branchPart 7 = true := by decide +kernel
theorem branchTypes_part8 : branchPart 8 = true := by decide +kernel
theorem branchTypes_part9 : branchPart 9 = true := by decide +kernel

end OwnFixture
