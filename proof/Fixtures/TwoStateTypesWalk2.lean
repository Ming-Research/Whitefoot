import Fixtures.TwoStateTypes

/-!
# The kernel's walk of `branchTypes` (#1943): parts 10 to 19

One of two files that do not import each other (`TwoStateTypes.lean`). The
checks run one after another, so that no more than one part's walk is in a
process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem branchTypes_part10 : branchPart 10 = true := by decide +kernel
theorem branchTypes_part11 : branchPart 11 = true := by decide +kernel
theorem branchTypes_part12 : branchPart 12 = true := by decide +kernel
theorem branchTypes_part13 : branchPart 13 = true := by decide +kernel
theorem branchTypes_part14 : branchPart 14 = true := by decide +kernel
theorem branchTypes_part15 : branchPart 15 = true := by decide +kernel
theorem branchTypes_part16 : branchPart 16 = true := by decide +kernel
theorem branchTypes_part17 : branchPart 17 = true := by decide +kernel
theorem branchTypes_part18 : branchPart 18 = true := by decide +kernel
theorem branchTypes_part19 : branchPart 19 = true := by decide +kernel

end OwnFixture
