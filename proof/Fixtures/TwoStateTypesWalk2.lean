import Fixtures.TwoStateTypes

/-!
# The kernel's walk of `branchTypes` (#1943): parts 2 and 3

One of four files that import none of each other (`TwoStateTypes.lean`). The
checks run one after another, so that no more than one part's walk is in a
process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem branchTypes_part2 : branchPart 2 = true := by decide +kernel
theorem branchTypes_part3 : branchPart 3 = true := by decide +kernel

end OwnFixture
