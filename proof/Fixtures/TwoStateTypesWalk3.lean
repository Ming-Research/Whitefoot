import Fixtures.TwoStateTypes

/-!
# The kernel's walk of `branchTypes` (#1943): parts 4 and 5

One of four files that import none of each other (`TwoStateTypes.lean`). The
checks run one after another, so that no more than one part's walk is in a
process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem branchTypes_part4 : branchPart 4 = true := by decide +kernel
theorem branchTypes_part5 : branchPart 5 = true := by decide +kernel

end OwnFixture
