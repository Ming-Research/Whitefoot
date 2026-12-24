import Fixtures.TwoStateTypes

/-!
# The kernel's walk of `branchTypes` (#1943): parts 6 and 7

One of four files that import none of each other (`TwoStateTypes.lean`). The
checks run one after another, so that no more than one part's walk is in a
process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem branchTypes_part6 : branchPart 6 = true := by decide +kernel
theorem branchTypes_part7 : branchPart 7 = true := by decide +kernel

end OwnFixture
