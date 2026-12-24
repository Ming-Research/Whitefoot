import Fixtures.TwoStateTypes

/-!
# The kernel's walk of `branchTypes` (#1943): parts 0 and 1

One of four files that import none of each other (`TwoStateTypes.lean`). The
checks run one after another, so that no more than one part's walk is in a
process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem branchTypes_part0 : branchPart 0 = true := by decide +kernel
theorem branchTypes_part1 : branchPart 1 = true := by decide +kernel

end OwnFixture
