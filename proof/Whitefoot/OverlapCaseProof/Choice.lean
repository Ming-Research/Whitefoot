import Whitefoot.SourceSitesProof
import Whitefoot.OverlapCaseProof.Judged

/-!
# The first overlap case meets two premises of part L12

`OverlapCaseSeparationSound` and `OverlapCasePermittedChoice`
(`OverlapCase.lean`) of the case's code with its one site, from their forms
for every code with sites from a source (`SourceSitesProof.lean`): the
first holds of every such code in whose source no access is made under a
condition, and the second needs only that the view of
the case's one site is permitted under its code's judges, which the kernel
evaluates (`Judged.lean`).
-/

namespace Kernel

/-- The judgment's separations at the case's site hold of the bindings its
views' places stand for. -/
theorem overlapCaseSeparationSound : OverlapCaseSeparationSound :=
  siteCode_separationSound overlapCaseCode (by decide +kernel)

/-- Every choice of the implementation at the case's code is one the
judgment permits. -/
theorem overlapCasePermittedChoice : OverlapCasePermittedChoice := by
  intro env
  refine siteCode_permittedChoice overlapCaseCode ?_ env
  intro n s hs
  cases n with
  | zero => exact overlapCase_root_view_permits
  | succ n => simp [overlapCaseCode, overlapCaseSites] at hs

end Kernel
