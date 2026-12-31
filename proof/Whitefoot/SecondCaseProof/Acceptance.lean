module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
public import Whitefoot.SecondCaseProof.Parses

/-!
# Acceptance of the second program

The caller owes `count <= 4` [REL-6]. In `fill` the loop gives
`i < count`, so the requirement supplies the remaining bound for the
assignment [OP-4]. The loop in `total` has a literal upper bound.
-/

@[expose] public section


namespace Kernel

set_option maxRecDepth 100000 in
/-- The parsed program passes all parts of the combined judgment. -/
theorem secondCaseAccepted : SecondCaseAccepted :=
  ⟨secondCaseParses, by decide +kernel⟩

/-- With the requirement removed, the other checks pass and the only
failure is the unproved bound on the assignment in `fill`. -/
theorem secondCaseRequirementNeeded : SecondCaseRequirementNeeded :=
  ⟨secondCaseUnboundParses, by decide +kernel⟩

end Kernel
