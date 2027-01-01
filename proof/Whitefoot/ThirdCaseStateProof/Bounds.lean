module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseStateProof.Link

@[expose] public section

namespace Kernel.HeapCase.StateProof

set_option Elab.async false

theorem bound0 : bound code 0 := by decide +kernel

theorem bound1 : bound code 1 := by decide +kernel

theorem bound2 : bound code 2 := by decide +kernel

theorem bound3 : bound code 3 := by decide +kernel

end Kernel.HeapCase.StateProof
