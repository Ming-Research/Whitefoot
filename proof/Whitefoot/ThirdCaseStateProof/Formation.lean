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

theorem typeInvariant_ok : typeInvariantRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

theorem entry_ok : entryRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

theorem formation_ok : formationRejections heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

end Kernel.HeapCase.StateProof
