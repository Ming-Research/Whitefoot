module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseChecks

@[expose] public section

namespace Kernel.HeapCase.StateProof

set_option Elab.async false

def linked := link thirdCaseSource (normal 12).inputs

theorem present : linked.isSome := by decide +kernel

def heap := linked.get present

theorem linked_heap : linked = some heap :=
  (Option.some_get present).symm

def code := sym heap

end Kernel.HeapCase.StateProof
