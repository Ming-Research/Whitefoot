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

theorem sites :
    code.owedCalls.map (fun x => x.2.2.callee) =
      ["box_slots_new#0", "place_back#1", "total", exitFn.name] := by decide +kernel

theorem declarations :
    ["box_slots_new#0", "place_back#1", "total", exitFn.name].all
      (fun n => (declared heap.src n).isSome) := by decide +kernel

end Kernel.HeapCase.StateProof
