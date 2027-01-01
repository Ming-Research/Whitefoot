module

import all Init.Data.String.Search
import all Init.Data.Int.Repr
import all Init.ShareCommon
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseProof.Projection

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

private def formed : Formed BoundUnit → Option BoundUnit
  | .ok u => some u
  | _ => none

def unit : BoundUnit := (formed (boundUnit typed)).get (by decide +kernel)

theorem bound : boundUnit typed = .ok unit := by
  have h : formed (boundUnit typed) = some unit := (Option.some_get _).symm
  cases he : boundUnit typed <;> rw [he] at h
  · exact congrArg Formed.ok (Option.some.inj h)
  · contradiction
  · contradiction

end Kernel.HeapCase
