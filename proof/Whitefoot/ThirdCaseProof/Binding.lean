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

def formedUnit : Modules.Formed BoundUnit → Option BoundUnit
  | .ok u => some u
  | _ => none

theorem unitPresent : (formedUnit (boundUnit typedProgram)).isSome := by decide +kernel

def heapUnit : BoundUnit := (formedUnit (boundUnit typedProgram)).get unitPresent

private theorem recoverUnit (result : Modules.Formed BoundUnit) (h : (formedUnit result).isSome) :
    result = .ok ((formedUnit result).get h) := by
  cases result with
  | ok _ => rfl
  | reject _ | input _ =>
    change false = true at h
    contradiction

theorem boundUnit_eq : boundUnit typedProgram = .ok heapUnit :=
  recoverUnit (boundUnit typedProgram) unitPresent

/-- The two process aliases bring the supplied interface into the unit. -/
theorem boundModules :
    heapUnit.own = [⟨[], []⟩] ∧ heapUnit.modules = [⟨[], []⟩, ⟨std, ["process"]⟩] := by
  decide +kernel

end Kernel.HeapCase
