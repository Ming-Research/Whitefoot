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
public import Whitefoot.ThirdCaseProof.Binding

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

def first : Select := fun xs => xs.head?.map (·.2)

def reports := unitVerdicts moduleParams first (chapter6Judgments moduleParams types) typed

theorem ownModules : reports unit.own [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem allModules : reports unit.modules [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

end Kernel.HeapCase
