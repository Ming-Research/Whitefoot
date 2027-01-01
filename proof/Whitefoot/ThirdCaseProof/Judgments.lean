module

import all Init.Util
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

def firstReport : Select := fun xs => xs.head?.map (·.2)

def moduleReports := unitVerdicts moduleParams firstReport (chapter6Judgments moduleParams types) typedProgram

theorem ownModules : moduleReports heapUnit.own [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem allModules : moduleReports heapUnit.modules [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

end Kernel.HeapCase
