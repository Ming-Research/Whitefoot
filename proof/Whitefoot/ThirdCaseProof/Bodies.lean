module

import all Init.ShareCommon
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseStatements
public import Whitefoot.ViewsAgree

@[expose] public section

namespace Kernel.HeapCase
open Prelude

local instance : DecidableEq Ty := Ty.decEq
local instance : TypeSys Ty := L3.typeSys inv (fun _ _ _ => [])

set_option maxHeartbeats 4000000

theorem layout : ThirdCaseLayout :=
  ⟨rfl, rfl, rfl, rfl, by decide +kernel, fun _ => rfl⟩

theorem ownershipAccepted : ThirdCaseOwnership := by
  unfold ThirdCaseOwnership
  decide +kernel

def callProgram : Prog Ty RelClause := functions.get (by decide +kernel)

theorem functions_eq : functions = some callProgram := (Option.some_get _).symm

theorem callsAccepted : ThirdCaseCalls := by
  refine ⟨callProgram, functions_eq, ?_⟩
  have checked : callProgram.all (fun f => (fnCheck callProgram (fun _ => overlap) f).isNone) = true := by
    decide +kernel
  exact fun f hf => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp checked f hf)

/-- Function indices in the ownership view and names in the call view. -/
theorem functionOrder :
    callProgram.map (·.name) = ["main", "total", "box_slots_new#0", "place_back#1", exitFn.name] ∧
    callProgram.map (fun f => f.boundary.bodyParams) = (bodies false).map (·.params) ∧
    callProgram.map (fun f => f.boundary.results) = (bodies false).map (·.results) :=
  by decide +kernel

/-- Chapter 7 stops before next and keeps len. The ownership call lists
the writes after substituting the inner field for window. -/
theorem appendProjection :
    ((spec? "place_back#1").any fun app =>
      ((bodies false)[3]?).any fun b => overlap.sameRow app.fn.boundary.row b.row) = true ∧
    writesFromRows (bodies false) = true ∧
    (mainBody false).nodes[3]?.map (·.evs) =
      some [.call 3 [.ref (inner built), .own (.lit (.int 8 false 3))]
        [lengthRead.place, inner built] [] false] :=
  ⟨by decide +kernel, by decide +kernel, rfl⟩

def viewMap : ViewMap where
  name i := (callProgram.map (·.name)).getD i ""
  node _ j := j

/-- Compare all nodes, including the arguments and the substituted cut
row of each call, under the same conservative answers as acceptance. -/
theorem views :
    viewsAgree cells answers (bodies false) callProgram (fun _ _ => overlap) viewMap = true := by
  decide +kernel

end Kernel.HeapCase
