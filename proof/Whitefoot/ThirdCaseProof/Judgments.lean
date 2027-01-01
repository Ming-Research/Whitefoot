module

meta import Lean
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
public import Whitefoot.ThirdCaseProof.Modules

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

def moduleReports := unitVerdicts moduleParams firstReport (chapter6Judgments moduleParams types) typedProgram

private def probeValue := moduleReports heapUnit.own []

open Lean in
run_meta do
  let env ← getEnv
  let mut e := mkConst ``probeValue
  let mut heads : Array Name := #[]
  for _ in [:250] do
    let .ok w := Lean.Kernel.whnf env {} e | throwError "kernel whnf failed"
    match w.getAppFn with
    | .proj _ _ v => e := v
    | .const n _ =>
      if n == ``WellFounded.apply then
        let args := w.getAppArgs
        logWarning m!"Recursion type {args[0]!}, input head {args[3]!.getAppFn}"
      heads := heads.push n
      let some (.recInfo r) := env.find? n | break
      let some arg := w.getAppArgs[r.getMajorIdx]? | break
      e := arg
    | _ => break
  unless heads.back? == some ``List.cons || heads.back? == some ``Option.none do
    logWarning m!"Reduction heads {heads.toList.reverse.take 12}"

theorem ownModules : moduleReports heapUnit.own [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem allModules : moduleReports heapUnit.modules [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

end Kernel.HeapCase
