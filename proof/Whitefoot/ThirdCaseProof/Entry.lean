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
public import Whitefoot.ThirdCaseProof.Binding

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

def entry : EntryDecl := { name := "main", path := ⟨.pkg, ["main"]⟩, site := default }
def entryWalk := walkEntry moduleParams 64 instances typedProgram entry

theorem processType :
    DeclId.ofRef std (.decl ⟨std, ["process"]⟩ "ExitStatus") = .host "std::process::ExitStatus" := by
  decide +kernel

private def probeValue := decide (
    entryWalk.functions =
      [(⟨.decl ⟨[], []⟩ "main", [], []⟩, none),
       (⟨.decl ⟨[], []⟩ "total", [], []⟩, some 0),
       (⟨.decl ⟨std, ["process"]⟩ "exit_status", [], []⟩, some 0)] ∧
    entryWalk.ended = true) &&
    (finishEntry moduleParams instances supplied typedProgram heapUnit entryWalk).isEmpty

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
  unless heads.back? == some ``Bool.true do
    logWarning m!"Reduction heads {heads.toList.reverse.take 12}"

/-- Operations are checked at their sites. The closure visits only the
entry, the helper and the supplied process declaration. -/
theorem reachableFunctions :
    entryWalk.functions =
      [(⟨.decl ⟨[], []⟩ "main", [], []⟩, none),
       (⟨.decl ⟨[], []⟩ "total", [], []⟩, some 0),
       (⟨.decl ⟨std, ["process"]⟩ "exit_status", [], []⟩, some 0)] ∧
    entryWalk.ended = true := by
  decide +kernel

theorem inspected : finishEntry moduleParams instances supplied typedProgram heapUnit entryWalk = [] := by
  apply List.isEmpty_iff.mp
  decide +kernel

end Kernel.HeapCase
