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

def entry : EntryDecl := { name := "main", path := ⟨.pkg, ["main"]⟩, site := default }
def entryWalk := walkEntry moduleParams 64 instances typedProgram entry

theorem processType :
    DeclId.ofRef std (.decl ⟨std, ["process"]⟩ "ExitStatus") = .host "std::process::ExitStatus" := by
  decide +kernel

/-- The bundle's main passes signature closure before the entry walk. -/
theorem entrySignatures : entrySignatureReports moduleParams typedProgram none = [] := by
  apply List.isEmpty_iff.mp
  decide +kernel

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
