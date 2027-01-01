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
public import Whitefoot.ThirdCaseProof.Source

@[expose] public section

namespace Kernel.HeapCase
open Modules

set_option maxHeartbeats 4000000

/-- Reuse the derivation from the bytes when projecting the module records. -/
theorem sourceTrees : ReadRecords.treesOf bundle .source = [(file, thirdCaseTree)] := by
  obtain ⟨tokens, derived⟩ := parses
  have tree : ReadRecords.treeOf .source thirdCaseBytes = some thirdCaseTree := by
    unfold ReadRecords.treeOf
    rw [derived]
  simp [ReadRecords.treesOf, bundle, tree]

def projected : Program :=
  let frame := ReadRecords.frameOf bundle
  let own := L3.SourceRecord.projectRecords ReadRecords.readItem
    ([(file, thirdCaseTree)].filter fun a => ReadRecords.belongs bundle frame a.1)
  { frame with graphs := [(std, { rows := [{ path := ⟨.pkg, ["process"]⟩, deps := [], site := default }] })],
               records := own ++ [(process, processRecord)] }

theorem projected_eq : program = projected := by
  simp only [program, ReadRecords.readProgram, sourceTrees, projected]

def typed := projected.typed moduleParams types

/-- There is no generic declaration in either record requiring an
additional instance visit. The polymorphic operations belong to the prelude. -/
theorem recordDeclarations :
    program.records.map (fun r => (r.2.decls.map fun d => (d.name, d.generic))) =
      [[("total", false), ("main", false)], [("ExitStatus", false), ("exit_status", false)]] := by
  rw [projected_eq]
  decide +kernel

end Kernel.HeapCase
