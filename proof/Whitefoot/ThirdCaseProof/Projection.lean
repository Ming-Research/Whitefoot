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

private theorem singletonTree (bs : Bytes) (t : Tree) (ts : List Tok)
    (h : judgeRecord .source bs = .derived t ts) :
    ReadRecords.treesOf { bundle with records := [(file, .source, bs)] } .source = [(file, t)] := by
  have tree : ReadRecords.treeOf .source bs = some t := by
    unfold ReadRecords.treeOf
    rw [h]
  simp [ReadRecords.treesOf, tree]

/-- Reuse the derivation from the bytes when projecting the module records. -/
theorem sourceTrees : ReadRecords.treesOf bundle .source = [(file, thirdCaseTree)] := by
  obtain ⟨tokens, derived⟩ := parses
  exact singletonTree thirdCaseBytes thirdCaseTree tokens derived

def projectHeapRecords (src : SourceProgram) (trees : List (FileId × Tree)) : Program :=
  let frame := ReadRecords.frameOf src
  let own := L3.SourceRecord.projectRecords ReadRecords.readItem
    (trees.filter fun a => ReadRecords.belongs src frame a.1)
  { frame with records := own }

private theorem readFromTrees (src : SourceProgram) (trees : List (FileId × Tree))
    (h : ReadRecords.treesOf src .source = trees) :
    ReadRecords.readProgram src = projectHeapRecords src trees := by
  subst trees
  rfl

def projectedProgram : Program :=
  let p := projectHeapRecords bundle [(file, thirdCaseTree)]
  { p with graphs := [(std, { rows := [{ path := ⟨.pkg, ["process"]⟩, deps := [], site := default }] })],
           records := p.records ++ [(process, processRecord)] }

theorem projected_eq : program = projectedProgram := by
  unfold program
  rewrite [readFromTrees bundle _ sourceTrees]
  rfl

def typedProgram := projectedProgram.typed moduleParams types

/-- There is no generic declaration in either record requiring an
additional instance visit. The polymorphic operations belong to the prelude. -/
theorem recordDeclarations :
    projectedProgram.records.map (fun r => (r.2.decls.map fun d => (d.name, d.generic))) =
      [[("total", false), ("main", false)], [("ExitStatus", false), ("exit_status", false)]] := by
  decide +kernel

end Kernel.HeapCase
