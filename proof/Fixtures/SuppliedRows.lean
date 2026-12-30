import Fixtures.BoundAppend
import Whitefoot.ViewsAgree

/-! # A supplied declaration has a row even when it has no nodes. -/

namespace ComparedCalls.BoundAppend

open Kernel Probe.Calls

private def projection : List RowEntry :=
  [⟨.writes, ⟨"destination", []⟩⟩, ⟨.writes, ⟨"destination", [.measure Layout.len]⟩⟩,
   ⟨.writes, ⟨"source", []⟩⟩, ⟨.writes, ⟨"source", [.measure Layout.len]⟩⟩]

private def declarationRows (xs : List RowEntry) : Bool :=
  let b : Body FTy := { params := appendBoundary.bodyParams, results := appendBoundary.results, row := xs }
  let fs : Prog FTy Clause := [{ name := "append", boundary := appendBoundary, body := none }]
  let vm : ViewMap := ⟨fun _ => "append", fun _ i => i⟩
  rowsAgree [b] fs call.states vm

#guard declarationRows projection
-- Dropping destination.free still leaves destination among the written parameters.
#guard !declarationRows projection.tail

end ComparedCalls.BoundAppend
