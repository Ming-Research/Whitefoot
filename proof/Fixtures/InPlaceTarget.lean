import Fixtures.InPlaceMoments

/-!
# Accesses after an operation and before the end of its row (#2154)

The store of the operation is read by ending the row just after the right
side. The complete row also evaluates the target [SET-1]. The second input
probes the row in isolation. Moving a word is refused by [OWN-16].
-/

namespace InPlaceTarget

open Kernel Fixture DeclaredPlaces StatementInstances

structure IndexAccess where
  problems : List String
  afterOperation : Bool
  afterRow : Bool
  assigned : Bool
  written : Bool
  deriving BEq, Repr

def inspectIndex (index : String) : Option IndexAccess := do
  let tree ← treeOf (program "" [
    "  let v = array_filled::<u64, 3>(value: 0_u64);",
    "  let i = 0_u64;",
    s!"  set v[{index}] = wrapped(a: 1_u64, b: 2_u64);",
    "  let y = v[0_u64];"])
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let pt : SourcePt := { fn := "main", pos := [2] }
  let m ← (machines code).find? fun m => (atPoint m).any (·.point == pt)
  let f ← atPoint m
  let strand ← m.strand? []
  let (mid, _, _, _) ← InPlaceMoments.evaluated code sp m strand f
  let .ok last events _ := execRow strand.reach (Code.rowAt code f.point f.act) m.store [] | none
  let q := Place.binding f.readAct (binderName "i" [1])
  let xs := RowEvent.accesses events
  return {
    problems := codeProblems prm src (Kernel.srcCode prm sp src) srcDerives
    afterOperation := mid.holds q
    afterRow := last.holds q
    assigned := xs.any fun x => x.kind == .write && x.place.overlaps q
    written := xs.any fun x => x.writes && x.place.overlaps q }

#eval InPlaceMoments.expect "read offset" (inspectIndex "i")
  (some ⟨[], true, true, false, false⟩)

#eval InPlaceMoments.expect "offset without an assignment" (inspectIndex "move i")
  (some ⟨[], true, true, false, false⟩)

end InPlaceTarget
