import Whitefoot.TypingStatements
import Whitefoot.FirstCaseBodies

/-!
# The first concurrent case is typed at each of its points

`SourceTyped` takes what a row's reads give from chapter 7's view of the
program. Here the view is the one the first case's code is proved to realize
(`firstCaseBodies`, `firstCaseNodeOf`): at each point it gives a node, the walk
of the row, and that of its guard, finds no typing fault over what the node's
accesses give. The rows of a counted loop and of a return that keeps its value
in a binding of its own are among them.
-/

namespace Probe.FirstCaseTyped

open Kernel

/-- The first case's code as a site code with no site. -/
def code : SiteCode := ⟨{ source := firstCaseSource, params := firstCaseParams }, []⟩

def types : SourceTypes String where
  literal
    | .int 64 false _ => some "u64"
    | .int 8 false _ => some "u8"
    | .unit => some "unit"
    | _ => none
  truth := "bool"
  row
    | "!=", [], ["u64", "u64"] => some "bool"
    | "std::process::exit_status", [], ["u8"] => some "std::process::ExitStatus"
    | _, _, _ => none
  construction _ := none
  runs _ _ := false

/-- Whether the walk of the row at a point, and that of the guard where its node
begins an atomic statement, find no fault over the node's accesses. -/
def typedAt (pt : SourcePt) (fn j : Nat) : Bool :=
  let kw := keyWidths firstCaseValues
  match nodeAt? firstCaseCells firstCaseBodies firstCaseNoFacts fn j with
  | some (c, a, node) =>
    (codeWalk types firstCaseCells code pt ([], 0)).sound (nodeTape kw c (types.runs fn) a node) &&
      (!node.beginsAtomic || (headerWalk types firstCaseCells code pt).sound (guardTape kw c (types.runs fn) a node))
  | none => false

#guard firstCaseNodes.length == 21

-- The points where a walk finds a fault: none.
/-- info: [] -/
#guard_msgs in
#eval (firstCaseNodes.filter fun (pt, fn, j) => !typedAt pt fn j).map fun (pt, _) => (pt.fn, pt.pos, pt.phase)

-- The nodes are not interchangeable: the header reads its binder and its
-- endpoint, and the preheader's node only the lower capture.
#guard !typedAt { fn := "main", pos := [1], phase := 2 } 0 1

end Probe.FirstCaseTyped
