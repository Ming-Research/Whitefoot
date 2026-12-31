import Whitefoot.RowActsStatements.Forms
import Fixtures.InPlaceResults
import Whitefoot.StateRows
import Whitefoot.StuckOwners
import Whitefoot.RowPrefix

/-!
# A reference that a row ends after a call it makes in place

An assignment evaluates its right side, then the subscripts of its target, and
then writes [SET-1]. Where the right side is a call made in place, a subscript
read through a reference is an act after the call. The write that follows can
end that reference [REF-2]. The history after all the row's events then counts
the reference as ended, and the read needs it valid (`holderValid`). A subscript
past the elements of a range reference stops the row there, after the call.
-/

namespace InPlaceEnds

open Kernel Fixture DeclaredPlaces InPlaceResults

/-- The roots that the acts after a call made at a point read. -/
def readAfter {σ : StateSetting} (c : SrcCode σ) (p : SPt) : List String :=
  c.table.flatMap fun
    | (_, .continuation q _ _ after) => if q == p then after.filterMap fun
        | .read _ root _ => some root
        | _ => none
      else []
    | _ => []

/-- At each row executed at the position `pos` before the statement's phases go
on: the roots its state has whose references are valid before the row and are not
after its events, and the roots read after the call the row makes. -/
def ended (text : String) (pos : SPos) : List (List String × List String) :=
  match treeOf text with
  | none => []
  | some tree =>
    let src := readSource tree
    let c := Kernel.srcCode InPlaceResults.params (reading tree) src
    let states := Kernel.statesOf c srcDerives
    let code : SourceCode := { source := src, params := InPlaceResults.params }
    (machines code).flatMap fun m => (readyOf m).filterMap fun (s, f) => do
      guard (f.point.pos == pos && f.point.phase == 0)
      let strand ← m.strand? s
      let .ok store events _ := execRow strand.reach (Code.rowAt code f.point f.act) m.store [] | none
      let st ← states.lookup (SPt.of f.point)
      let valid := fun (h : History) (r : String) => refValid h (.binding f.act r)
      let after := (m.afterRow s store events).trace
      return ((st.roots.map (·.1)).filter fun r => valid m.trace r && !valid after r, readAfter c (SPt.of f.point))

/-- The payload of an element is matched through a reference, and the element at
the payload's value is set to the result of a call made in place. -/
def element : String :=
  program
    (sumDecl ++ "fn attempt(n: u64) -> made: Sum pure {\n  return Ok(value: n);\n}\n\n")
    ["  let first = attempt(n: 0_u64);", "  let xs = array_filled::<Sum, 4>(value: first);", "  let r = &xs[0_u64];",
     "  match r^ {", "    Ok(value: v) => {", "      set xs[v^] = added(a: 1_u64, b: 2_u64);", "    }",
     "    Err(..) => {", "    }", "  }"]

/-- The element is selected in a range of two of the array's four, whose bound
the subscript itself judges. -/
def inRange (n : Nat) : String :=
  program
    (sumDecl ++ "fn attempt(n: u64) -> made: Sum pure {\n  return Ok(value: n);\n}\n\n")
    [s!"  let first = attempt(n: {n}_u64);", "  let xs = array_filled::<Sum, 4>(value: first);", "  let r = &xs[0_u64];",
     "  let part = &xs[1_u64..3_u64];", "  match r^ {", "    Ok(value: v) => {",
     "      set part^[v^] = added(a: 1_u64, b: 2_u64);", "    }", "    Err(..) => {", "    }", "  }"]

/-- The same reference with a target that reads nothing. -/
def whole : String :=
  program
    (sumDecl ++ "fn attempt(n: u64) -> made: Sum pure {\n  return Ok(value: n);\n}\n\n")
    ["  let x = attempt(n: 0_u64);", "  let r = &x;", "  match r^ {", "    Ok(value: v) => {",
     "      set x = added(a: 1_u64, b: 2_u64);", "    }", "    Err(..) => {", "    }", "  }"]

/-- At each row at the position `pos` that stops: the production of its
statement, whether its call ends the row, whether that call alone gives a value,
whether the row stops for an operation, and the roots read after the call. -/
def stopped (text : String) (pos : SPos) (phase := 0) : List (String × Option Bool × Bool × Bool × List String) :=
  match treeOf text with
  | none => []
  | some tree =>
    let src := readSource tree
    let c := Kernel.srcCode InPlaceResults.params (reading tree) src
    let code : SourceCode := { source := src, params := InPlaceResults.params }
    (machines code).flatMap fun m => (readyOf m).filterMap fun (s, f) => do
      guard (f.point.pos == pos && f.point.phase == phase)
      let strand ← m.strand? s
      let .stuck why := execRow strand.reach (Code.rowAt code f.point f.act) m.store [] | none
      let fn ← src.fn? f.point.fn
      let (stmt, scope, fuel) ← statementRead InPlaceResults.params src fn f.point
      let e ← (rowExprs stmt).head?
      let called := declaredCall? InPlaceResults.params (reading tree) src f.point.fn e
      let alone : RowResult SourcePt := execRow strand.reach
        (withExpr InPlaceResults.params src f.readAct scope fuel e fun h => .finish (.endExecution "" [] h)) m.store []
      let gives := match alone with
        | .ok .. => true
        | .stuck _ => false
      return (stmt.prod, called.map (·.endsRow), gives, decide (stuckOwner why = some .operations), readAfter c (SPt.of f.point))

/-- The binding of the matched payload, at the position of its arm. -/
def payload (at_ : Nat) : String := s!"v@[{at_}, 0]"

-- The binding is valid before the row and not after its events, and the target's
-- subscript reads it after the call.
#guard ended element [3, 0, 0] == [([payload 3], [payload 3])]
-- Where the target reads nothing, the binding ends as well.
#guard ended whole [2, 0, 0] == [([payload 2], [])]
-- A subscript past the range stops the row in the target, once the call has given
-- its value. The reads of the range and of the offset are acts after the call:
-- such rows are those of `InPlaceTargetsReachSites`.
#guard stopped (inRange 3) [4, 0, 0] == [("set_stmt", some false, true, true, ["part@[3]", payload 4])]
#guard stopped (inRange 1) [4, 0, 0] == []
-- The runs agree with their code at each arrival: the check reads no arrival
-- inside a row.
#guard (failures element).isEmpty && (failures whole).isEmpty

/-- Moving a field into the operation forces the assignment to hold it
first. The offset is still read only after the call on the second row. -/
def movedRange (n : Nat) : String :=
  pairDecl ++ (((inRange n).replace "  match r^" "  let p = make_pair(first: 1_u64);\n  match r^").replace
    "added(a: 1_u64" "added(a: move p.left")

#guard (treeOf (movedRange 3)).any fun tree =>
  pointGroup InPlaceResults.params (reading tree) (readSource tree)
    { fn := "main", pos := [5, 0, 0], phase := afterPartMove } == .taking
#guard stopped (movedRange 3) [5, 0, 0] == []
#guard stopped (movedRange 3) [5, 0, 0] afterPartMove ==
  [("set_stmt", some false, true, true, ["part@[3]", payload 5])]
#guard stopped (movedRange 1) [5, 0, 0] afterPartMove == []

end InPlaceEnds
