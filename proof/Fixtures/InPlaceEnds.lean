import Fixtures.InPlaceResults

/-!
# A reference that a row ends after a call it makes in place

An assignment evaluates its right side, then the subscripts of its target, and
then writes [SET-1]. Where the right side is a call made in place, a subscript
read through a reference is an act after the call. The write that follows can
end that reference [REF-2]. The history after all the row's events then counts
the reference as ended, and the read needs it valid (`holderValid`).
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
    let c := Kernel.srcCode params (reading tree) src
    let states := Kernel.statesOf c srcDerives
    let code : SourceCode := { source := src, params }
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

/-- The same reference with a target that reads nothing. -/
def whole : String :=
  program
    (sumDecl ++ "fn attempt(n: u64) -> made: Sum pure {\n  return Ok(value: n);\n}\n\n")
    ["  let x = attempt(n: 0_u64);", "  let r = &x;", "  match r^ {", "    Ok(value: v) => {",
     "      set x = added(a: 1_u64, b: 2_u64);", "    }", "    Err(..) => {", "    }", "  }"]

#eval show IO Unit from do
  for (what, text, at_) in [("element", element, 3), ("whole", whole, 2)] do
    IO.println s!"{what}: tree {(treeOf text).isSome}; failures {failures text}"
    for arm in [0, 1] do
      IO.println s!"  arm {arm}: {ended text [at_, arm, 0]}"
  throw (IO.userError "probe")

end InPlaceEnds
