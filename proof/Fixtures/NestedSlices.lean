import Fixtures.SelectedReferences

/-!
# Slices of slices passed to a callee that writes through them

`SelectedRuns.lean` has one slice of a row of an array of arrays. Here the slice
is reached in the other ways a program can form one: below two rows, from a slice
or an element a variable holds, below a field, from either arm of a branch, around
a loop and from a callee's own parameter.

Every program is accepted by the specification: a range step may be taken of the
referent of a range reference and its offsets are relative to that run [REF-4],
and a subscript gives the element type of its base [OP-4]. The cells each program
writes are worked out from those two rules by hand.
-/

namespace NestedSlices

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def markDecl :=
  "fn mark(part: &[u64]) -> made: u64 writes(part) contract {\n" ++
  "  requires 0_u64 < part^.len;\n} {\n  set part^[0_u64] = 9_u64;\n  return 3_u64;\n}\n\n"

private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n" ++
  "fn make_row(first: u64) -> made: Row pure {\n  let zeros = array_filled::<u64, 3>(value: first);\n" ++
  "  return Row(used: 2_u64, cells: zeros);\n}\n\n"

/-- A number the caller knows nothing of, so that neither arm it selects is ruled out. -/
private def pickDecl := "fn pick() -> made: u64 pure {\n  return 1_u64;\n}\n\n"

private def tableDecl := "struct Table {\n  used: u64;\n  cells: Array<Array<u64, 3>, 2>;\n}\n\n"

/-- A callee that passes on a slice of a row of its own run. -/
private def editDecl (arg : String) :=
  "fn edit(part: &[Array<u64, 3>]) -> made: u64 writes(part) contract {\n" ++
  "  requires 2_u64 <= part^.len;\n} {\n  let x = mark(part: " ++ arg ++ ");\n  return x;\n}\n\n"

private def grid := ["  let v = array_filled::<u64, 3>(value: 1_u64);",
  "  let grid = array_filled::<Array<u64, 3>, 2>(value: v);"]
private def cube := grid ++ ["  let cube = array_filled::<Array<Array<u64, 3>, 2>, 2>(value: grid);"]
private def rows := ["  let row = make_row(first: 1_u64);", "  let rows = array_filled::<Row, 2>(value: row);"]
private def call (arg : String) := "  let x = mark(part: " ++ arg ++ ");"

private def slot (i : Nat) : Path := [Layout.slots, i]
private def cell (i j : Nat) : Path := slot i ++ slot j
private def gridCells : List Path := [0, 1].flatMap fun i => [0, 1, 2].map (cell i)

/-- A program, the binding whose cells it writes with that binding's statement, all
those cells, and the ones that `mark` sets to 9. `parents` counts the targets of the
arguments of `mark` that are slices of another reference. -/
private structure Case where
  what : String
  text : String
  binding : String := "grid"
  pos : SPos := [1]
  cells : List Path := gridCells
  written : List Path
  parents : Nat := 1

private def cubeCase (what : String) (body : List String) (written : Path) : Case :=
  { what, text := program markDecl (cube ++ body ++ ["  let e = 1_u64;"]), binding := "cube", pos := [2]
    cells := [0, 1].flatMap fun i => gridCells.map (slot i ++ ·), written := [written] }

private def gridCase (what : String) (body : List String) (written : List Path) (parents : Nat := 1)
    (decls : String := "") : Case :=
  { what, text := program (markDecl ++ decls) (grid ++ body ++ ["  let e = 1_u64;"]), written, parents }

private def cases : List Case := [
  cubeCase "a slice below two selected rows, each bound"
    ["  let outer = &cube[1_u64..2_u64];", "  let inner = &outer^[0_u64][0_u64..2_u64];",
     "  let tail = &inner^[1_u64][2_u64..3_u64];", call "tail"] (slot 1 ++ cell 1 2),
  gridCase "a slice of a bound slice of a row"
    ["  let row = &grid[0_u64..2_u64][1_u64][0_u64..3_u64];", call "&row^[1_u64..3_u64]"] [cell 1 1],
  gridCase "a slice of a slice of a slice of a row"
    ["  let row = &grid[0_u64..2_u64][1_u64][0_u64..3_u64];", "  let tail = &row^[1_u64..3_u64];",
     call "&tail^[1_u64..2_u64]"] [cell 1 2],
  gridCase "a slice of a bound reference to a row of a slice"
    ["  let part = &grid[0_u64..2_u64];", "  let row = &part^[1_u64];", call "&row^[1_u64..3_u64]"] [cell 1 1],
  { what := "a slice of an array field of a struct in a slice"
    text := program (rowDecl ++ markDecl) (rows ++ [call "&rows[0_u64..2_u64][1_u64].cells[1_u64..3_u64]", "  let e = 1_u64;"])
    binding := "rows", cells := [0, 1].flatMap fun i => [0, 1, 2].map fun j => slot i ++ [1] ++ slot j
    written := [slot 1 ++ [1] ++ slot 1] },
  { what := "a slice of a row of a field reached through a reference"
    text := program (tableDecl ++ markDecl) (grid ++ ["  let table = Table(used: 2_u64, cells: grid);", "  let r = &table;",
      call "&r^.cells[0_u64..2_u64][1_u64][1_u64..3_u64]", "  let e = 1_u64;"])
    binding := "table", pos := [2], cells := gridCells.map ([1] ++ ·), written := [[1] ++ cell 1 1] },
  gridCase "a slice of a row from either arm of a branch"
    ["  let k = pick();", "  let part = if k == 1_u64 {", "    give &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "  } else {",
     "    give &grid[0_u64..1_u64][0_u64][0_u64..2_u64];", "  }", call "part"] [cell 1 1] 2 pickDecl,
  gridCase "a slice of a row from one arm and of a whole array from the other"
    ["  let k = pick();", "  let part = if k == 1_u64 {", "    give &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "  } else {",
     "    give &v[0_u64..2_u64];", "  }", call "part"] [cell 1 1] 1 pickDecl,
  gridCase "a slice of what two arms deliver"
    ["  let k = pick();", "  let part = if k == 1_u64 {", "    give &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "  } else {",
     "    give &v[0_u64..2_u64];", "  }", call "&part^[1_u64..2_u64]"] [cell 1 2] 2 pickDecl,
  gridCase "a slice of a row a loop's binder selects"
    ["  for (i in 0_u64..2_u64) {", "  " ++ call "&grid[0_u64..2_u64][i][1_u64..3_u64]", "  }"] [cell 0 1, cell 1 1],
  gridCase "a slice of a row a loop binds again, used in the loop and after it"
    ["  let part = &grid[0_u64..2_u64][0_u64][0_u64..2_u64];", "  for (i in 0_u64..2_u64) {", "  " ++ call "part",
     "    set part = &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "  }", "  let y = mark(part: part);"]
    [cell 0 0, cell 1 1] 0,
  gridCase "a slice of what a loop binds again"
    ["  let part = &grid[0_u64..2_u64][0_u64][0_u64..2_u64];", "  for (i in 0_u64..2_u64) {",
     "  " ++ call "&part^[1_u64..2_u64]", "    set part = &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "  }"]
    [cell 0 1, cell 1 2],
  gridCase "a slice of a row of a parameter's run" ["  let y = edit(part: &grid[0_u64..2_u64]);"] [cell 1 1] 0
    (editDecl "&part^[1_u64][1_u64..3_u64]"),
  gridCase "a slice of a row of a slice of a parameter's run" ["  let y = edit(part: &grid[0_u64..2_u64]);"] [cell 1 1] 1
    (editDecl "&part^[0_u64..2_u64][1_u64][1_u64..3_u64]")]

/-- The cells that no longer hold their first value 1 where `main` last has them,
which have to hold the 9 that `mark` writes. -/
private def changed (r : Followed) (c : Case) : Except String (List Path) := do
  let some last := r.carries.reverse.findSome? (fun k => do
      let f ← atPoint k.prev
      guard (f.point.fn == "main")
      c.cells.mapM fun p => ((r.read k f).store.get?
        ((Place.binding f.act (binderName c.binding c.pos)).below p)).map (p, ·)) | throw "the cells are never there"
  let moved := last.filter fun (_, h) => !(h == .owned (.int 64 false 1))
  unless moved.all (fun (_, h) => h == .owned (.int 64 false 9)) do throw "a cell holds neither 1 nor 9"
  return moved.map (·.1)

/-- Judge every call of `mark` as it is, then once for each slice of another
reference it is passed, with only the type of that reference changed to one of an
array of bytes. The call must be formed, and each changed one refused. The number
of changed ones is returned. -/
private def calls (r : Followed) : Except String Nat := do
  let states := Kernel.statesOf r.sym ObligationProblem.derives
  let some wrong := refTy (.array .u8 3) | throw "no type of a reference to bytes"
  let found := r.sym.table.filterMap fun (_, input) => do
    let .continuation p before info _ := input | none
    guard (info.callee == "mark")
    return (p, before, info)
  if found.isEmpty then throw "no call of mark"
  let mut parents := 0
  for (p, before, info) in found do
    let some start := states.lookup p | throw "no state at a call of mark"
    unless start.actsFormed before do throw "the acts before mark are not formed"
    let st := start.applyAll before
    unless info.argumentsFormed st do throw "the arguments of mark are not formed"
    for (_, ref) in info.refs do
      for t in st.targetsOf st.nodes.length ref do
        let .interval _ _ _ (some parent) := t.capture | continue
        unless (st.tyOf parent).isSome do throw s!"{parent} has no type"
        let other := { st with nodes := st.nodes.map fun n => if n.name == parent then { n with ty := wrong } else n }
        if info.argumentsFormed other then throw s!"a slice of bytes, {parent}, is taken for one of u64"
        parents := parents + 1
  return parents

private def problemsOf (c : Case) : List String :=
  match followRun DeclaredPlaces.params c.text with
  | .error e => [e]
  | .ok r =>
    (match calls r with
      | .error e => [e]
      | .ok n => if n == c.parents then [] else [s!"{n} slices of another reference reach mark, not {c.parents}"]) ++
    (match changed r c with
      | .error e => [e]
      | .ok ps => if ps == c.written then [] else [s!"mark wrote {ps}, not {c.written}"]) ++
    (match failures DeclaredPlaces.params c.text with
      | .error e => [e]
      | .ok fs => (fs.filter fun f => f.live && f.known).map SelectedReferences.Failure.text) ++
    unfinished "the code" c.text

private def report (cs : List Case) : IO Unit := do
  let bad := cs.flatMap fun c => (problemsOf c).map fun x => s!"{c.what}: {x}"
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

#eval report cases

-- The same slice as in the case with each run bound, written as one place.
#eval report [
  cubeCase "a slice below two selected rows" [call "&cube[0_u64..2_u64][1_u64][0_u64..2_u64][0_u64][1_u64..3_u64]"]
    (slot 1 ++ cell 0 1)]

-- The element that place's base leads to, with no slice of it and no call.
#eval show IO Unit from do
  let text := program "" (cube ++ ["  let a = cube[0_u64..2_u64][1_u64][0_u64..2_u64][0_u64][2_u64];", "  let e = a;"])
  if (treeOf text).isNone then throw (IO.userError "no source tree")
  let bad := unfinished "an element below two ranges" text
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end NestedSlices
