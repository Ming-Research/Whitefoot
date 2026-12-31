import Fixtures.InPlaceResults
import Fixtures.SuppliedCallStates
import Whitefoot.RowActsStatements.Forms

/-!
# Return slots across a supplied body, a host and an operation (#2124)

The linked run and the operation run use different readings. Both inspect
the actual caller frame at resumption, including the width of each word.
-/

namespace ListCallValues

open Kernel Fixture

private def slots (ms : List (Machine SourcePt)) : List (Nat × List (Option Held)) :=
  ms.flatMap fun m => (readyOf m).filterMap fun (_, f) => do
    guard (f.point.fn == "values" && f.point.pos == [0] && [0, 22, 24, 17].contains f.point.phase)
    return (f.point.phase, [0, 1, 2].map fun i => m.store.get? (listSlot f.act i))

private def linked : SuppliedCallStates.Prog := {
  what := "a box and a host result after a source call"
  text := "fn first() -> x: u8 pure {
  return 3_u8;
}

fn values() -> (a: u8, b: Box<u8>, c: u8) pure {
  return first(), box_new::<u8>(value: 4_u8), std::probe::step(value: 5_u8, by: 2_u8);
}

fn main() -> status: std::process::ExitStatus pure {
  let (x, y, z) = values();
  let sum = x +wrap y.inner;
  let total = sum +wrap z;
  return std::process::exit_status(code: total);
}
"
  picks := [("box_new", [.int 8 false], [])]
  env := SuppliedCallStates.ends 0 14 [CallForms.codeV 7] }

private def word (n : Int) : Option Held := some (.owned (CallForms.codeV n))
private def box (n : Int) : Option Held := some (.owned (.agg true 0 (.full (CallForms.codeV n) .nil)))

private def resumed (a b c : Option Held) : List (Nat × List (Option Held)) :=
  [(0, [none, none, none]), (22, [a, none, none]), (24, [a, b, none]), (17, [a, b, c])]

#eval show IO Unit from do
  let some l := linked.linked | throw (IO.userError "could not link the return list")
  let ms := linked.run l
  let got := slots ms
  unless got == resumed (word 3) (box 4) (word 7) do
    throw (IO.userError s!"linked result slots: {repr got}")
  unless ms.any (fun m => (readyOf m).any fun (_, f) => f.point == Kernel.Prelude.suppliedPt 0) do
    throw (IO.userError "the box body was not entered")
  if got == resumed (word 9) (box 4) (word 7) || got == resumed (word 3) (box 5) (word 7) ||
      got == resumed (word 3) (box 4) (some (.owned (.int 64 false 7))) then
    throw (IO.userError "another value or width matched the linked result")

private def operation := DeclaredPlaces.program
  ("fn last() -> x: u64 pure {\n  return 9_u64;\n}\n\n" ++
   "fn values() -> (a: u64, b: u64, c: u64) pure {\n" ++
   "  return wrapped(a: 2_u64, b: 3_u64), wrapped(a: 3_u64, b: 4_u64), last();\n}\n\n")
  ["  let (x, y, z) = values();"]

private def wide (n : Int) : Option Held := some (.owned (.int 64 false n))

#eval show IO Unit from do
  let some tree := DeclaredPlaces.treeOf operation | throw (IO.userError "could not parse the operation list")
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let got := slots (DeclaredPlaces.machines { source := src, params := prm })
  unless got == resumed (wide 5) (wide 7) (wide 9) do
    throw (IO.userError s!"operation result slots: {repr got}")
  unless ([0, 22, 24, 17].map fun phase => pointGroup prm sp src { fn := "values", pos := [0], phase }) ==
      [.returning, .taking, .taking, .returning] do
    throw (IO.userError "wrong groups for the operation list")
  if got == resumed (word 5) (wide 7) (wide 9) || got == resumed (wide 5) (wide 8) (wide 9) then
    throw (IO.userError "another width or operation result matched")

end ListCallValues
