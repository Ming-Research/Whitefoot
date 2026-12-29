import Fixtures.ProgramSource
import Whitefoot.ReadProgram.StateInputs
import Whitefoot.ReadProgram.WindowProof

/-! # The PRE-1 declarations as seen from source applications -/

namespace Kernel.ReadProgram.Fixtures.WindowInputs

private def program := bundle
  "fn main() -> result: unit pure {
  let w = slots_new::<u64, 4>();
  let d = slots_new::<u64, 4>();
  place_back(window: &w, value: 1_u64);
  let a = take_back(window: &w);
  insert_at(window: &w, index: 0_u64, value: a);
  let b = remove_at(window: &w, index: 0_u64);
  append(destination: &d, source: &w);
  split_off(source: &d, index: 0_u64, destination: &w);
  clear(window: &w);
  let cell = box_slots_new::<u64>(capacity: 1_u64);
  grow(cell: &cell, capacity: 3_u64);
  let pages = box_paged_new::<u64>(capacity: 1_u64);
  grow_paged(cell: &pages, capacity: 3_u64);
  let r = ring_new::<u64, 4>();
  place_front(window: &r, value: b);
  let c = take_front(window: &r);
  free_empty(window: move w);
  return unit;
}
"

private abbrev Record := Option String × List (String × Nat) × List (String × RowRegion)

private def expected (op : WinOp) : Record :=
  let len : SRowSelection := .measure "len"
  let one := fun (x : String) (sels : List SRowSelection) =>
    sels.map fun s => ((x, { path := [], selection := s }) : String × RowRegion)
  let window := fun ss => (some op.spelling, [("window", 0)], one "window" ss)
  match op with
  | .placeBack => window [len, .window "next"]
  | .takeBack => window [.window "last", len]
  | .insertAt => window [.window "filled", len, .window "next"]
  | .removeAt | .clear => window [.window "filled", len]
  | .append => (some "append", [("destination", 0), ("source", 1)],
      one "destination" [.window "free", len] ++ one "source" [.window "filled", len])
  | .splitOff => (some "split_off", [("source", 0), ("destination", 2)],
      one "source" [.window "filled", len] ++ one "destination" [.window "free", len])
  | .grow | .growPaged => (some op.spelling, [("cell", 0)], one "cell" [.whole])
  | .placeFront | .takeFront => window [.whole]
  | .freeEmpty => (none, [], [])

private def check : IO Unit := do
  let b := builtOf given program
  let o := outerOf b
  let I := chapterInput b o (rowInputs b o (selectedOf b))
  for row in windowRows do
    let op := row.op
    let some (a, _) := o.apps.find? (·.1.name == op.spelling)
      | throw <| IO.userError s!"missing {op.spelling}, read {o.apps.map (·.1.name)}"
    let got : Record := (I.rowOp a.id, I.rowRefs a.id, I.rowWrites a.id)
    let want := expected op
    unless got == want do throw <| IO.userError s!"{op.spelling}: {reprStr got} expected {reprStr want}"
    if op == .splitOff then
      for refs in [[], got.2.1.reverse] do
        if (got.1, refs, got.2.2) == want then throw <| IO.userError "accepted wrong split operands"

#eval check

#print axioms chapterInput_records
#print axioms chapterInput_windows

end Kernel.ReadProgram.Fixtures.WindowInputs
