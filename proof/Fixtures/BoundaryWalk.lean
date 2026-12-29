import Fixtures.ProgramSource
import Whitefoot.ReadProgram.BoundaryGraph
import Whitefoot.SiteJudges

/-! # PAR-1 follows formal boundaries and CALL-6 follows only mutual calls. -/

namespace Kernel.ReadProgram.Fixtures.BoundaryWalk

private def program := bundle
  "struct Holder {
  cell: DecisionCell;
}

struct Plain {
  value: u64;
}

fn direct(c: &DecisionCell) -> result: unit pure {
  return unit;
}

fn field(h: &Holder) -> result: unit pure {
  return unit;
}

fn argument(c: &Array<DecisionCell, 2>) -> result: unit pure {
  return unit;
}

fn scalar(x: u64) -> result: unit pure {
  return unit;
}

fn array(a: &Array<u64, 2>) -> result: unit pure {
  return unit;
}

fn plain(p: &Plain) -> result: unit pure {
  return unit;
}

fn apply<fn visit(c: &DecisionCell) -> result: unit pure>() -> result: unit pure {
  return unit;
}

fn left() -> result: unit pure {
  right();
  return unit;
}

fn right() -> result: unit pure {
  left();
  scalar(x: 1_u64);
  return unit;
}

fn main() -> result: unit pure {
  apply::<fn direct>();
  return unit;
}
"

private def check : IO Unit := do
  let b := builtOf given program
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let names := b.callables.filterMap fun c => match c.inst.fn with
    | .decl _ n => some (n, c.name)
    | _ => none
  let some graph := BoundaryGraph.read b o | throw <| IO.userError "missing graph"
  let judges := graph.judges (judgesOfTable prm b.source [])
  for (n, word) in [("direct", true), ("field", true), ("argument", true), ("scalar", false),
      ("array", false), ("plain", false), ("apply", true), ("main", false)] do
    let some fn := names.lookup n | throw <| IO.userError s!"missing {n} in {names}"
    let some calls := graph.calls [fn] | throw <| IO.userError s!"no boundary for {n}"
    unless judges.reachesWord calls == word do throw <| IO.userError s!"wrong word reachability for {n}"
  let I := chapterInput b o prm
  let some l := names.lookup "left" | throw <| IO.userError "missing left"
  let some r := names.lookup "right" | throw <| IO.userError "missing right"
  let some x := names.lookup "scalar" | throw <| IO.userError "missing scalar"
  unless I.component l == [l, r] && I.component r == [r, l] && I.component x == [x] do
    throw <| IO.userError s!"wrong components {I.component l} {I.component r} {I.component x}"

#eval check

#print axioms component_iff
#print axioms BoundaryGraph.reach

end Kernel.ReadProgram.Fixtures.BoundaryWalk
