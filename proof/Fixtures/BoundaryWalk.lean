import Whitefoot.ReadProgram.LinkedSource
import Fixtures.ProgramSource
import Whitefoot.ReadProgram.BoundaryGraph
import Whitefoot.SiteJudges

/-! # PAR-1 follows formal boundaries and CALL-6 follows only mutual calls. -/

namespace Kernel.ReadProgram.Fixtures.BoundaryWalk

-- PAR-1 follows a function parameter of a nominal type even when none
-- of its fields mentions a cell. The two signatures differ only by result.
private def indirect := bundle
  "struct Factory<fn make() -> result: DecisionCell pure> {
  tag: u64;
}

struct Counter<fn make() -> result: u64 pure> {
  tag: u64;
}

fn fresh() -> result: DecisionCell pure {
  return fresh();
}

fn zero() -> result: u64 pure {
  return 0_u64;
}

fn factory(f: &Factory<fn fresh>) -> result: unit pure {
  return unit;
}

fn counter(f: &Counter<fn zero>) -> result: unit pure {
  return unit;
}

interface Visit {
  fn see(c: &DecisionCell) -> result: unit pure;
}

fn ignore(c: &DecisionCell) -> result: unit pure {
  return unit;
}

binding Observer : Visit {
  see = ignore;
}

fn observe<interface Visit>() -> result: unit pure {
  return unit;
}

struct Task<fn work() -> result: unit pure> {
  tag: u64;
}

fn invoke<fn see(c: &DecisionCell) -> result: unit pure>() -> result: unit pure {
  return unit;
}

fn count<fn get() -> result: u64 pure>() -> result: unit pure {
  return unit;
}

fn plain_task(t: &Task<fn count::<fn zero>>) -> result: unit pure {
  return unit;
}

fn cell_task(t: &Task<fn invoke::<fn ignore>>) -> result: unit pure {
  return unit;
}

fn main() -> result: unit pure {
  observe::<Observer>();
  return unit;
}
"

#eval show IO Unit from do
  let b := builtOf given indirect
  let o := outerOf b
  let some g := BoundaryGraph.read b o | throw <| IO.userError "missing indirect graph"
  let j := g.judges (judgesOfTable (rowInputs b o (selectedOf b)) b.source [])
  for (name, want) in [("counter", false), ("factory", true), ("observe", true),
      ("plain_task", false), ("cell_task", true)] do
    let some c := b.callables.find? (fun c => match c.inst.fn with
      | .decl _ n => n == name
      | _ => false) | throw <| IO.userError s!"missing indirect callable {name}"
    let some calls := g.calls [c.name] | throw <| IO.userError s!"missing boundary {name}"
    unless j.reachesWord calls == want do throw <| IO.userError s!"wrong indirect reach for {name}"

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

fn plain_apply<fn visit(x: u64) -> result: unit pure>() -> result: unit pure {
  return unit;
}

fn outer<fn work() -> result: unit pure>() -> result: unit pure {
  return work();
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
  outer::<fn apply::<fn direct>>();
  outer::<fn plain_apply::<fn scalar>>();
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
  -- Both work parameters have the same signature. Only one actual leads
  -- through its own function parameter to a one-word cell.
  for (inner, word) in [("apply", true), ("plain_apply", false)] do
    let some c := b.callables.find? (fun c => match c.inst.fn, c.inst.fns with
      | .decl _ "outer", [a] => match a.fn with
        | .decl _ n => n == inner
        | _ => false
      | _, _ => false) | throw <| IO.userError s!"missing outer of {inner}"
    let some calls := graph.calls [c.name] | throw <| IO.userError s!"no boundary for {c.name}"
    unless judges.reachesWord calls == word do
      throw <| IO.userError s!"wrong nested reachability for outer of {inner}"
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
