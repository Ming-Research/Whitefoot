import Whitefoot.ReadProgram.Parallel
import Fixtures.BoundaryWalk
import Fixtures.ProgramCalls
import Fixtures.CallForms

namespace Review2266
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
def parcel (claim : Bool) := [
  "nocopy struct Parcel {",
  "  state: Shared<DecisionCell>;",
  "}",
  "fn wrap_cell() -> result: Parcel pure {",
  "  let cell = decision_cell_new();"] ++
  (if claim then ["  let verdict = claim_written(cell: &cell);"] else []) ++ [
  "  let state = shared_new::<DecisionCell>(value: move cell);",
  "  let bundle = Parcel(state: move state);",
  "  return move bundle;",
  "}"] ++ CallForms.mainOf ["  let saved = wrap_cell();", "  let second = 1_u64;", CallForms.exits "0_u8"]

def indirect := bundle "fn fresh() -> result: DecisionCell pure {
  return decision_cell_new();
}

fn wrap_cell<fn make() -> result: DecisionCell pure>() -> result: u64 pure {
  return 1_u64;
}

fn main() -> result: unit pure {
  let saved = wrap_cell::<fn fresh>();
  let second = 1_u64;
  return unit;
}
"

-- The two-member view is the program reader's own, including its judges.
-- Change just the call nodes and the graph fields to test PAR-1.
def compareReaders (input : SourceProgram) (diagnostics : Nat) : Bool := Id.run do
  let .ok r := readParallel given input | return false
  let some graph := BoundaryGraph.read r.built r.outer | return false
  let some c := r.built.callables.find? (fun c => match c.inst.fn with
    | .decl _ n => n == "wrap_cell"
    | _ => false) | return false
  let some calls := graph.calls [c.name] | return false
  let pt : SourcePt := {fn := "main", pos := [0]}
  let some site := r.code.siteAt pt | return false
  let v := r.views pt
  let .run [a,d] := v | return false
  let updated := SiteView.run [{a with calls},d]
  let j := graph.judges r.judges
  return r.unread.length == diagnostics && r.answers.isSome == (diagnostics == 0) &&
    site.count == 2 && sitePermitted r.code.base.params r.code.base.source site &&
    boundaryNodesOf r.code.base.source c.name == [] && a.calls.isEmpty &&
    !r.judges.reachesWord a.calls && v.permits r.judges &&
    j.reachesWord calls && !updated.permits j

#guard [false,true].all fun claim =>
  compareReaders (processBundle (FirstCaseCorners.textOf (parcel claim))) 1
#guard compareReaders indirect 0
end Review2266
