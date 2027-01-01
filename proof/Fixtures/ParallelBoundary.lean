import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.BoundaryWalk
import Fixtures.ProgramCalls
import Fixtures.CallForms

namespace ParallelBoundary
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

def indirectText : String := "fn fresh() -> result: DecisionCell pure {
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

def indirect := bundle indirectText

-- Probe the candidate directly as well as the selected sites.
def compareReaders (input : SourceProgram) (diagnostics : Nat) : Bool := Id.run do
  let .ok r := readParallel given input | return false
  let some graph := BoundaryGraph.read r.built r.outer | return false
  let some c := r.built.callables.find? (fun c => match c.inst.fn with
    | .decl _ n => n == "wrap_cell"
    | _ => false) | return false
  let some calls := graph.calls [c.name] | return false
  let pt : SourcePt := {fn := "main", pos := [0]}
  let site : SourceSite := {fn := "main", first := [0], count := 2, form := .run}
  let some ms := site.members r.code.base.params r.code.base.source | return false
  let some v := site.view r.code.base.source (ms.map Prod.fst) | return false
  let a := v.member 0
  return r.unread.length == diagnostics && r.answers.isSome == (diagnostics == 0) &&
    (r.code.siteAt pt).isNone && !sitePermitted r.code.base.params r.code.base.source site &&
    boundaryNodesOf r.code.base.source c.name == [] && a.calls == calls &&
    r.judges.reachesWord a.calls && !v.permits r.judges &&
    (graph.judges r.judges).reachesWord calls

#guard [false,true].all fun claim =>
  compareReaders (processBundle (FirstCaseCorners.textOf (parcel claim))) 0
#guard compareReaders indirect 0

-- With a scalar result the same call is a permitted first member.
def scalar := bundle ((indirectText.replace "DecisionCell" "u64").replace "decision_cell_new()" "0_u64")

#guard (readParallel given scalar).toOption.any fun r =>
  let pt : SourcePt := {fn := "main", pos := [0]}
  let v := r.views pt
  r.unread.isEmpty && (r.code.siteAt pt).any fun s =>
    s.count == 2 && sitePermitted r.code.base.params r.code.base.source s &&
    !(v.member 0).calls.isEmpty && !r.judges.reachesWord (v.member 0).calls && v.permits r.judges
end ParallelBoundary
