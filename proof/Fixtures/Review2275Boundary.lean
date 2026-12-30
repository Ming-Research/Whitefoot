import Fixtures.Review2275
import Fixtures.BoundaryWalk
import Fixtures.ProgramCalls

namespace Review2275
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures Probe.WordCalls

-- Read exactly the helper's signature from the same main file, supplying the
-- process declarations for exit_status. Change only the boundary data of
-- the first member to see what the graph would do at the fixture site.
def compareReaders (claim : Bool) : Option Bool := do
  let input := processBundle (FirstCaseCorners.textOf (parcel claim))
  let b := builtOf given input
  let graph ← BoundaryGraph.read b (outerOf b)
  let c ← b.callables.find? fun c => match c.inst.fn with
    | .decl _ n => n == "wrap_cell"
    | _ => false
  let calls ← graph.calls [c.name]
  let (l, _) ← exampleLink true claim
  let sites := siteCodeOf {source := l.src, params := l.prm}
  let site ← sites.sites.find? fun s => s.fn == "main" && s.first == [0] && s.count == 2
  let members ← site.members l.prm l.src
  let [a, d] := members.map Prod.fst | none
  let old := SiteView.run [a,d]
  let updated := SiteView.run [{a with calls},d]
  let j := graph.judges sites.judges
  return boundaryNodesOf l.src "wrap_cell" == [] && !sites.judges.reachesWord a.calls &&
    old.permits sites.judges && j.reachesWord calls && !updated.permits j

#guard compareReaders false == some true
#guard compareReaders true == some true
end Review2275
