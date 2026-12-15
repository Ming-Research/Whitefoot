import Whitefoot.OverlapCaseWalk
import Whitefoot.PremiseForms

/-!
# The walks of the first case of automatic overlap with every per-machine premise's form

The kernel follows every interleaving of the case's code (`OverlapCase.lean`)
from its start, by `decide +kernel`, under the choice that overlaps nothing
(`overlapCase_premises_inOrder`) and under the one that takes its site
(`overlapCase_premises_taken`), testing at each machine every form of part
L12's per-machine premises (`premisesAt`, `PremiseForms.lean`) with the case's
views and the places they stand for (`overlapCaseSitesOf`), and that orders
naming one host effect and one end cover the machine (`ordersWithin`). Nothing
is tested where no strand has a step beyond what each machine's test asks:
the walks of `OverlapCaseWalk.lean` test the ends. No sequence of steps takes
`overlapCaseWalkSteps` steps, as those walks show.

`OverlapCasePremises.lean` turns the two walks into the case's premises.
-/

namespace Kernel

/-- The views of the case's sites and the places their places stand for. -/
def overlapCaseSitesOf : SitesOf SitePlace := { view := overlapCaseCode.views, place := sitePlace? }

/-- The test at each machine of the case's code under the choice `e`. -/
def overlapCasePremisesNode (e : Env) (m : Machine SourcePt) : Bool :=
  premisesAt overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e ([], 0) m && ordersWithin 0 1 1 m

/-- Every interleaving of the case's code under the choice that overlaps
nothing, with every order open, passes `overlapCasePremisesNode` at each
machine within `overlapCaseWalkSteps` steps. -/
theorem overlapCase_premises_inOrder :
    walk overlapCaseCode ({} : Env).unordered (overlapCasePremisesNode {}) (fun _ _ => ())
      (fun _ _ => true) overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  decide +kernel

/-- Every interleaving of the case's code under the choice that takes its
site, with every order open, passes the same test within the same number of
steps. -/
theorem overlapCase_premises_taken :
    walk overlapCaseCode overlapTaken.unordered (overlapCasePremisesNode overlapTaken) (fun _ _ => ())
      (fun _ _ => true) overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  decide +kernel

end Kernel
