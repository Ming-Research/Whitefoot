import Whitefoot.OverlapCaseWalk
import Whitefoot.PremiseForms
import Whitefoot.WalkSplit

/-!
# The walks of the first case of automatic overlap with every per-machine premise's form

The kernel follows every interleaving of the case's code (`OverlapCase.lean`)
from its start, by `decide +kernel`, under the choice that overlaps nothing
(`overlapCase_premises_inOrder`) and under the one that takes its site
(`overlapCase_premises_taken`), testing at each machine every form of part
L12's per-machine premises (`premisesAt`, `PremiseForms.lean`) with the case's
views and the places they stand for (`overlapCaseSitesOf`), that orders
naming one host effect and one end cover the machine (`ordersWithin`), and
that a machine that has not ended has taken no ordered effect, so that those
orders cover the host's termination of it too. Nothing
is tested where no strand has a step beyond what each machine's test asks:
the walks of `OverlapCaseWalk.lean` test the ends. No sequence of steps takes
`overlapCaseWalkSteps` steps, as those walks show.

`OverlapCasePremises.lean` turns the two walks into the case's premises.
-/

namespace Kernel

/-- The views of the case's sites and the places their places stand for. -/
def overlapCaseSitesOf : SitesOf SitePlace := { view := overlapCaseCode.views, place := sitePlace? }

/-- The test at each machine of the case's code under the choice `e`: the
premises' forms, orders naming one host effect and one end cover it, and,
until it has ended, it has taken no ordered effect, so that the host's
termination of it is covered too. -/
def overlapCasePremisesNode (e : Env) (m : Machine SourcePt) : Bool :=
  premisesAt overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e ([], 0) m && ordersWithin 0 1 1 m &&
    (m.ended.isSome || ordersWithin 0 0 0 m)

/-- Every interleaving of the case's code under the choice that overlaps
nothing, with every order open, passes `overlapCasePremisesNode` at each
machine within `overlapCaseWalkSteps` steps. -/
theorem overlapCase_premises_inOrder :
    walk overlapCaseCode ({} : Env).unordered (overlapCasePremisesNode {}) (fun _ _ => ())
      (fun _ _ => true) overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  decide +kernel

-- After the two initializations and the launch, either member can take
-- the first step. Check the two branches separately so the kernel need
-- only hold one branch's machines at a time. The top checks coverage.
set_option Elab.async false

private def premisePaths : List (List Nat) :=
  pathsAt overlapCaseCode overlapTaken.unordered 4 (Machine.start overlapCaseCode)

private def premiseBranch : List Nat → Bool :=
  walkAt overlapCaseCode overlapTaken.unordered (overlapCasePremisesNode overlapTaken)
    (fun _ _ => ()) (fun _ _ => true) (overlapCaseWalkSteps - 4) () (Machine.start overlapCaseCode)

private theorem firstBranch : (premisePaths.take 1).all premiseBranch = true := by
  decide +kernel

private theorem remainingBranches : (premisePaths.drop 1).all premiseBranch = true := by
  decide +kernel

/-- Every interleaving of the case's code under the choice that takes its
site, with every order open, passes the same test within the same number of
steps. -/
theorem overlapCase_premises_taken :
    walk overlapCaseCode overlapTaken.unordered (overlapCasePremisesNode overlapTaken) (fun _ _ => ())
      (fun _ _ => true) overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  refine walk_of_split_at (done := premisePaths) (d := 4) (n := overlapCaseWalkSteps - 4) ?_ ?_
  · decide +kernel
  · change ∀ p ∈ premisePaths, premiseBranch p = true
    rw [← List.all_eq_true, ← List.take_append_drop 1 premisePaths, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨firstBranch, remainingBranches⟩

end Kernel
