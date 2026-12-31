module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.OverlapCaseProof.PremisesPart0
public import Whitefoot.OverlapCaseProof.PremisesPart1

/-!
# The walks of the first case of automatic overlap with every per-machine premise's form

The kernel follows every interleaving of the case's code (`OverlapCase.lean`)
from its start, by `decide +kernel`, the longer walk in parts, under the choice that overlaps nothing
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

@[expose] public section


namespace Kernel

/-- Every interleaving of the case's code under the choice that overlaps
nothing, with every order open, passes `overlapCasePremisesNode` at each
machine within `overlapCaseWalkSteps` steps. -/
theorem overlapCase_premises_inOrder :
    walk overlapCaseCode ({} : Env).unordered (overlapCasePremisesNode {}) (fun _ _ => ())
      (fun _ _ => true) overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  decide +kernel

theorem overlapPremises_parts : ∀ k, k < overlapPremisesParts → overlapPremisesPart k = true
  | 0, _ => overlapPremises_part_0
  | 1, _ => overlapPremises_part_1
  | 2, _ => overlapPremises_part_2
  | 3, _ => overlapPremises_part_3
  | 4, _ => overlapPremises_part_4
  | 5, _ => overlapPremises_part_5
  | 6, _ => overlapPremises_part_6
  | 7, _ => overlapPremises_part_7
  | 8, _ => overlapPremises_part_8
  | 9, _ => overlapPremises_part_9
  | 10, _ => overlapPremises_part_10
  | 11, _ => overlapPremises_part_11
  | n + 12, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 12 n))

/-- Every interleaving of the case's code under the choice that takes its
site, with every order open, passes the same test within the same number of
steps. -/
theorem overlapCase_premises_taken :
    walk overlapCaseCode overlapTaken.unordered (overlapCasePremisesNode overlapTaken) (fun _ _ => ())
      (fun _ _ => true) overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true :=
  walk_of_split_at (paths := overlapCaseFrontier) (n := overlapCaseWalkSteps - overlapCaseSplit)
    (d := overlapCaseSplit) (by decide +kernel) (walkAt_of_parts (by decide) overlapPremises_parts)

end Kernel
