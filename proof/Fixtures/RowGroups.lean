import Fixtures.CallFormsTesting
import Fixtures.ArrivalMoments
import Fixtures.CountedEndpoints
import Fixtures.FunctionEnds

/-!
# The groups of the forms

`FormsReachEdges` is proved in four groups (`RowGroup`), and a point's group is
read off its statement and its phase. The guards name the points of a few
programs, among them each phase whose number two kinds of statement share.
-/

namespace RowGroups

open Kernel Fixture DeclaredPlaces

/-- The groups of these points of a function. -/
def groupsOf (text : String) (fn : String) (points : List (SPos × Nat)) (prm : RowParams := DeclaredPlaces.params) :
    List RowGroup :=
  (treeOf text).toList.flatMap fun tree =>
    points.map fun (pos, phase) =>
      pointGroup prm (declaredParams tree none) (readSource tree) { fn, pos, phase }

-- A call; both rows of a part's move; an expression of its own.
#guard groupsOf ArrivalMoments.parted "main" [([0], 0), ([0], 1), ([1], 0), ([2], 0), ([2], 11), ([3], 0)] ==
  [.taking, .taking, .plain, .taking, .taking, .plain]
-- A loop's entry, header and update; its body.
#guard groupsOf CountedEndpoints.counted "main" [([1], 0), ([1], 2), ([1], 3), ([1, 0, 0], 0)] ==
  [.taking, .taking, .taking, .plain]
-- A destructuring, and a match with the phases by which its arms are left.
#guard groupsOf CountedEndpoints.destructured "main" [([1], 0)] == [.taking]
#guard groupsOf CountedEndpoints.matched "main" [([2], 0), ([2], 20), ([2], 21), ([2, 0, 0], 0)] ==
  [.taking, .plain, .plain, .plain]
-- A propagation at either phase, a return, and a return's phases after it.
#guard groupsOf ArrivalMoments.propagated "go" [([6], 0), ([6], 1), ([6], 4), ([6], 13), ([7], 0), ([7], 4), ([7], 9)] ==
  [.returning, .returning, .returning, .returning, .returning, .returning, .returning]

-- The second row of a return and of a propagation that move a part.
#guard groupsOf ArrivalMoments.partReturned "go" [([4], 0), ([4], 11)] == [.taking, .returning]
#guard groupsOf ArrivalMoments.partPropagated "go" [([4], 0), ([4], 11)] == [.taking, .returning]
-- A returned list whose first expression is a value and whose second makes an
-- object: the first expression's row and the return of them all.
#guard groupsOf FunctionEnds.madeText "go" [([0], 0), ([0], 22), ([0], 17)] (LeavingAtomic.withVariants []) ==
  [.returning, .taking, .returning]

-- The first call returns to a holding row. The next call uses the held
-- part, then the last item has its own holding and completing rows.
#guard groupsOf CallFormsTesting.twoParts "parts"
  [([4], 0), ([4], 22), ([4], 23), ([4], 24), ([4], 25), ([4], 17)] ==
  [.returning, .taking, .taking, .taking, .taking, .returning]
#guard groupsOf gaveUp "give_up" [([3], 0), ([3], 21), ([3], 22), ([3], 17)] handling ==
  [.taking, .taking, .taking, .returning]
-- Reorder the two expressions to make handle creation the first row.
def objectFirst := SelectedReferences.waiting
  ("fn go(slot: &u64) -> (made: Shared<u64>, one: u64) reads(slot) {\n" ++
    "  return shared_new::<u64>(value: 3_u64), slot^;\n}\n\n")
  ["  let k = 7_u64;", "  let (cell, x) = go(slot: &k);"]

#guard groupsOf objectFirst "go" [([0], 0), ([0], 22), ([0], 17)]
  (LeavingAtomic.withVariants []) == [.sharing, .taking, .returning]

/-- The groups of these points of the first case's `main`: an object's
creation, a start, an atomic statement's entry, end and completion. -/
def firstGroups : List RowGroup :=
  [([0], 0), ([1, 0, 1], 0), ([1, 0, 2], 0), ([1, 0, 2], 7), ([1, 0, 2], 8)].map fun (pos, phase) =>
    pointGroup firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource { fn := "main", pos, phase }

#guard firstGroups == [.sharing, .sharing, .sharing, .sharing, .plain]

end RowGroups
