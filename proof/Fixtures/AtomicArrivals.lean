import Fixtures.SelectedReferences

/-!
# The arrivals on the way where an atomic statement completes

`Fixtures/ArrivalMoments.lean` compares the references each arrival on the way
of a step counts valid with those the trace of the step's moment does. Here the
steps are of runs in which `p` refers into the state of an atomic statement and
outlives it, one that ends its block and one that leaves it by a `break`
[SHARE-2]. The completion is an event of the row, so the moment's trace has it,
and the edge has the leaving of the state's root for it (`ArrivalAt.leaving`).
-/

namespace AtomicArrivals

open ArrivalMoments SelectedReferences

/-- A `break` out of an atomic block, whose completion is a step of its own. -/
def leftEarly : String := waiting "" ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
  "  loop {", "    atomic value = &cell {", "      set p = &value^;", "      set value^ = 5_u64;", "      break;", "    }", "  }",
  "  let e = a;", "  let z = e;"]

def runs : List (List (Except String Step)) := [stateOutlived, leftEarly].map (stepsOf atomicParams ·)

/-- What a condition on the steps leaves over: the steps, or why one cannot be
checked. -/
def unmet (ok : Step → Bool) : List String :=
  runs.flatten.filterMap fun
    | .error e => some e
    | .ok s => if ok s then none else some s.text

-- Every arrival at a point, and every one between the bindings that leave at an
-- edge's end, counts the references valid that the moment's trace does.
#eval expectRun "seen" (·.isEmpty) (.ok (unmet fun s => s.seen.all (·.moment)))
-- And each holds what the moment's store does, the one before the bindings
-- leave included.
#eval expectRun "held" (·.isEmpty) (.ok (unmet fun s => s.made && s.seen.all fun x => x.held && x.placed))
#eval expectRun "leaving" (·.isEmpty) (.ok (unmet fun s => s.leaving.all (·.1)))
-- One before the completion does not: `p` is valid there, and the trace has the
-- completion. So `EdgeTaken` has the completion before the bindings' ends.
#eval expectRun "completing" (·.all fun n => n == 1)
  (.ok (runs.map fun steps => (steps.filter fun
    | .ok s => s.completing.any (!·.1)
    | .error _ => false).length) : Except String (List Nat))
-- The root the completion leaves is that of the state, `value^`, and in scope
-- before no statement. The binding `value` is, before each of the block, and
-- leaves at the end of a later edge, where `EdgeTaken` has it.
#eval expectRun "apart" (·.isEmpty) (.ok (unmet (·.apart.1)))
#eval expectRun "bindings" (·.all (·.contains true))
  (.ok (runs.map fun steps => steps.map fun
    | .ok s => !s.apart.2
    | .error _ => false) : Except String (List (List Bool)))
#eval expect "leftEarly" (·.isEmpty) (failures atomicParams leftEarly)

end AtomicArrivals
