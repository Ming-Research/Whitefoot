import Whitefoot.CallProof.AccessTurns
import Whitefoot.Determinism
import Fixtures.MemberOrigins
import Whitefoot.ConcurrencyProof.ReleasePrefix

/-! # Comparing recorded accesses on paths to a common endpoint -/

namespace Probe.AccessComparison

open Kernel Probe.Concurrency Probe.ConcurrencyCounterexamples Probe.MemberOrigins

/-- A program access can be recognized at the endpoint even when the
selected path through its launch has a different last step. -/
example {C P : Type} [Code C P] {c : C} {env : Env} {u v : Machine P} {i : Nat}
    (reach : Reaches c env (Machine.start c) u) (later : Reaches c env u v)
    (seen : i < u.trace.size) (program : u.objectReleaseAt i = false) :
    v.objectReleaseAt i = false := by
  rw [← ChildEvents.releaseAt_reaches reach later seen, program]

-- The handle transfer consumes a binding. The queued cleanup consumes
-- the word itself. At the preceding cut that index does not yet exist.
#guard (afterSteps wordCleanup takeAll (wordRace.dropLast)).any fun before =>
  (afterSteps wordCleanup takeAll wordRace).any fun after =>
    let j := before.trace.size
    !before.objectReleaseAt j && after.objectReleaseAt j &&
    before.trace.toList.zipIdx.any fun (e, i) =>
      e.kind == .access ⟨.consume, v ([], 0) "h", false, false⟩ &&
      !before.objectReleaseAt i && !after.objectReleaseAt i

end Probe.AccessComparison

namespace Probe.AccessComparison

open Kernel Kernel.CallProof

/-- Two numbered runs need not number the writing turn alike. The
event index, even inside a longer block, identifies its input root. -/
example {C P : Type} [Code C P] {c : C} {env : Env}
    (values : StartArgsAreValues c) (guards : GuardsNameNoWord c)
    (rows : RowsNameTheirPlaces c env.unordered)
    {xs ys : Nat → Machine P} {p q t u i : Nat} {e : Event} {a : Access}
    (x : RunTo c env xs p) (y : RunTo c env ys q) (same : xs p = ys q)
    {m : Machine P} {s : StepSource} (reach : Reaches c env (Machine.start c) m)
    (free : ¬ Race m.trace) (last : stepAt c env m s = some (xs p))
    (tx : t < p) (uy : u < q) (ex : AtTurn xs t i e) (ey : AtTurn ys u i e)
    (kind : e.kind = .access a) :
    (xs t).store.root? a.place.root = (ys u).store.root? a.place.root := by
  exact (compareAccessTurns values guards rows x y same reach free last tx uy ex ey kind).root

end Probe.AccessComparison
