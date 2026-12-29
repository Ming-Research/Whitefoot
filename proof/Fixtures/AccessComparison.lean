import Fixtures.MemberOrigins
import Whitefoot.ConcurrencyProof.ChildObjectEvents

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
