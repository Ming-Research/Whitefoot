import Fixtures.MemberStores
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

/-- At the same recorded child start, compare the starter and the
launch frame before asking for any access by the child. -/
example {C P : Type} [Code C P] {c : C} {env : Env}
    {last u v w z : Machine P} {i : Nat} {s t : Strand P} {f g : Frame P}
    {child o : StrandId} {xs ys : List (P × List (String × Held))}
    {cs ds : List Cell} {p q : P}
    (I : Kernel.AccessComparison.Inputs c env)
    (X : Kernel.AccessComparison.Cut c env last i ⟨s.id, .start child, o, false⟩ u v (.strand s.id))
    (Y : Kernel.AccessComparison.Cut c env last i ⟨s.id, .start child, o, false⟩ w z (.strand t.id))
    (free : ¬ Race w.trace) (one : AtSite c u s f xs cs p) (two : AtSite c w t g ys ds q) :
    s = t ∧ f = g := by
  obtain ⟨_, _, _, eq⟩ := X.sameActor I Y free one.1 two.1
  subst t
  obtain ⟨_, left⟩ := one.2.2.2.1
  obtain ⟨_, right⟩ := two.2.2.2.1
  exact ⟨rfl, (List.cons.inj (left.symm.trans right)).1⟩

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

namespace ArgumentRuns.AccessComparison

open Kernel
open Probe (Pt v statusOwned)
open OwnFixture (full u)
open MemberStores (root same)

def tagged (n : Nat) : Owned := .agg false 1 (.full (full [u n]) .nil)

def leaf := root.below ([0] ++ Layout.slotPath 0)

def twice (done : Row Pt) : Row Pt :=
  .write leaf (.owned (u 2)) (.write leaf (.owned (u 3)) done)

/-- The sibling makes two silent turns, ending its call on the second.
The writer reads the reference and writes the same tagged payload twice. -/
def sibling : CaseCode := ⟨Probe.Dedup.Rows.ofFns [
  [initial (tagged 1), fun _ => .finish (.overlap
    [((1, 0), bound [("r", .ref root)]), ((2, 0), [])] [] (0, 2)), exit],
  [into "r" fun _ => twice (.finish (.ret []))],
  [fun _ => call 3 [] (2, 1), leave],
  [fun _ => goTo (3, 1), leave]], none⟩

def twoWrites (x y : Machine Pt) : Bool :=
  let writes := (stepAccesses x y).filter (·.2.writes)
  writes.map (·.2.place) == [leaf, leaf] &&
    x.store.root? root.root == some (.owned (tagged 1)) &&
    y.store.root? root.root == some (.owned (tagged 3))

def schedules : Option Bool := do
  let run := fun (m : Machine Pt) s => stepAt sibling env m (.strand s)
  let init ← run (Machine.start sibling) []
  let launch ← run init []
  let x ← run launch [1]
  let middle ← run x [1]
  let y ← run middle [1]
  let a ← run x [0]
  let b ← run y [0]
  let mid ← run a [1]
  let last ← run mid [1]
  return stepEvents x middle == [] && stepEvents middle y == [] &&
    decide (x.store ≠ y.store) && x.trace == y.trace && a.trace == b.trace &&
    twoWrites x a && twoWrites y b && same last b

#guard schedules == some true

/-- The last block has two writes and ends the execution. -/
def finalBlock : Option Bool := do
  let code : CaseCode := ⟨Probe.Dedup.Rows.ofFns [
    [initial (tagged 1), fun _ => twice (.finish (.ret [statusOwned 0]))]], none⟩
  let x ← stepAt code env (Machine.start code) (.strand [])
  let y ← stepAt code env x (.strand [])
  return twoWrites x y && y.ended.isSome && (stepAt code env y (.strand [])).isNone

#guard finalBlock == some true

end ArgumentRuns.AccessComparison
