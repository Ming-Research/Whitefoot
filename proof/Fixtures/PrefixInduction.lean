import Fixtures.SecondCase
import Fixtures.SecondCaseJoint
import Whitefoot.SafetyProof.PrefixInduction

namespace PrefixInduction
open Kernel Kernel.PrefixInduction ReadyArrivalsProof
open SecondCaseRuns SecondCaseRuns.LoweredWalk OwnFixture

/-- Replay only the supplied history, oldest step first. -/
def snapshot (m : M) : List M → Moment
  | [] => firstMoment
  | u :: us => nextMoment (snapshot u us) m

def follows (m : M) (xs : List M) : Prop :=
  ∃ n, walk secondCaseLowered inputs nodeB nextMoment lastMoment n (snapshot m xs) m = true ∧
    (snapshot m xs).current = m ∧
    ∃ ms, RunTo secondCaseLowered inputs ms xs.length ∧ ms xs.length = m ∧ prior ms xs.length = xs

/-- Replay the previous turn on the same sequence, including its entry. -/
theorem replay {ms : Nat → M} {n : Nat} (run : RunTo secondCaseLowered inputs ms n)
    (none : NoneTaken (ms n)) :
    ∃ fuel, walk secondCaseLowered inputs nodeB nextMoment lastMoment fuel (snapshot (ms n) (prior ms n)) (ms n) = true ∧
      (snapshot (ms n) (prior ms n)).current = ms n := by
  refine indexedPrefixes (fun seq i =>
    ∃ fuel, walk secondCaseLowered inputs nodeB nextMoment lastMoment fuel (snapshot (seq i) (prior seq i)) (seq i) = true ∧
      (snapshot (seq i) (prior seq i)).current = seq i) ?_ run none
  intro seq i taken _ ih
  cases i with
  | zero =>
    rw [taken.1, prior, snapshot]
    have initial : firstMoment.current = start := visit_current.1
    exact ⟨128, enumerated, initial⟩
  | succ i =>
    obtain ⟨s, step⟩ := taken.2 i (Nat.lt_succ_self i)
    have past : RunTo secondCaseLowered inputs seq i :=
      ⟨taken.1, fun j lt => taken.2 j (Nat.lt_succ_of_lt lt)⟩
    have reach := execution_reaches (actual past) _ _ (fromStart_last _ _)
    obtain ⟨fuel, ok, _⟩ := ih _ _ s reach step (.refl _) seq i past rfl
    cases fuel with
    | zero => rw [walk_zero] at ok; cases ok
    | succ fuel => exact ⟨fuel, walk_step ok step, visit_current.1⟩

theorem second {m : M} {xs : List M} (ex : Execution secondCaseLowered inputs (m :: xs)) (none : NoneTaken m) :
    follows m xs := by
  obtain ⟨ms, run, last, hist⟩ := indexed ex
  have result := replay run (last.symm ▸ none)
  rw [last, hist] at result
  obtain ⟨fuel, ok, current⟩ := result
  exact ⟨fuel, ok, current, ms, run, last, hist⟩

def visits (ms : List M) : Option (List Pt) := do
  let points ← ms.zipIdx.mapM fun (m, i) => do
    guard m.members.isEmpty
    let xs := (ms.take i).reverse
    (readyOf m).mapM fun (s, f) => do
      let (fn, j, _, _) ← reading.aligned some secondCaseStateAt m s f xs
      guard ((fn, j) == f.point)
      pure (fn, j)
  pure (points.flatten.filter fun p => p.2 == 0 || p == (0, 2) || p == (0, 3) || p == (0, 6))

#guard visits loweredMachines == some [(0, 0), (1, 0), (0, 2), (2, 0), (0, 3), (0, 6)]
-- Lookup succeeds even with the machines reversed. The strict increase
-- required by stepAt distinguishes these two orders.
def increasing (ms : List M) : Bool :=
  (ms.zip ms.tail).all fun (x, y) => x.taken < y.taken

#guard increasing loweredMachines
#guard (visits loweredMachines.reverse).isSome && !increasing loweredMachines.reverse

-- Use the given source history for order and project counts across all paths.
example {C P Q : Type} [Code C P] {c : C} {env : Env}
    {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {u m : Machine P} {xs : List (Machine P)} {s : StepSource}
    (run : Execution c env (u :: xs)) (step : stepAt c env u s = some m)
    (past : Before c env (Histories c env fun x _ =>
      HandlesCountedIn x ∧ ¬ Race x.trace ∧ HandlesInOrder x) m)
    (now : HandlesCountedIn m)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V env) (values : StartArgsAreValues c)
    (covered : CoveredIn V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn c J V den env m) (localRows : RowsStayLocalIn c env m)
    (layered : RowsKeptBy (FrozenBorrow.Order.Supported c env V den m) c env m)
    (tails : FirstFrameTailsIn c V env m) (names : CopiesUnnamedIn c env m) :
    ¬ Race m.trace ∧ HandlesInOrder m := by
  have reach := execution_reaches run _ u (fromStart_last u xs)
  obtain ⟨_, free, order⟩ := past u m s reach step (.refl _) xs run
  exact orderStep reach step free order sound choice values covered positions sites localRows layered tails names
    (past.project fun _ _ _ h => h.1) now

#print axioms prefixes
#print axioms actual
#print axioms orderStep
#print axioms second

end PrefixInduction
