import Fixtures.SecondCaseWalk
import Whitefoot.ArgumentPaths
import Whitefoot.ReadyArrivalsProof
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.ConcurrencyProof.RaceFree
import Whitefoot.ConcurrencyProof.HolderOrder
import Whitefoot.ConcurrencyProof.HandleMoves
import Whitefoot.ConcurrencyProof.HandleOrder
import Whitefoot.ConcurrencyProof.StateAccesses
import Whitefoot.ConcurrencyProof.StrandOrder

/-! # A call history and the machines strictly before its end -/

namespace PrefixInduction
open Kernel ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env}

def prior (ms : Nat → Machine P) : Nat → List (Machine P)
  | 0 => []
  | n + 1 => ms n :: prior ms n

theorem actual {ms : Nat → Machine P} {n : Nat} (run : RunTo c env ms n) :
    Execution c env (ms n :: prior ms n) := by
  induction n with
  | zero => exact run.1
  | succ n ih =>
    exact show (∃ src, stepAt c env (ms n) src = some (ms (n + 1))) ∧
        Execution c env (ms n :: prior ms n) from
      ⟨run.2 n (Nat.lt_succ_self n), ih ⟨run.1, fun i lt => run.2 i (Nat.lt_succ_of_lt lt)⟩⟩

theorem indexed {m : Machine P} {xs : List (Machine P)} (ex : Execution c env (m :: xs)) :
    ∃ ms, RunTo c env ms xs.length ∧ ms xs.length = m ∧ prior ms xs.length = xs := by
  induction xs generalizing m with
  | nil => exact ⟨fun _ => m, ⟨ex, by simp⟩, rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨step, old⟩ : (∃ s, stepAt c env a s = some m) ∧ Execution c env (a :: xs) := ex
    obtain ⟨ms, run, last, hist⟩ := ih old
    let next := fun i => if i ≤ xs.length then ms i else m
    have same (i) (le : i ≤ xs.length) : next i = ms i := ite_eq_left le
    have keep (n) (le : n ≤ xs.length) : prior next n = prior ms n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [prior, prior, same n (by omega), ih (by omega)]
    have endAt : next (xs.length + 1) = m := ite_eq_right (by omega)
    rw [List.length_cons]
    refine ⟨next, ⟨(same 0 (Nat.zero_le _)).trans run.1, ?_⟩, endAt, ?_⟩
    · intro i lt
      by_cases eq : i = xs.length
      · subst i
        rw [same _ (Nat.le_refl _), last, endAt]
        exact step
      · rw [same i (by omega), same (i + 1) (by omega)]
        exact run.2 i (by omega)
    · rw [prior, keep _ (Nat.le_refl _), hist, same _ (Nat.le_refl _), last]

theorem earlier {u v : Machine P} (reach : Reaches c env (Machine.start c) u)
    (path : Reaches c env u v) : u.taken ≤ v.taken := by
  induction path with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ step _ ih =>
    exact Nat.le_trans (Nat.le_of_lt (StrandSteps.taken_lt reach step)) (ih (reach.tail step))

/-- The recursive result is available on every history ending before
the destination, including histories outside the given list. -/
theorem prefixes (X : Machine P → List (Machine P) → Prop)
    (prove : ∀ m xs, Execution c env (m :: xs) → NoneTaken m →
      (∀ u v s, stepAt c env u s = some v → Reaches c env v m →
        ∀ ys, Execution c env (u :: ys) → X u ys) → X m xs)
    {m : Machine P} {xs : List (Machine P)} (ex : Execution c env (m :: xs)) (order : NoneTaken m) :
    X m xs := by
  suffices ∀ n (z : Machine P) zs, Execution c env (z :: zs) → NoneTaken z → z.taken < n → X z zs from
    this _ m xs ex order (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro z zs run none bound
    apply prove z zs run none
    intro u v s step path ys past
    have reach := execution_reaches past _ u (fromStart_last u ys)
    have sub := members_of_reaches reach (.step u v z s step path)
    have lt := StrandSteps.taken_lt reach step
    have le := earlier (reach.tail step) path
    exact ih u ys past (fun x hx => none x (sub hx)) (by omega)

theorem orderStep {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {u m : Machine P} {s : StepSource}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u s = some m)
    (free : ¬ Race u.trace) (order : HandlesInOrder u)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V env) (values : StartArgsAreValues c)
    (covered : CoveredIn V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn c J V den env m) (localRows : RowsStayLocalIn c env m)
    (tails : FirstFrameTailsIn c V env m) (names : CopiesUnnamedIn c env m)
    (past : ∀ x, PassesThrough c env m x → x.taken < m.taken → HandlesCountedIn x)
    (now : HandlesCountedIn m) : ¬ Race m.trace ∧ HandlesInOrder m := by
  have counts : ∀ x, PassesThrough c env m x → HandlesCountedIn x := by
    intro x p
    rcases p with ⟨before, path⟩
    cases path with
    | refl => exact now
    | step x y z src first rest =>
      exact past x ⟨before, .step _ _ _ src first rest⟩
        (Nat.lt_of_lt_of_le (StrandSteps.taken_lt before first) (earlier (before.tail first) rest))
  have faith : StepsFaithful c env J V den m := ⟨covered, positions, sites, localRows, counts, tails, names⟩
  have handles := handlesOrdered_of statementUsesOrdered handlesMove holdersKeepOrder
  have pre := prefix_of_reaches reach (.step _ _ _ s step (.refl _))
  exact ⟨raceFree_step pre free
    (bindingsOrdered C P Q c env J V den u m s sound choice values reach step faith free order)
    (statesOrdered C P Q c env J V den u m s sound choice values reach step faith free order)
    (frozenWordsOrdered_of handles C P Q c env J V den u m s sound choice values reach step faith free order),
    handles C P Q c env J V den u m s sound choice values reach step faith free order⟩

open SecondCaseRuns SecondCaseRuns.LoweredWalk OwnFixture

/-- Replay only the supplied history, oldest step first. -/
def snapshot (m : M) : List M → Snapshot
  | [] => initial
  | u :: us => advance (snapshot u us) m

def follows (m : M) (xs : List M) : Prop :=
  ∃ n, walk secondCaseLowered inputs node advance leaf n (snapshot m xs) m = true ∧
    (snapshot m xs).current = m ∧
    ∃ ms, RunTo secondCaseLowered inputs ms xs.length ∧ ms xs.length = m ∧ prior ms xs.length = xs

theorem second {m : M} {xs : List M} (ex : Execution secondCaseLowered inputs (m :: xs)) (none : NoneTaken m) :
    follows m xs := by
  refine prefixes follows ?_ ex none
  intro z zs run _ ih
  have history := indexed run
  cases zs with
  | nil =>
    have eq : z = start := run
    subst z
    exact ⟨128, walked, rfl, history⟩
  | cons u us =>
    obtain ⟨⟨s, step⟩, past⟩ : (∃ s, stepAt secondCaseLowered inputs u s = some z) ∧
        Execution secondCaseLowered inputs (u :: us) := run
    obtain ⟨n, ok, _⟩ := ih u z s step (.refl _) us past
    cases n with
    | zero => rw [walk_zero] at ok; cases ok
    | succ n => exact ⟨n, walk_step ok step, rfl, history⟩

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

#print axioms prefixes
#print axioms actual
#print axioms orderStep
#print axioms second

end PrefixInduction
