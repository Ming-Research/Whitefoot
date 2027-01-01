module

public import Whitefoot.ArgumentPaths
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.ConcurrencyProof.RaceFree
public import Whitefoot.ConcurrencyProof.HandlesOrdered
public import Whitefoot.ConcurrencyProof.StateAccesses
public import Whitefoot.ConcurrencyProof.StrandOrder

/-! # A call history and the machines strictly before its end -/

@[expose] public section


namespace Kernel.PrefixInduction
open ReadyArrivalsProof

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

/-- All reachable strict predecessors, along any path to the endpoint. -/
def Before (c : C) (env : Env) (K : Machine P → Prop) (m : Machine P) : Prop :=
  ∀ u v src, Reaches c env (Machine.start c) u →
    stepAt c env u src = some v → Reaches c env v m → K u

theorem Before.inclusive {K : Machine P → Prop} {m : Machine P}
    (past : Before c env K m) (now : K m) :
    ∀ u, PassesThrough c env m u → K u := by
  rintro u ⟨reach, path⟩
  cases path with
  | refl => exact now
  | step u v _ src step rest => exact past u v src reach step rest

/-- Keep every history of the predecessor. -/
def Histories (c : C) (env : Env) (X : Machine P → List (Machine P) → Prop) (u : Machine P) : Prop :=
  ∀ ys, Execution c env (u :: ys) → X u ys

/-- Forget the history only for a conclusion about the machine alone. -/
theorem Before.project {X : Machine P → List (Machine P) → Prop} {K : Machine P → Prop} {m : Machine P}
    (past : Before c env (Histories c env X) m)
    (get : ∀ u ys, Execution c env (u :: ys) → X u ys → K u) : Before c env K m := by
  intro u v src reach step rest
  obtain ⟨ys, run⟩ := execution_of_reaches reach
  exact get u ys run (past u v src reach step rest ys run)

/-- The recursive result is available on every history ending before
the destination, including histories outside the given list. -/
theorem prefixes (X : Machine P → List (Machine P) → Prop)
    (prove : ∀ m xs, Execution c env (m :: xs) → NoneTaken m →
      Before c env (Histories c env X) m → X m xs)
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
    intro u v s reach step path ys past
    have sub := members_of_reaches reach (.step u v z s step path)
    have lt := StrandSteps.taken_lt reach step
    have le := StrandSteps.taken_le (reach.tail step) path
    exact ih u ys past (fun x hx => none x (sub hx)) (by omega)

/-- A caller can keep the very same sequence at each earlier turn, even
when its witnesses depend on the entry call or the activation. -/
theorem indexedPrefixes (X : (Nat → Machine P) → Nat → Prop)
    (prove : ∀ ms n, RunTo c env ms n → NoneTaken (ms n) →
      Before c env (fun u => ∀ seq i, RunTo c env seq i → seq i = u → X seq i) (ms n) → X ms n)
    {ms : Nat → Machine P} {n : Nat} (run : RunTo c env ms n) (none : NoneTaken (ms n)) : X ms n := by
  let Y := fun (m : Machine P) (xs : List (Machine P)) =>
    ∀ seq i, RunTo c env seq i → seq i = m → prior seq i = xs → X seq i
  refine prefixes Y ?_ (actual run) none ms n run rfl rfl
  intro m xs _ order past seq i taken last _
  subst m
  apply prove seq i taken order
  intro u v src reach step path other j earlierRun eq
  subst u
  exact past _ v src reach step path _ (actual earlierRun) other j earlierRun rfl rfl

theorem orderStep {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {u m : Machine P} {s : StepSource}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u s = some m)
    (free : ¬ Race u.trace) (order : HandlesInOrder u)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V env) (values : StartArgsAreValues c)
    (covered : CoveredIn V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn c J V den env m) (localRows : RowsStayLocalIn c env m)
    (layered : RowsKeptBy (FrozenBorrow.Order.Supported c env V den m) c env m)
    (tails : FirstFrameTailsIn c V env m) (names : CopiesUnnamedIn c env m)
    (past : Before c env HandlesCountedIn m)
    (now : HandlesCountedIn m) : ¬ Race m.trace ∧ HandlesInOrder m := by
  have faith : StepsFaithful c env J V den m :=
    ⟨covered, positions, sites, localRows, layered, past.inclusive now, tails, names⟩
  exact raceFreeAndOrdered_step bindingsOrdered statesOrdered HolderOrder.handlesOrdered
    HolderOrder.frozenWordsOrdered sound choice values reach step faith free order

/-- An earlier machine of a sequence, with its own past, ends a suffix of the
history of a later one. -/
theorem prior_suffix (ms : Nat → Machine P) {k : Nat} :
    ∀ {n : Nat}, k ≤ n → (ms k :: prior ms k) <:+ (ms n :: prior ms n)
  | 0, le => by
    obtain rfl := Nat.le_zero.mp le
    exact List.suffix_refl _
  | n + 1, le => by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (prior_suffix ms (Nat.le_of_lt_succ lt)).trans (List.suffix_cons (ms (n + 1)) (ms n :: prior ms n))
    · exact List.suffix_refl _

end Kernel.PrefixInduction

namespace Kernel
open PrefixInduction

namespace SelectedPrefix

variable {P : Type} {ms : Nat → Machine P} {m : Machine P} {xs : List (Machine P)} {n : Nat}

theorem strictSuffix (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i := by
  induction n with
  | zero => have := sub.length_le; simp [prior] at this
  | succ n ih =>
    rw [prior] at sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨a,b⟩ := List.cons.inj eq
      exact ⟨n, Nat.lt_succ_self _, a, b⟩
    · obtain ⟨i,lt,a,b⟩ := ih shorter
      exact ⟨i, Nat.lt_succ_of_lt lt, a, b⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · exact ⟨n, Nat.le_refl _, List.cons.inj eq⟩
  · obtain ⟨i,lt,a,b⟩ := strictSuffix shorter
    exact ⟨i, Nat.le_of_lt lt, a, b⟩

end SelectedPrefix

end Kernel
