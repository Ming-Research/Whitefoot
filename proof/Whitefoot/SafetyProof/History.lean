import Whitefoot.SafetyProof.LaunchOrder

/-! # Counts and launch evidence on each history, including after a join -/

namespace Kernel.PrefixInduction
open ReadyArrivalsProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T}

abbrev TraceProperty := Machine SourcePt → List (Machine SourcePt) → Prop

/-- The outer bound justifies requests on *other* histories. The inner
induction peels one actual turn, preserving the exact earlier list. -/
theorem walkHistories (X : TraceProperty)
    (initial : Before c env (Histories c env X) (Machine.start c) → X (Machine.start c) [])
    (next : ∀ u xs s m, Execution c env (u :: xs) → stepAt c env u s = some m →
      X u xs → Before c env (Histories c env X) m → X m (u :: xs))
    {m : Machine SourcePt} {xs} (run : Execution c env (m :: xs)) : X m xs := by
  suffices ∀ bound (z : Machine SourcePt) ys, Execution c env (z :: ys) →
      z.taken < bound → X z ys from this _ m xs run (Nat.lt_succ_self _)
  intro bound
  induction bound with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ bound shorter =>
    have past (z : Machine SourcePt) (limit : z.taken < bound + 1) :
        Before c env (Histories c env X) z := by
      intro a b s reach step rest ys ex
      have lt := StrandSteps.taken_lt reach step
      have le := StrandSteps.taken_le (reach.tail step) rest
      exact shorter a ys ex (by omega)
    intro z ys
    induction ys generalizing z with
    | nil =>
      intro ex limit
      have eq : z = Machine.start c := ex
      subst z
      exact initial (past _ limit)
    | cons u xs ih =>
      intro ex limit
      obtain ⟨⟨s, step⟩, prev⟩ : (∃ s, stepAt c env u s = some z) ∧ Execution c env (u :: xs) := ex
      obtain ⟨ms, path, eq, _⟩ := indexed prev
      have reach : Reaches c env (Machine.start c) u := eq ▸ path.started (Nat.le_refl _)
      exact next u xs s z prev step (ih u prev (Nat.lt_trans (StrandSteps.taken_lt reach step) limit))
        (past z limit)

/-- The two facts needed at a later launch are obtained separately. -/
structure Grounds (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T) : Prop where
  own : SeparatesAsOwn7 c.code J r
  apart : WidenedApartHolds c env J r
  words : WritesSpareWords c env r

def LaunchAt (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop :=
  ∀ f, LaunchingAt c env m f → LaunchFactsHoldAt J r m f

theorem Grounds.atSite (g : Grounds c env J r) {m} (facts : LaunchAt c env J r m) :
    AtLaunch c env J r m :=
  atLaunch_of g.own fun f launch => ⟨facts f launch, g.apart m f launch, g.words m f launch⟩

structure Finished (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop where
  count : HandlesCountedIn m
  order : Ordered m
  facts : LaunchAt c env J r m

/-- X is the evidence specific to this history. Its producer has a count
and order before deriving the current answers and outgoing rows. -/
structure OrderedRules (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (X : TraceProperty) : Prop where
  count : ∀ m xs, Execution c env (m :: xs) → NoneTaken m →
    Before c env (Histories c env (fun u ys => X u ys ∧ Prior c env J r u)) m → HandlesCountedIn m
  finish : ∀ m xs, Execution c env (m :: xs) → NoneTaken m →
    Before c env (Histories c env (fun u ys => X u ys ∧ Prior c env J r u)) m →
    HandlesCountedIn m → Ordered m → X m xs
  launch : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → X m xs → Ordered m → LaunchAt c env J r m

variable {X : TraceProperty}

theorem orderedHistory (h : SiteInputs c env J r) (g : Grounds c env J r)
    (rules : OrderedRules c env J r X) {m xs} (ex : Execution c env (m :: xs)) (none : NoneTaken m) :
    X m xs ∧ Finished c env J r m := by
  refine prefixes (fun u ys => X u ys ∧ Finished c env J r u) ?_ ex none
  intro z ys run clean past
  have before : Before c env (Histories c env (fun u zs => X u zs ∧ Prior c env J r u)) z := by
    intro u v s reach edge path zs priorRun
    obtain ⟨priorX, done⟩ := past u v s reach edge path zs priorRun
    exact ⟨priorX, fun x mem => clean x (members_of_reaches reach (.step u v z s edge path) mem),
      done.count, done.order, g.atSite done.facts⟩
  have count := rules.count z ys run clean before
  have order := h.arrival run (before.project fun _ _ _ result => result.2) count
  have now := rules.finish z ys run clean before count order
  exact ⟨now, count, order, rules.launch z ys run clean now order⟩

/-- The count covers the first taken edge too. Only an already overlapping
source needs additional access coverage. No callback receives RaceFreeRuns. -/
structure TakenRules (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (X : TraceProperty) : Prop where
  count : ∀ u xs s m, Execution c env (u :: xs) → stepAt c env u s = some m → ¬ NoneTaken m →
    (NoneTaken u → X u xs) → Finished c env J r u → Before c env (Finished c env J r) m → HandlesCountedIn m
  cover : ∀ u xs s m, Execution c env (u :: xs) → stepAt c env u s = some m → ¬ NoneTaken u →
    Before c env (Finished c env J r) m → HandlesCountedIn m →
    CoveredIn (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m
  launch : ∀ m xs, Execution c env (m :: xs) → ¬ NoneTaken m →
    Before c env (Finished c env J r) m → HandlesCountedIn m → Ordered m → LaunchAt c env J r m

theorem fullHistory (h : SiteInputs c env J r) (g : Grounds c env J r)
    (rules : OrderedRules c env J r X) (taken : TakenRules c env J r X)
    {m xs} (ex : Execution c env (m :: xs)) : Finished c env J r m := by
  refine walkHistories (fun z _ => Finished c env J r z) ?_ ?_ ex
  · intro _
    exact (orderedHistory h g rules (m := Machine.start c) (xs := []) rfl
      (by intro x mem; cases mem)).2
  intro u ys s z prev edge old past
  have run : Execution c env (z :: u :: ys) :=
    show (∃ t, stepAt c env u t = some z) ∧ Execution c env (u :: ys) from ⟨⟨s, edge⟩, prev⟩
  by_cases clean : NoneTaken z
  · exact (orderedHistory h g rules run clean).2
  have before := past.project (K := Finished c env J r) fun _ _ _ result => result
  have count := taken.count u ys s z prev edge clean
    (fun none => (orderedHistory h g rules prev none).1) old before
  obtain ⟨ms, path, eq, _⟩ := indexed prev
  have reach : Reaches c env (Machine.start c) u := eq ▸ path.started (Nat.le_refl _)
  have cover : CoveredIn (viewsAt c r.views z) (denotesAt c env (launchDenotes r) z) z := by
    by_cases none : NoneTaken u
    · exact LaunchAccesses.coveredAfterNone reach edge none
    exact taken.cover u ys s z prev edge none before count
  have order := h.step reach edge old.order
    (fun _ _ _ a b d => g.atSite (before _ _ _ a b d).facts) cover
    (fun _ _ _ a b d => (before _ _ _ a b d).count) count
  exact ⟨count, order, taken.launch z _ run clean before count order⟩

end Kernel.PrefixInduction
