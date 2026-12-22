import Whitefoot.ConcurrencyProof.ChildEventsFine

/-! # The events of a control and a step a strand owes (#1600)

The events a control appends make no access at a frozen value's or a word's
root but the write that creates an object, which the origin of the creating
frame names; the steps a strand owes append none but the consumption of a
release (`ChildQueue.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type}

section Steps

variable {z : StrandId} {env' : Env} {m u : Machine P} {t : Strand P} {f : Frame P}
  {fs : List (Frame P)} {accs : List Access} {eff e : List Effect}

theorem fineNon (k : EvKind) (h : NonAcc k) : Fine z k := Fine.of_nonAcc h

theorem fineEnd (x : Machine P) (act : ActId) : ∀ k ∈ activationEnd x act, Fine z k :=
  fun k hk => Fine.of_nonAcc (activationEnd_nonAcc x act k hk)

/-- A last return adds at most the scope end of the activation it ends. -/
theorem fineLast {n : Machine P} (h : Adds (Fine z) m n) (s : StrandId) (act : ActId) :
    Adds (Fine z) m (n.lastReturn s act) := by
  rcases Machine.lastReturn_cases n s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit (fineEnd _ _)).dropOne _

/-- A return appends no access at an object's root. -/
theorem returnFine {results : List Owned}
    (step : applyControl env' m t f fs (.ret results) accs eff = .next u e) : Adds (Fine z) m u := by
  have h := Adds.refl (R := Fine z) m
  simp only [applyControl] at step
  split at step
  · cases step
  split at step
  · cases step
    refine (h.finish _).emit ?_
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact Fine.of_nonAcc (fun _ e => nomatch e)
  cases fs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step; exact h.set _)
      | (cases step; exact (fineLast h _ _).set _)
      | (cases step; exact (fineWrite h ‹_›).set _)
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step; exact (fineWrites ((h.emit (fineEnd _ _)).dropOne _) ‹_›).set _)

/-- A control that does not wait and ends no atomic statement, in a frame
running in the subtree of `z`, appends no access at an object's root but the
write that creates an object born there. -/
theorem controlFine {ctl : Control P} (hz : z <+: f.origin) (calm : ctl.waits = false)
    (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (step : applyControl env' m t f fs ctl accs eff = .next u e) : Adds (Fine z) m u := by
  have h := Adds.refl (R := Fine z) m
  cases ctl with
  | goto next =>
    simp only [applyControl] at step
    cases step
    exact h.set _
  | call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact (((h.store _).emit (fun k hk => fineNon k (bindEvents_nonAcc _ _ k hk))).counts _ _).set _
  | ret results => exact returnFine step
  | tail entry args rel =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step
         exact (((h.store _).emit (fun k hk => fineNon k (bindEvents_nonAcc _ _ k hk))).counts _ _).set _)
  | start => simp [Control.waits] at calm
  | join => simp [Control.waits] at calm
  | joinOne => simp [Control.waits] at calm
  | overlap entries cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact (addsLaunch (fun _ => fineNon _ (fun _ e => nomatch e))
        (fun act args k hk => fineNon k (bindEvents_nonAcc act args k hk)) (h.counts _ _)).set _
    · cases step
      refine Adds.set (Adds.emit ?_ ?_) _
      · refine Adds.same h ?_
        exact (inOrderTrace _ _ _ _ _).trans rfl
      · intro k hk
        obtain ⟨⟨g, entry, args⟩, _, hk'⟩ := List.mem_flatMap.mp hk
        exact fineNon k (bindEvents_nonAcc _ _ k hk')
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w created
    cases step
    exact ((fineCreate hz h created).counts _ _).set _
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w shared
    cases step
    exact (fineShare h shared).set _
  | close => simp [Control.waits] at calm
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    apply Adds.set
    split
    · exact h
    · refine h.emit ?_
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact fineNon _ (fun _ e => nomatch e)
  | atomicBegin => simp [Control.waits] at calm
  | atomicEnd next => exact (notEnd next rfl).elim
  | host fn args waits dest writes next =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step
         refine Adds.set (Adds.emit (Adds.counts h _ _) ?_) _
         intro k hk
         obtain rfl := List.mem_singleton.mp hk
         exact fineNon _ (fun _ e => nomatch e))
      | (cases step
         refine Adds.set (fineWrite (fineWrites (Adds.emit (Adds.counts h _ _) ?_) ‹_›) ‹_›) _
         intro k hk
         obtain rfl := List.mem_singleton.mp hk
         exact fineNon _ (fun _ e => nomatch e))
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w written
    cases step
    exact ((fineWrite h written).counts _ _).set _
  | endExecution => simp [Control.waits] at calm

/-- A step a strand owes, of an end of life that no close receives or the
retirement of an activation, appends no access. -/
theorem pendingFine {owed : Pending} (noRecv : ∀ o r, owed = .endOfLife o r → r = none)
    (notRelease : ∀ p w, owed ≠ .release p w) {t' : Strand P}
    (step : pendingStep m t' owed = .next u e) : Adds (Fine z) m u := by
  have h := Adds.refl (R := Fine z) m
  cases owed with
  | release p w => exact (notRelease p w rfl).elim
  | endOfLife o r' =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    rename_i w qs run
    cases step
    have hr : r' = none := noRecv o r' rfl
    subst hr
    exact (addsLife (fun k hk => fineNon k hk) h run).set _
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      exact ((h.emit (fineEnd _ _)).dropOne _).set _

end Steps

end ChildEvents
end Kernel
