module

public import Whitefoot.CleanupTransfers

/-!
# A taken member's step beside a step outside the member

The rearrangement of an overlapped execution into serial order
(`TakenReordersToSerial`) exchanges a step of a taken member with a
neighbouring step taken outside it, and at the end of the execution asks
whether the second stays available beside the first. Two statements say that
their labels allow it: `MemberStepsApart` of the storage and the objects the
two use, and `MemberStepsSpare` of guards, scopes and the relations of starting
and joining. `MemberPair.mayPass` puts them together.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- Source `l.source` takes a step from `m` to `m'` with every order open, and
`l` is its label. The step is no cleanup of a frozen or one-word object, which
a drained step has within it, and not the host's termination, which is no
drained step. -/
structure TakesStep [Code C P] (c : C) (env : Env) (m m' : Machine P) (l : DrainedLabel) : Prop where
  step : stepAt c env.unordered m l.source = some m'
  label : l = drainedLabelOf m m' l.source
  own : m.sourceCleans l.source = false
  strand : l.source ≠ .terminate

/-- `a` labels a step of a taken member that has not completed at `m`, and `b`
a step outside that member which its site's starter does not take. Both steps
are from `m`, or one follows the other with only the cleanup its own strand
owes between them.

The starter waits at the join until each member has completed, so it takes no
step beside one of the member's, and its join depends on the member's last. -/
structure MemberPair [Code C P] (c : C) (env : Env) (m : Machine P) (a b : DrainedLabel) : Prop where
  reached : Reaches c env.unordered (Machine.start c) m
  live : m.ended = none
  member : ∃ (z : StrandId) (k : MemberKey) (st : Strand P), (z, k) ∈ m.members ∧ k.taken = true ∧
    m.strand? z = some st ∧ st.completed = false ∧
    z <+: m.originOf a.source.concerns ∧ ¬ z <+: m.originOf b.source.concerns ∧
    m.originOf b.source.concerns ≠ k.origin
  placed :
    (∃ m₁ m₂, TakesStep c env m m₁ a ∧ TakesStep c env m m₂ b) ∨
    (∃ m₁ n m₂, TakesStep c env m m₁ a ∧ CleanupReaches c env (· = b.source.concerns) m₁ n ∧
      TakesStep c env n m₂ b) ∨
    ∃ m₁ n m₂, TakesStep c env m m₁ b ∧ CleanupReaches c env (· = a.source.concerns) m₁ n ∧
      TakesStep c env n m₂ a

/-- The step of the member and the step outside it use storage and objects
apart (`DrainedLabel.Apart`), and where both are from one machine they leave a
handle of each shared object whose handles both end: the handle a member's
further one was taken from outlives the member
(`MembersEndNoOutsideShared`). -/
def MemberStepsApart : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain)
    (m : Machine P) (a b : DrainedLabel),
    ChoiceFaithful (P := P) c env J T → HandlesFaithful (P := P) c env → MemberPair c env m a b →
    a.Apart b ∧
      ((∃ m₁ m₂, TakesStep c env m m₁ a ∧ TakesStep c env m m₂ b) → m.LeavesShared a b)

/-- Neither the step of the member nor the step outside it touches what the
other reads or changes that its events alone do not show
(`StepLabel.Spares`). The step outside may end the execution; the member's
never does. -/
def MemberStepsSpare : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain)
    (m : Machine P) (a b : DrainedLabel),
    ChoiceFaithful (P := P) c env J T → HandlesFaithful (P := P) c env → MemberPair c env m a b →
    b.beforeEnd.Spares a.toStepLabel ∧ a.Spares b.toStepLabel

theorem DrainedLabel.Apart.symm {x y : DrainedLabel} (h : x.Apart y) : y.Apart x := by
  obtain ⟨hs, ha, ho, hw⟩ := h
  refine ⟨fun e => hs e.symm, ?_, ?_, ?_⟩
  · intro e he e' he' a b ka kb o
    have o' : b.overlaps a = true := by
      simpa only [Access.overlaps, Place.overlaps, Bool.or_comm] using o
    exact (ha e' he' e he b a kb ka o').symm
  · intro e he e' he' o b b' ub ub'
    obtain ⟨u, nx, ny⟩ := ho e' he' e he o b' b ub' ub
    refine ⟨?_, ny, nx⟩
    simp only [EvKind.useApart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at u ⊢
    exact ⟨⟨u.1.1.symm, u.2⟩, u.1.2⟩
  · intro e he e' he' a b w ka kb ra rb
    exact (hw e' he' e he b a w kb ka rb ra).symm

theorem DrainedLabel.MayExchange.symm {x y : DrainedLabel} (h : x.MayExchange y) : y.MayExchange x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem DrainedLabel.Apart.beforeEnd {x y : DrainedLabel} (h : x.Apart y) : x.Apart y.beforeEnd := by
  have sub : ∀ e ∈ y.beforeEnd.events, e ∈ y.events := fun e he => (List.mem_filter.mp he).1
  obtain ⟨hs, ha, ho, hw⟩ := h
  exact ⟨hs, fun e he e' he' => ha e he e' (sub e' he'), fun e he e' he' => ho e he e' (sub e' he'),
    fun e he e' he' => hw e he e' (sub e' he')⟩

theorem DrainedLabel.spares_beforeEnd {x y : DrainedLabel} (h : x.Spares y.toStepLabel) :
    x.Spares y.beforeEnd.toStepLabel := by
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨start, join, ends, guard, acts, scopes⟩ := h.2 e he
  exact ⟨start, join, ends, guard, acts, fun e' he' => scopes e' (List.mem_filter.mp he').1⟩

/-- The step outside may pass the member's step; and the member's may pass the
step outside where that one does not end the execution. -/
theorem MemberPair.mayPass [Code C P] {c : C} {env : Env} {m : Machine P} {a b : DrainedLabel}
    (hApart : MemberStepsApart) (hSpare : MemberStepsSpare) {Q : Type} {J : Judges Q}
    {T : CellDomain} (facts : ChoiceFaithful (P := P) c env J T)
    (handles : HandlesFaithful (P := P) c env) (pair : MemberPair c env m a b) :
    a.MayPass b ∧ ((∀ e ∈ b.events, e.ending = false) → b.MayPass a) := by
  have apart := (hApart C P Q c env J T m a b facts handles pair).1
  obtain ⟨ofOutside, ofMember⟩ := hSpare C P Q c env J T m a b facts handles pair
  have pass : a.MayPass b := ⟨apart.beforeEnd, ofOutside, DrainedLabel.spares_beforeEnd ofMember⟩
  exact ⟨pass, fun ends =>
    (DrainedLabel.mayExchange_iff.mp (DrainedLabel.mayExchange_iff.mpr ⟨pass, ends⟩).symm).1⟩

end Kernel
