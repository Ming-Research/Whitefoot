import Whitefoot.FirstCase
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The first case's two schedules

`FirstCaseReachable` (`FirstCase.lean`) says that two schedules of the first
concurrent case are reachable and that no execution passes both. Each
schedule is written here as the strands that step, in order, from the start;
a check computes the machines they pass through and tests the schedule's
situation on the started context's step that begins its atomic statement.
The kernel evaluates each check (`decide +kernel`), and a lemma turns a
passing check into the statement's proposition. As controls, each
schedule fails the other's check.

That no execution passes both rests on `StepsAppendToTheTrace`: the traces
after the two situations would both be prefixes of one trace, so one would
be a prefix of the other, while the first holds the started context's begin
and not the root context's atomic effect, and the trace before the second
holds that effect and not that begin.
-/

namespace Kernel

/-- The machine after steps of the strands `ss`, in turn, from `m`, each a
step `stepBy` allows; `none` where one is not. -/
def stepsAlong {C P : Type} [Code C P] (c : C) (env : Env) :
    List StrandId → Machine P → Option (Machine P)
  | [], m => some m
  | s :: ss, m =>
    match stepBy c env m s with
    | some m' => stepsAlong c env ss m'
    | none => none

theorem stepsAlong_reaches {C P : Type} [Code C P] {c : C} {env : Env} :
    ∀ (ss : List StrandId) (m n : Machine P), stepsAlong c env ss m = some n → Reaches c env m n
  | [], m, n, h => by
    have e : m = n := by simpa [stepsAlong] using h
    subst e
    exact Reaches.refl _
  | s :: ss, m, n, h => by
    cases hs : stepBy c env m s with
    | none => simp [stepsAlong, hs] at h
    | some m' =>
      have h' : stepsAlong c env ss m' = some n := by simpa [stepsAlong, hs] using h
      exact Reaches.step m m' n s hs (stepsAlong_reaches ss m' n h')

/-! ## The checks and what they establish -/

/-- The object strand `s` is at an atomic statement on, if any. -/
def atAtomic (m : Machine SourcePt) (s : StrandId) : Option ObjId :=
  match m.strand? s with
  | some st =>
    match st.mode with
    | .atomic o _ _ _ => some o
    | _ => none
  | none => none

/-- Whether the state of `o` holds the `u64` `n`. -/
def stateIs (m : Machine SourcePt) (o : ObjId) (n : Int) : Bool :=
  match m.store.get? ⟨.state o, []⟩ with
  | some (.owned (.int 64 false k)) => k == n
  | _ => false

/-- Whether strand `s`'s next step, under `env`, waits at the atomic
statement on `o`. -/
def waitsAtAtomic (env : Env) (m : Machine SourcePt) (s : StrandId) (o : ObjId) : Bool :=
  match stepStrand firstCaseCode env m s with
  | .stop x => decide (x = .waits (.atomic o))
  | _ => false

/-- Whether the trace of `m` holds no begin of the started context's and
that of `m'` holds one. -/
def beginsAtomic? (m m' : Machine SourcePt) : Bool :=
  !(m.trace.toList.any (isAtomicBeginOf [0])) && m'.trace.toList.any (isAtomicBeginOf [0])

/-- `ChildWaitsAtZero` of a step of the started context, as a check. -/
def waitsAtZero? (env : Env) (m m' : Machine SourcePt) : Bool :=
  beginsAtomic? m m' && !(m'.trace.toList.any (isAtomicEffectOf [])) &&
    match atAtomic m' [0] with
    | some o => stateIs m' o 0 && waitsAtAtomic env m' [0] o
    | none => false

/-- `ChildBeginsAtOne` of a step of the started context, as a check. -/
def beginsAtOne? (m m' : Machine SourcePt) : Bool :=
  beginsAtomic? m m' && m.trace.toList.any (isAtomicEffectOf []) &&
    match atAtomic m' [0] with
    | some o => stateIs m o 1 && stateIs m' o 1
    | none => false

/-- The steps `pre` from the start, then a step of the started context: the
machines before and after that step, if every step is allowed. -/
def childStepAfter (pre : List StrandId) : Option (Machine SourcePt × Machine SourcePt) :=
  match stepsAlong firstCaseCode firstCaseEnv pre (Machine.start firstCaseCode) with
  | some m =>
    match stepBy firstCaseCode firstCaseEnv m [0] with
    | some m' => some (m, m')
    | none => none
  | none => none

/-- Whether the steps `pre`, then the started context's step, reach the
first schedule's situation. -/
def checkWaitsAtZero (pre : List StrandId) : Bool :=
  match childStepAfter pre with
  | some (m, m') => waitsAtZero? firstCaseEnv m m'
  | none => false

/-- Whether the steps `pre`, then the started context's step, reach the
second schedule's situation. -/
def checkBeginsAtOne (pre : List StrandId) : Bool :=
  match childStepAfter pre with
  | some (m, m') => beginsAtOne? m m'
  | none => false

private theorem eq_false_of_not {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem atAtomic_some {m : Machine SourcePt} {s : StrandId} {o : ObjId}
    (h : atAtomic m s = some o) : AtAtomic m s o := by
  cases hst : m.strand? s with
  | none => simp [atAtomic, hst] at h
  | some st =>
    cases hm : st.mode with
    | atomic o' hd seen next =>
      have e : o' = o := by simpa [atAtomic, hst, hm] using h
      subst e
      exact ⟨st, hd, seen, next, hst, hm⟩
    | run => simp [atAtomic, hst, hm] at h
    | joining _ _ _ => simp [atAtomic, hst, hm] at h
    | host _ _ => simp [atAtomic, hst, hm] at h

theorem stateIs_holds {m : Machine SourcePt} {o : ObjId} {n : Int}
    (h : stateIs m o n = true) : StateHolds m o n := by
  unfold StateHolds
  unfold stateIs at h
  split at h
  · rename_i k hk
    have e : k = n := by simpa using h
    subst e
    exact hk
  · simp at h

theorem waitsAtAtomic_stop {env : Env} {m : Machine SourcePt} {s : StrandId} {o : ObjId}
    (h : waitsAtAtomic env m s o = true) :
    stepStrand firstCaseCode env m s = .stop (.waits (.atomic o)) := by
  unfold waitsAtAtomic at h
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · simp at h

theorem waitsAtZero_holds {env : Env} {m m' : Machine SourcePt}
    (step : stepBy firstCaseCode env m [0] = some m') (h : waitsAtZero? env m m' = true) :
    ChildWaitsAtZero env m m' := by
  simp only [waitsAtZero?, beginsAtomic?, Bool.and_eq_true] at h
  obtain ⟨⟨⟨noBegin, begin⟩, noEffect⟩, rest⟩ := h
  cases ha : atAtomic m' [0] with
  | none => simp [ha] at rest
  | some o =>
    simp only [ha, Bool.and_eq_true] at rest
    exact ⟨⟨step, eq_false_of_not noBegin, begin⟩, eq_false_of_not noEffect,
      o, atAtomic_some ha, stateIs_holds rest.1, waitsAtAtomic_stop rest.2⟩

theorem beginsAtOne_holds {env : Env} {m m' : Machine SourcePt}
    (step : stepBy firstCaseCode env m [0] = some m') (h : beginsAtOne? m m' = true) :
    ChildBeginsAtOne env m m' := by
  simp only [beginsAtOne?, beginsAtomic?, Bool.and_eq_true] at h
  obtain ⟨⟨⟨noBegin, begin⟩, effect⟩, rest⟩ := h
  cases ha : atAtomic m' [0] with
  | none => simp [ha] at rest
  | some o =>
    simp only [ha, Bool.and_eq_true] at rest
    exact ⟨⟨step, eq_false_of_not noBegin, begin⟩, effect,
      o, atAtomic_some ha, stateIs_holds rest.1, stateIs_holds rest.2⟩

theorem childStepAfter_some {pre : List StrandId} {m m' : Machine SourcePt}
    (h : childStepAfter pre = some (m, m')) :
    Reaches firstCaseCode firstCaseEnv (Machine.start firstCaseCode) m ∧
      stepBy firstCaseCode firstCaseEnv m [0] = some m' := by
  unfold childStepAfter at h
  split at h
  · rename_i a ha
    split at h
    · rename_i b hb
      cases h
      exact ⟨stepsAlong_reaches pre _ _ ha, hb⟩
    · simp at h
  · simp at h

theorem checkWaitsAtZero_holds {pre : List StrandId} (h : checkWaitsAtZero pre = true) :
    ∃ m m' : Machine SourcePt, Reaches firstCaseCode firstCaseEnv (Machine.start firstCaseCode) m ∧
      ChildWaitsAtZero firstCaseEnv m m' := by
  unfold checkWaitsAtZero at h
  split at h
  · rename_i m m' hp
    obtain ⟨reach, step⟩ := childStepAfter_some hp
    exact ⟨m, m', reach, waitsAtZero_holds step h⟩
  · simp at h

theorem checkBeginsAtOne_holds {pre : List StrandId} (h : checkBeginsAtOne pre = true) :
    ∃ m m' : Machine SourcePt, Reaches firstCaseCode firstCaseEnv (Machine.start firstCaseCode) m ∧
      ChildBeginsAtOne firstCaseEnv m m' := by
  unfold checkBeginsAtOne at h
  split at h
  · rename_i m m' hp
    obtain ⟨reach, step⟩ := childStepAfter_some hp
    exact ⟨m, m', reach, beginsAtOne_holds step h⟩
  · simp at h

/-! ## The two schedules -/

/-- The first schedule: the root context steps five times, to its start of
the context of `wait_until_set`; the started context's step that follows
begins its atomic statement while the state holds 0. -/
def waitsAtZeroSchedule : List StrandId := List.replicate 5 []

/-- The second schedule: the root context steps nine times, through its
atomic statement, which sets the state to 1 and completes; the started
context's step that follows begins its atomic statement. -/
def beginsAtOneSchedule : List StrandId := List.replicate 9 []

theorem firstCase_waitsAtZeroSchedule : checkWaitsAtZero waitsAtZeroSchedule = true := by
  decide +kernel

theorem firstCase_beginsAtOneSchedule : checkBeginsAtOne beginsAtOneSchedule = true := by
  decide +kernel

/-- Control: the first schedule is not the second's situation. -/
theorem firstCase_waitsAtZeroSchedule_fails_beginsAtOne :
    checkBeginsAtOne waitsAtZeroSchedule = false := by
  decide +kernel

/-- Control: the second schedule is not the first's situation. -/
theorem firstCase_beginsAtOneSchedule_fails_waitsAtZero :
    checkWaitsAtZero beginsAtOneSchedule = false := by
  decide +kernel

/-! ## No execution passes both -/

private theorem prefix_of_reaches {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    (start : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    m.trace.toList <+: n.trace.toList := by
  revert start
  induction path with
  | refl m => intro _; exact List.prefix_refl _
  | step m m' m'' s h _ ih =>
    intro start
    exact (stepsAppendToTheTrace _ _ c env m m' s start h).trans (ih (start.tail h))

private theorem any_of_prefix {α : Type} {l₁ l₂ : List α} {p : α → Bool} (h : l₁ <+: l₂)
    (a : l₁.any p = true) : l₂.any p = true := by
  obtain ⟨t, rfl⟩ := h
  simp [List.any_append, a]

private theorem prefixes_compare {α : Type} {l₁ l₂ l : List α} (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) :
    l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  obtain ⟨t₁, e₁⟩ := h₁
  obtain ⟨t₂, e₂⟩ := h₂
  rcases List.append_eq_append_iff.mp (e₁.trans e₂.symm) with ⟨a, h, _⟩ | ⟨c, h, _⟩
  · exact Or.inl ⟨a, h.symm⟩
  · exact Or.inr ⟨c, h.symm⟩

theorem firstCase_schedules_apart :
    ∀ (env : Env) (a a' b b' n : Machine SourcePt),
      Reaches firstCaseCode env (Machine.start firstCaseCode) a → ChildWaitsAtZero env a a' →
      Reaches firstCaseCode env (Machine.start firstCaseCode) b → ChildBeginsAtOne env b b' →
      Reaches firstCaseCode env a' n → Reaches firstCaseCode env b' n → False := by
  intro env a a' b b' n ra hA rb hB pa pb
  unfold ChildWaitsAtZero BeginsAtomic at hA
  unfold ChildBeginsAtOne BeginsAtomic at hB
  obtain ⟨⟨stepA, _, beginA⟩, noEffectA, _⟩ := hA
  obtain ⟨⟨stepB, noBeginB, _⟩, effectB, _⟩ := hB
  have ra' := ra.tail stepA
  have rb' := rb.tail stepB
  have toN : a'.trace.toList <+: n.trace.toList := prefix_of_reaches ra' pa
  have bToN : b.trace.toList <+: n.trace.toList :=
    (prefix_of_reaches rb (Reaches.step b b' b' [0] stepB (Reaches.refl b'))).trans
      (prefix_of_reaches rb' pb)
  rcases prefixes_compare toN bToN with h | h
  · exact absurd ((any_of_prefix h beginA).symm.trans noBeginB) (by decide)
  · exact absurd ((any_of_prefix h effectB).symm.trans noEffectA) (by decide)

theorem firstCaseReachable : FirstCaseReachable := by
  unfold FirstCaseReachable
  exact ⟨checkWaitsAtZero_holds firstCase_waitsAtZeroSchedule,
    checkBeginsAtOne_holds firstCase_beginsAtOneSchedule, firstCase_schedules_apart⟩

end Kernel
