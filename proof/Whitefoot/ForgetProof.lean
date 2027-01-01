module

public import Whitefoot.StepCongr

/-!
# A step respects forgetting

Two machines that are equal once their traces between host events and their
strands' step counts are forgotten differ in nothing a step reads but the
count of steps, which only the exhaustion test reads (`forgetCongr`). So a
step keeps them so, by the walk of `StepCongr.lean`.

The machines also keep the traces they began with, each followed by the same
new events, since every operation appends to both what it appends to one. So
a step from a projected machine records the events of the step itself
(`stepBy_forget_events`).
-/

@[expose] public section


namespace Kernel
namespace ForgetProof

open StepCongr

variable {C P : Type} {a b : Machine P} {T U : Array Event}

/-- The machines agree up to forgetting, and each trace is its base trace,
`T` or `U`, with the same events after it. -/
def Agree (T U : Array Event) (a b : Machine P) : Prop :=
  a.forget = b.forget ∧ ∃ es : Array Event, a.trace = T ++ es ∧ b.trace = U ++ es

theorem Agree.view {α : Type} (h : Agree T U a b) (f : Machine P → α) :
    f a.forget = f b.forget := congrArg f h.1

theorem Agree.lookup (h : Agree T U a b) (s : StrandId) :
    Lookup (fun _ _ => True) (fun ws vs => ws = vs) (a.strand? s) (b.strand? s) := by
  have he := h.view (fun m : Machine P => m.strand? s)
  rw [Machine.forget_strand?, Machine.forget_strand?] at he
  cases ha : a.strand? s with
  | none =>
    cases hb : b.strand? s with
    | none => exact .absent
    | some => simp [ha, hb] at he
  | some x =>
    cases hb : b.strand? s with
    | none => simp [ha, hb] at he
    | some y =>
      simp only [ha, hb, Option.map_some, Option.some.injEq] at he
      have hx : x = { y with steps := x.steps } :=
        congrArg (fun z : Strand P => { z with steps := x.steps }) he
      rw [hx]
      exact .found y x.steps y.windows trivial rfl

theorem Agree.origin (h : Agree T U a b) (s : StrandId) : a.originOf s = b.originOf s := by
  unfold Machine.originOf
  rcases (h.lookup s).out with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

theorem Agree.noteLaunch (h : Agree T U a b) (o : StrandId) (site : Nat) (pt : P) :
    Agree T U (a.noteLaunch o site pt) (b.noteLaunch o site pt) :=
  ⟨h.view (fun m : Machine P => m.noteLaunch o site pt), h.2⟩

theorem Agree.push (h : Agree T U a b) (st : Strand P) :
    Agree T U { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] } := by
  have he := h.view (fun m => ({ m with strands := m.strands ++ [st.unstep] } : Machine P))
  exact ⟨by simpa only [Machine.forget, List.map_append, List.map_cons, List.map_nil] using he, h.2⟩

private theorem forget_set (m : Machine P) (st : Strand P) :
    (m.setStrand st).forget = m.forget.setStrand st.unstep := by
  have he : Strand.unstep ∘ (fun x : Strand P => if x.id == st.id then st else x) =
      (fun x : Strand P => if x.id == st.unstep.id then st.unstep else x) ∘ Strand.unstep := by
    funext x
    simp only [Function.comp_apply, Strand.unstep]
    by_cases h : (x.id == st.id) = true <;> simp [h]
  simp only [Machine.setStrand, Machine.forget, List.map_map, he]

theorem Agree.set (h : Agree T U a b) {x y : Strand P} (hs : x.unstep = y.unstep) :
    Agree T U (a.setStrand x) (b.setStrand y) := by
  refine ⟨?_, h.2⟩
  rw [forget_set, forget_set, h.1, hs]

theorem Agree.append (h : Agree T U a b) (es : Array Event) :
    Agree T U { a with trace := a.trace ++ es } { b with trace := b.trace ++ es } := by
  have ht := h.view (fun m : Machine P => m.trace.toList)
  simp only [Machine.forget, history, List.toList_toArray] at ht
  have he := h.view (fun m => ({ m with trace := (history (b.trace ++ es)).toArray } : Machine P))
  obtain ⟨xs, hx, hy⟩ := h.2
  refine ⟨?_, xs ++ es, ?_, ?_⟩
  · simpa only [Machine.forget, history, Array.toList_append, List.filter_append, ht] using he
  · simp only [hx, Array.append_assoc]
  · simp only [hy, Array.append_assoc]

theorem Agree.emit (h : Agree T U a b) (s : StrandId) (ks : List EvKind) :
    Agree T U (a.emit s ks) (b.emit s ks) := by
  have hn : Agree T U (a.noteBindings ks) (b.noteBindings ks) :=
    ⟨h.view (·.noteBindings ks), h.2⟩
  have hr : a.record = b.record := h.view Machine.record
  simp only [Machine.emit, h.origin]
  by_cases ha : a.record = true
  · rw [ite_eq_left ha, ite_eq_left (hr.symm.trans ha)]
    exact hn.append _
  · rw [ite_eq_right ha, ite_eq_right (fun hb : b.record = true => ha (hr.trans hb))]
    exact hn

theorem Agree.emitEnds (h : Agree T U a b) (s : StrandId) (acts : List ActId) :
    Agree T U (a.emit s (acts.flatMap (activationEnd a))) (b.emit s (acts.flatMap (activationEnd b))) := by
  have ht : a.store = b.store := h.view Machine.store
  have hs : a.endedBindings = b.endedBindings := h.view Machine.endedBindings
  have same : activationEnd a = activationEnd b := by
    funext act
    simp only [activationEnd, ht, hs]
  rw [same]
  exact h.emit s _

theorem Agree.busy (h : Agree T U a b) (s : StrandId) (o : ObjId) :
    (a.strands.any fun x => x.id != s && x.holding.contains o) =
      (b.strands.any fun x => x.id != s && x.holding.contains o) := by
  have he := h.view (fun m : Machine P => m.strands.any fun x => x.id != s && x.holding.contains o)
  simp only [Machine.forget, List.any_map] at he
  exact he

/-- Machines equal after forgetting agree on all a step reads. -/
private theorem forgetCongr (T U : Array Event) (s : StrandId) :
    Congr (P := P) s (Agree T U) (fun s t => s = t) (fun _ _ => True)
      (fun ws vs => ws = vs) where
  stores := equalStores
  next _ := trivial
  store h := h.view Machine.store
  obj h o := h.view (fun m : Machine P => m.obj? o)
  walk h o := h.view (fun m : Machine P => m.walk? o)
  counts h x := h.view (fun m : Machine P => m.counts x)
  lookup h := h.lookup
  privateUses h g := by
    have he := h.view (fun m : Machine P => m.strands.any g.usesPrivate)
    simp only [Machine.forget, List.any_map] at he
    exact he
  busy h := h.busy
  ended h := h.view Machine.ended
  shared h := h.view Machine.shared
  hostDone h := h.view Machine.hostDone
  ends h := h.view Machine.ends
  withStore {_ _ s _} h e := by
    subst e
    exact ⟨h.view (fun m => ({ m with store := s } : Machine P)), h.2⟩
  finish h v := ⟨h.view (fun m => ({ m with ended := some v } : Machine P)), h.2⟩
  setObj {_ _} h {o _} _ v _ := ⟨h.view (fun m : Machine P => m.setObj o v), h.2⟩
  newObj h o v w := ⟨h.view (fun m => ({ m with objects := m.objects ++ [(o, v)],
                                                walks := m.walks ++ [(o, w)] } : Machine P)), h.2⟩
  setCounts h x c := ⟨h.view (fun m : Machine P => m.setCounts x c), h.2⟩
  note h o site pt := ⟨h.view (fun m : Machine P => m.noteLaunch o site pt), h.2⟩
  push h st _ := h.push st
  key h x := ⟨h.view (fun m => ({ m with members := m.members ++ [x] } : Machine P)), h.2⟩
  set {_ _} h {_ _} hs _ := h.set (by obtain ⟨_, _, rfl, _, rfl⟩ := hs; rfl)
  emit h ks _ := h.emit s ks
  emitEnds h := h.emitEnds s
  drops h acts := ⟨h.view (·.dropActivations acts), h.2⟩
  retryWindows g {_ _} h := congrArg g.survivingWindows h
  retire h g := by
    refine ⟨?_, h.2⟩
    have eq := h.view (fun m => { g.retire m with retiredTaken := 0 })
    simp only [GuardAttempt.retire, List.any_map, Machine.setCounts, Machine.forget, List.filter_map] at eq ⊢
    exact eq
  commits h es := ⟨h.view (fun m : Machine P => commit m es), h.2⟩

private theorem forgetRows [Code C P] (T U : Array Event) (s : StrandId) (c : C) :
    Rows (P := P) s (Agree T U) (fun s t => s = t) (fun _ _ => True) (fun ws vs => ws = vs) c c :=
  exactRows (forgetCongr T U s) (fun h => h.emit s) (fun h => h.view Machine.windowMember)
    (fun h => h.view Machine.memberWindows) c

private theorem noExhaustion {env : Env} (hx : ∀ s n, env.exhaust s n = false) (m : Machine P) :
    m.exhausted env = false := by
  simp [Machine.exhausted, hx]

theorem Agree.step [Code C P] (h : Agree T U a b) (c : C) (env : Env) (s : StrandId)
    (hx : ∀ s n, env.exhaust s n = false) :
    (stepStrand c env a s).map Machine.forget = (stepStrand c env b s).map Machine.forget := by
  have step := (forgetCongr T U s).step (forgetRows T U s c) h env ((noExhaustion hx a).trans (noExhaustion hx b).symm)
  generalize stepStrand c env a s = x at step ⊢
  generalize stepStrand c env b s = y at step ⊢
  cases step with
  | next hm es => exact congrArg (StrandStep.next · es) hm.1
  | stop | completed | absent => rfl

theorem Agree.by [Code C P] (h : Agree T U a b) (c : C) (env : Env) (s : StrandId)
    (hx : ∀ s n, env.exhaust s n = false) :
    (stepBy c env a s = none ∧ stepBy c env b s = none) ∨
      ∃ m n, Agree T U m n ∧ stepBy c env a s = some m ∧ stepBy c env b s = some n :=
  (forgetCongr T U s).by (forgetRows T U s c) h env ((noExhaustion hx a).trans (noExhaustion hx b).symm)

/-- A machine and its projection agree, each trace its own base. -/
private theorem agree_forget (m : Machine P) : Agree m.forget.trace m.trace m.forget m :=
  ⟨m.forget_forget, #[], by simp, by simp⟩

end ForgetProof

open ForgetProof

theorem stepsIgnoreTraceAndCounts : StepsIgnoreTraceAndCounts :=
  fun _ _ _ c env m s hx => (agree_forget m).step c env s hx

/-- The inputs also allow the same step. The effect counters used to
commit it are separate from each strand's count of steps. -/
theorem stepBy_forget {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (hx : ∀ x n, env.exhaust x n = false) :
    (stepBy c env m.forget s).map Machine.forget = (stepBy c env m s).map Machine.forget := by
  rcases (agree_forget m).by c env s hx with ⟨ha, hb⟩ | ⟨_, _, hm, ha, hb⟩ <;> rw [ha, hb]
  exact congrArg some hm.1

/-- From two machines alike up to forgetting a strand's step adds the same
events to the trace of each. -/
theorem stepBy_alike_events {C P : Type} [Code C P] {c : C} {env : Env} {a b n : Machine P} {s : StrandId}
    (alike : a.forget = b.forget) (hx : ∀ x k, env.exhaust x k = false) (hs : stepBy c env b s = some n) :
    ∃ x, stepBy c env a s = some x ∧ x.forget = n.forget ∧
      ∃ es : Array Event, x.trace = a.trace ++ es ∧ n.trace = b.trace ++ es := by
  have agree : Agree a.trace b.trace a b := ⟨alike, #[], by simp, by simp⟩
  rcases agree.by c env s hx with ⟨_, hb⟩ | ⟨x, y, h, ha, hb⟩
  · cases hb.symm.trans hs
  · cases hb.symm.trans hs
    exact ⟨x, ha, h.1, h.2⟩

/-- The step from the projection also adds the events the step itself adds:
both traces are the ones the steps began with, followed by the same
events. -/
theorem stepBy_forget_events {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    (hx : ∀ x k, env.exhaust x k = false) (hs : stepBy c env m s = some n) :
    ∃ x, stepBy c env m.forget s = some x ∧ x.forget = n.forget ∧
      ∃ es : Array Event, x.trace = m.forget.trace ++ es ∧ n.trace = m.trace ++ es :=
  stepBy_alike_events m.forget_forget hx hs

end Kernel
