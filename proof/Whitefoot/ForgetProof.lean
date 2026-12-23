import Whitefoot.StepCongr

/-!
# A step respects forgetting

Two machines that are equal once their traces between host events and their
strands' step counts are forgotten differ in nothing a step reads but the
count of steps, which only the exhaustion test reads (`forgetCongr`). So a
step keeps them so, by the walk of `StepCongr.lean`.
-/

namespace Kernel
namespace ForgetProof

open StepCongr

variable {C P : Type} {a b : Machine P}

private def Agree (a b : Machine P) : Prop := a.forget = b.forget

private theorem Agree.view {α : Type} (h : Agree a b) (f : Machine P → α) :
    f a.forget = f b.forget := congrArg f h

private theorem Agree.lookup (h : Agree a b) (s : StrandId) :
    Lookup (fun _ _ => True) (a.strand? s) (b.strand? s) := by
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
      exact .found y x.steps trivial

private theorem Agree.origin (h : Agree a b) (s : StrandId) : a.originOf s = b.originOf s := by
  unfold Machine.originOf
  rcases (h.lookup s).out with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

private theorem Agree.push (h : Agree a b) (st : Strand P) :
    Agree { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] } := by
  have he := h.view (fun m => ({ m with strands := m.strands ++ [st.unstep] } : Machine P))
  simpa only [Agree, Machine.forget, List.map_append, List.map_cons, List.map_nil] using he

private theorem forget_set (m : Machine P) (st : Strand P) :
    (m.setStrand st).forget = m.forget.setStrand st.unstep := by
  have he : Strand.unstep ∘ (fun x : Strand P => if x.id == st.id then st else x) =
      (fun x : Strand P => if x.id == st.unstep.id then st.unstep else x) ∘ Strand.unstep := by
    funext x
    simp only [Function.comp_apply, Strand.unstep]
    by_cases h : (x.id == st.id) = true <;> simp [h]
  simp only [Machine.setStrand, Machine.forget, List.map_map, he]

private theorem Agree.set (h : Agree a b) {x y : Strand P} (hs : x.unstep = y.unstep) :
    Agree (a.setStrand x) (b.setStrand y) := by
  unfold Agree at *
  rw [forget_set, forget_set, h, hs]

private theorem Agree.append (h : Agree a b) (es : Array Event) :
    Agree { a with trace := a.trace ++ es } { b with trace := b.trace ++ es } := by
  have ht := h.view (fun m : Machine P => m.trace.toList)
  simp only [Machine.forget, history, List.toList_toArray] at ht
  have he := h.view (fun m => ({ m with trace := (history (b.trace ++ es)).toArray } : Machine P))
  simpa only [Agree, Machine.forget, history, Array.toList_append, List.filter_append, ht] using he

private theorem Agree.emit (h : Agree a b) (s : StrandId) (ks : List EvKind) :
    Agree (a.emit s ks) (b.emit s ks) := by
  have hn : Agree (a.noteBindings ks) (b.noteBindings ks) := h.view (·.noteBindings ks)
  have hr : a.record = b.record := h.view Machine.record
  simp only [Machine.emit, h.origin]
  by_cases ha : a.record = true
  · rw [ite_eq_left ha, ite_eq_left (hr.symm.trans ha)]
    exact hn.append _
  · rw [ite_eq_right ha, ite_eq_right (fun hb : b.record = true => ha (hr.trans hb))]
    exact hn

private theorem Agree.emitEnds (h : Agree a b) (s : StrandId) (acts : List ActId) :
    Agree (a.emit s (acts.flatMap (activationEnd a))) (b.emit s (acts.flatMap (activationEnd b))) := by
  have ht : a.store = b.store := h.view Machine.store
  have hs : a.endedBindings = b.endedBindings := h.view Machine.endedBindings
  have same : activationEnd a = activationEnd b := by
    funext act
    simp only [activationEnd, ht, hs]
  rw [same]
  exact h.emit s _

private theorem Agree.busy (h : Agree a b) (s : StrandId) (o : ObjId) :
    (a.strands.any fun x => x.id != s && x.holding.contains o) =
      (b.strands.any fun x => x.id != s && x.holding.contains o) := by
  have he := h.view (fun m : Machine P => m.strands.any fun x => x.id != s && x.holding.contains o)
  simp only [Machine.forget, List.any_map] at he
  exact he

private theorem storeCongr : StoreCongr (fun s t : Store => s = t) where
  like h := h ▸ ⟨.refl _, fun _ => rfl, fun _ => Iff.rfl⟩
  setRoot h _ _ := h ▸ rfl
  begins h _ := h ▸ rfl

/-- Machines equal after forgetting agree on all a step reads. -/
private theorem forgetCongr : Congr (P := P) Agree (fun s t => s = t) (fun _ _ => True) where
  stores := storeCongr
  next _ := trivial
  store h := h.view Machine.store
  obj h o := h.view (fun m : Machine P => m.obj? o)
  walk h o := h.view (fun m : Machine P => m.walk? o)
  counts h x := h.view (fun m : Machine P => m.counts x)
  lookup h := h.lookup
  busy h := h.busy
  ended h := h.view Machine.ended
  shared h := h.view Machine.shared
  hostDone h := h.view Machine.hostDone
  ends h := h.view Machine.ends
  withStore {_ _ s _} h e := by subst e; exact h.view (fun m => ({ m with store := s } : Machine P))
  finish h v := h.view (fun m => ({ m with ended := some v } : Machine P))
  setObj h o v := h.view (fun m : Machine P => m.setObj o v)
  newObj h o v w := h.view (fun m => ({ m with objects := m.objects ++ [(o, v)],
                                               walks := m.walks ++ [(o, w)] } : Machine P))
  setCounts h x c := h.view (fun m : Machine P => m.setCounts x c)
  push h := h.push
  key h x := h.view (fun m => ({ m with members := m.members ++ [x] } : Machine P))
  set h _ _ hs := h.set (by obtain ⟨_, rfl, _⟩ := hs; rfl)
  emit h := h.emit
  emitEnds h := h.emitEnds
  drops h acts := h.view (·.dropActivations acts)
  commits h es := h.view (fun m : Machine P => commit m es)

private theorem noExhaustion {env : Env} (hx : ∀ s n, env.exhaust s n = false) (m : Machine P) :
    m.exhausted env = false := by
  simp [Machine.exhausted, hx]

private theorem stepped [Code C P] (h : Agree a b) (c : C) (env : Env) (s : StrandId)
    (hx : ∀ s n, env.exhaust s n = false) :
    (stepStrand c env a s).map Machine.forget = (stepStrand c env b s).map Machine.forget := by
  have step := forgetCongr.step h c env s ((noExhaustion hx a).trans (noExhaustion hx b).symm)
  generalize stepStrand c env a s = x at step ⊢
  generalize stepStrand c env b s = y at step ⊢
  cases step with
  | next hm es => exact congrArg (StrandStep.next · es) hm
  | stop | completed | absent => rfl

private theorem steppedBy [Code C P] (h : Agree a b) (c : C) (env : Env) (s : StrandId)
    (hx : ∀ s n, env.exhaust s n = false) :
    (stepBy c env a s).map Machine.forget = (stepBy c env b s).map Machine.forget := by
  rcases forgetCongr.by h c env s ((noExhaustion hx a).trans (noExhaustion hx b).symm) with
    ⟨ha, hb⟩ | ⟨_, _, hm, ha, hb⟩ <;> rw [ha, hb]
  exact congrArg some hm

end ForgetProof

open ForgetProof

theorem stepsIgnoreTraceAndCounts : StepsIgnoreTraceAndCounts :=
  fun _ _ _ c env m s hx => stepped m.forget_forget c env s hx

/-- The inputs also allow the same step. The effect counters used to
commit it are separate from each strand's count of steps. -/
theorem stepBy_forget {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (hx : ∀ x n, env.exhaust x n = false) :
    (stepBy c env m.forget s).map Machine.forget = (stepBy c env m s).map Machine.forget :=
  steppedBy m.forget_forget c env s hx

end Kernel
