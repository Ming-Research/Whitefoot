module

public import Whitefoot.ConcurrencyProof.MemberLineage.Divergence
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberLineage.Frames

/-! # Project the history of a member from its actual birth step -/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m u : Machine P}
  {x y : StrandId} {k : MemberKey} {st : Strand P}

section Installation

variable {n : Machine P} {src : StepSource}

/-- The launch event belongs to the step entering the left endpoint.
A later start with the same number belongs to another installation. -/
def SameInstallation (m n : Machine P) (y : StrandId) : Prop :=
  ∀ e ∈ stepEvents m n, e.kind ≠ .start y

theorem traceAlong (inv : FrameStep.Inv m) (path : Reaches c env m n) :
    m.trace.toList <+: n.trace.toList := by
  induction path with
  | refl => exact ⟨[], List.append_nil _⟩
  | step a b d src step _ ih =>
    have first := FrameStep.stepAt_rel inv step
    exact first.trace.trans (ih first.now)

theorem SameInstallation.split (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (first : Reaches c env m u) (rest : Reaches c env u n) :
    SameInstallation m u y ∧ SameInstallation u n y := by
  obtain ⟨es, ext⟩ := traceAlong (FrameStep.inv_reaches first inv) rest
  have events : stepEvents u n = es := by
    unfold stepEvents
    rw [← ext, show u.trace.size = u.trace.toList.length by simp, List.drop_left]
  have joined := FrameStep.stepEvents_extend (n := n) (traceAlong inv first) ext.symm
  rw [← events] at joined
  unfold SameInstallation at same
  rw [joined] at same
  exact ⟨fun e he => same e (List.mem_append_left _ he), fun e he => same e (List.mem_append_right _ he)⟩

private theorem active_source (step : stepAt c env m src = some n)
    (own : y = src.concerns) (live : Active n y) : Active m y := by
  subst y
  cases src with
  | strand s =>
    change stepBy c env m s = some n at step
    have run := scheduled step
    unfold stepStrand at run
    split at run
    · cases run
    · split at run
      · cases run
      · rename_i t get
        split at run
        · cases run
        · rename_i ok
          exact ⟨t, get, by simpa using ok⟩
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i t get
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i ok
    exact ⟨t, get, by simpa using (Bool.and_eq_true_iff.mp ok).1⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact live

theorem SameInstallation.active (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (path : Reaches c env m n) (live : Active n y) : Active m y := by
  induction path with
  | refl => exact live
  | step a b d src step rest ih =>
    have first := FrameStep.stepAt_rel inv step
    obtain ⟨here, later⟩ := same.split inv (.step a b b src step (.refl _)) rest
    have current := ih later first.now live
    by_cases own : y = src.concerns
    · exact active_source step own current
    obtain ⟨t, get, unfinished⟩ := current
    by_cases eq : b.strand? y = a.strand? y
    · exact ⟨t, eq.symm.trans get, unfinished⟩
    obtain ⟨_, e, he, kind⟩ := first.records.started own eq get
    exact False.elim (here e he kind)

/-- The only way to lose a member key is to remove the whole subtree.
In particular no ancestor of a surviving strand loses its key. -/
theorem key_survives (records : StepRecords m n src.concerns) (present : Present n y)
    (pre : x <+: y) (old : (x, k) ∈ m.members) : (x, k) ∈ n.members := by
  rcases records with h | ⟨v, t, z, a, h, _, _, ready, idz, _, _, _, _, rfl⟩
  · exact h.2.2.2 _ old
  have outside : a.child y = false := by
    by_cases eq : y = z.id
    · rw [eq, idz]
      simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
      exact ready.1.1.1.2
    obtain ⟨w, hw⟩ := present
    rw [FrameStep.strand?_setStrand_other _ eq, StepWalk.strand_retire] at hw
    cases hit : a.child y with
    | false => rfl
    | true => simp [hit] at hw
  have keep : a.child x = false := by
    cases hit : a.child x with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (outside.symm.trans (StepWalk.child_below hit pre)))
  change (x, k) ∈ v.members.filter (fun d => !a.child d.1)
  exact List.mem_filter.mpr ⟨h.2.2.2 _ old, by simp [keep]⟩

theorem SameInstallation.key (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (path : Reaches c env m n) (live : Active n y)
    (pre : x <+: y) (old : (x, k) ∈ m.members) : (x, k) ∈ n.members := by
  induction path with
  | refl => exact old
  | step a b d src step rest ih =>
    have first := FrameStep.stepAt_rel inv step
    have later := (same.split inv (.step a b b src step (.refl _)) rest).2
    have now := later.active first.now rest live
    exact ih later first.now live (key_survives (src := src) first.records now.present pre old)

/-- Distinguish an earlier launch with reused numbers from the current
one by a concrete event. In the uninterrupted case both the member and
its enclosing keys were present throughout the interval. -/
theorem installation_history (birth : MemberStart c env n y k m) (live : Active n y) :
    (∃ e ∈ stepEvents m n, e.kind = .start y) ∨
    (SameInstallation m n y ∧ ∀ u, Reaches c env m u → Reaches c env u n →
      Active u y ∧ ∀ z l, z <+: y → (z, l) ∈ m.members → (z, l) ∈ u.members) := by
  by_cases fresh : ∃ e ∈ stepEvents m n, e.kind = .start y
  · exact .inl fresh
  have same : SameInstallation m n y := fun e he h => fresh ⟨e, he, h⟩
  obtain ⟨before, s, path, launch, _⟩ := birth
  have inv := (FrameStep.stepAt_rel (c := c) (src := .strand s)
    (FrameStep.inv_reaches path (FrameStep.inv_start c)) (env := env) launch).now
  refine .inr ⟨same, ?_⟩
  intro u first rest
  obtain ⟨early, late⟩ := same.split inv first rest
  have active := late.active (FrameStep.inv_reaches first inv) rest live
  exact ⟨active, fun _ _ pre old => early.key inv first active pre old⟩

end Installation

/-- At each point of the interval, recover the same unfinished member,
with its reach at the right endpoint. -/
theorem Span.unfinished (path : Span m u) (get : m.strand? x = some st)
    (mem : st.member = true) (live : Active u x) :
    ∃ t, u.strand? x = some t ∧ t.completed = false ∧ t.reach = st.reach := by
  obtain ⟨t, ht, ct⟩ := path.strand _ _ get
  obtain ⟨v, hv, ready⟩ := live
  cases Option.some.inj (ht.symm.trans hv)
  exact ⟨t, ht, ready, ct.inheritReach mem⟩

theorem Preserves.history (steps : Preserves c env last)
    (running : last.ended = none) (get : last.strand? y = some st)
    (live : st.completed = false) (birth : MemberStart c env last y k m) :
    MemberHistory c env m last y k st := by
  have original := birth
  obtain ⟨before, s, reached, run, endPath, absent, present, taken⟩ := birth
  have first := steps before m (.strand s) reached run endPath
    (steps.state ⟨reached, .step _ _ _ (.strand s) run endPath⟩)
  have launched := first.born y k ⟨present, taken⟩ absent
  have h := first.state
  have start := append reached (.step _ _ _ (.strand s) run (.refl _))
  have all := (steps.interval start h endPath (.refl _)).2
  obtain ⟨child, hc, member⟩ := h.taken _ _ ⟨present, taken⟩
  have idChild := foundId hc
  have unfinished := all.live hc ⟨_, get, live⟩
  have same : st.reach = child.reach := by
    obtain ⟨t, ht, keep⟩ := all.strand _ _ hc
    cases Option.some.inj (get.symm.trans ht)
    exact keep.inheritReach member
  have middle : ∀ u, Reaches c env m u → Reaches c env u last →
      State c env last u ∧ Span m u ∧ Active u y := by
    intro u path rest
    obtain ⟨hu, span⟩ := steps.interval start h path rest
    have later := (steps.interval (append start path) hu rest (.refl _)).2
    obtain ⟨d, hd, _⟩ := span.strand _ _ hc
    exact ⟨hu, span, d, hd, later.live hd ⟨_, get, live⟩⟩
  refine ⟨original, get, live, running, launched, ?_, ?_, ?_⟩
  · intro z l record tk pre
    obtain ⟨t, b, p, ids, ht, _, occurs, starts, since, wait, suffix⟩ :=
      h.ancestor (lookupSelf hc) unfinished (x := z) (k := l) ⟨record, tk⟩
        (by rw [idChild]; exact pre)
    refine ⟨b, occurs, starts, since, ?_⟩
    intro u path rest
    obtain ⟨hu, span, alive⟩ := middle u path rest
    obtain ⟨d, hd, ready, _⟩ := span.unfinished hc member alive
    have record' : Taken u z l := ⟨span.records _ record, tk⟩
    obtain ⟨w, _, _, _, hw, current, _⟩ :=
      hu.ancestor (lookupSelf hd) ready record' (by rw [foundId hd]; exact pre)
    have marked := h.member ht (k := l) ⟨record, tk⟩
    have stable := span.waiting t p ids b (lookupSelf ht) marked wait w
      (by rw [foundId ht]; exact hw) current
    obtain ⟨w', hw', kept⟩ := span.strand _ _ ht
    cases Option.some.inj (hw.symm.trans hw')
    apply stable.joining hu hw current
    rw [← reachRedirect w, kept.inheritReach marked, reachRedirect, same, reachRedirect]
    exact suffix
  · intro u path rest
    obtain ⟨hu, span, active⟩ := middle u path rest
    obtain ⟨t, ht, ready, eq⟩ := span.unfinished hc member active
    have ok := hu.get ht
    refine ⟨t, ht, ready, eq.trans same.symm, ?_, ?_⟩
    · intro f hf
      have frm := ok.stack.frame f hf
      rw [← foundId ht]
      exact ⟨frm.act.under, frm.live⟩
    · rw [← foundId ht]
      exact hu.holder (lookupSelf ht) ready
  · intro u v r path step tail outside
    obtain ⟨hu, span, active⟩ := middle u path (.step _ _ _ _ step tail)
    have a := steps u v r (append start path) step tail hu
    exact ⟨steps.divergence h hu endPath span a hc unfinished active outside,
      a.protect y active outside⟩

end Kernel.Lineage
