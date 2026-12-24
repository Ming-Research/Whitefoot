import Whitefoot.ConcurrencyProof.MemberLineage.Divergence

/-! # Project the history of a member from its actual birth step -/

namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m u : Machine P}
  {x y : StrandId} {k : MemberKey} {st : Strand P}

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
  have start := Reaches.append reached (.step _ _ _ (.strand s) run (.refl _))
  have all := (steps.interval start h endPath (.refl _)).2
  obtain ⟨child, hc, member⟩ := h.taken _ _ ⟨present, taken⟩
  have idChild := Machine.strand?_id hc
  have unfinished := all.live hc ⟨_, get, live⟩
  have same : st.reach = child.reach := by
    obtain ⟨t, ht, keep⟩ := all.strand _ _ hc
    cases Option.some.inj (get.symm.trans ht)
    exact keep.inheritReach member
  have middle : ∀ u, Reaches c env m u → Reaches c env u last →
      State c env last u ∧ Span m u ∧ Active u y := by
    intro u path rest
    obtain ⟨hu, span⟩ := steps.interval start h path rest
    have later := (steps.interval (Reaches.append start path) hu rest (.refl _)).2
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
      hu.ancestor (lookupSelf hd) ready record' (by rw [Machine.strand?_id hd]; exact pre)
    have marked := h.member ht (k := l) ⟨record, tk⟩
    have stable := span.waiting t p ids b (lookupSelf ht) marked wait w
      (by rw [Machine.strand?_id ht]; exact hw) current
    obtain ⟨w', hw', kept⟩ := span.strand _ _ ht
    cases Option.some.inj (hw.symm.trans hw')
    apply stable.joining hu hw current
    rw [← Strand.reach_redirect w, kept.inheritReach marked, Strand.reach_redirect, same, Strand.reach_redirect]
    exact suffix
  · intro u path rest
    obtain ⟨hu, span, active⟩ := middle u path rest
    obtain ⟨t, ht, ready, eq⟩ := span.unfinished hc member active
    have ok := hu.get ht
    refine ⟨t, ht, ready, eq.trans same.symm, ?_, ?_⟩
    · intro f hf
      have frm := ok.stack.frame f hf
      rw [← Machine.strand?_id ht]
      exact ⟨frm.act.under, frm.live⟩
    · rw [← Machine.strand?_id ht]
      exact hu.holder (lookupSelf ht) ready
  · intro u v r path step tail outside
    obtain ⟨hu, span, active⟩ := middle u path (.step _ _ _ _ step tail)
    have a := steps u v r (Reaches.append start path) step tail hu
    exact ⟨steps.divergence h hu endPath span a hc unfinished active outside,
      a.protect y active outside⟩

end Kernel.Lineage
