import Whitefoot.DescribeProof.MemberRunEntry
import Whitefoot.OwnProofs.ExitTrace

/-!
# Finding the step that supplied a stored reference

Use the last binding of the physical slot. An earlier binding can have
the same selected values but different places. Keep the absolute index
and the suffix of the given execution so that earlier row facts apply.
-/

namespace Kernel.DescribeProof.MemberStacks

open ReadyArrivalsProof

variable {c : Started SiteCode} {env : Env} {i : Nat} {e : Event}

def BindingSource (c : Started SiteCode) (env : Env) (ms : ReadOrigins.History)
    (i : Nat) (e : Event) : Prop :=
  (Machine.start c).trace[i]? = some e ∨
    ∃ u m before src, u :: m :: before <:+ ms ∧ stepAt c env m src = some u ∧
      m.trace.size ≤ i ∧ u.trace[i]? = some e ∧ e ∈ stepEvents m u

private theorem eventSource :
    ∀ {prior : ReadOrigins.History} {u : Machine SourcePt},
      Execution c env (u :: prior) → u.trace[i]? = some e →
      BindingSource c env (u :: prior) i e
  | [], u, path, at_i => by
    change u = Machine.start c at path
    subst u
    exact .inl at_i
  | m :: before, u, path, at_i => by
    obtain ⟨⟨src, step⟩, earlier⟩ := execution_tail path
    by_cases le : m.trace.size ≤ i
    · refine .inr ⟨u, m, before, src, List.suffix_refl _, step, le, at_i, ?_⟩
      unfold stepEvents
      apply List.mem_iff_getElem?.mpr
      refine ⟨i - m.trace.size, ?_⟩
      rw [List.getElem?_drop, Nat.add_sub_cancel' le, Array.getElem?_toList]
      exact at_i
    have reach := execution_reaches earlier _ _ (fromStart_last m before)
    obtain ⟨_, tr⟩ := (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).trace
    rw [← Array.getElem?_toList, ← tr, List.getElem?_append_left (by simpa using Nat.lt_of_not_ge le),
      Array.getElem?_toList] at at_i
    rcases eventSource (prior := before) (u := m) earlier at_i with initial |
      ⟨v, t, rest, source, sub, made⟩
    · exact .inl initial
    exact .inr ⟨v, t, rest, source, sub.trans (List.suffix_cons _ _), made⟩

private theorem namedSupport {v : Held} {ts : List Place} {d : Root}
    (targets : v.targets = some ts) (named : d ∈ v.rootsNamed) :
    d ∈ ts.map (·.root) ∨ d ∈ v.support.places.map (·.root) := by
  cases v with
  | owned => cases targets
  | ref p ks =>
    cases Option.some.inj targets
    change d ∈ p.root :: ks.map (·.root) at named
    change d ∈ [p.root] ∨ d ∈ ks.map (·.root)
    rw [List.mem_singleton]
    exact List.mem_cons.mp named
  | range b es ks =>
    rw [← Option.some.inj targets]
    change d ∈ b.toPlace.root :: (es.map (·.root) ++ ks.map (·.root)) at named
    change d ∈ es.map (·.root) ∨ d ∈ b.toPlace.root :: ks.map (·.root)
    rcases List.mem_cons.mp named with base | rest
    · exact .inr (List.mem_cons.mpr (.inl base))
    rcases List.mem_append.mp rest with element | key
    · exact .inl element
    exact .inr (List.mem_cons.mpr (.inr key))

theorem lastBinding {Ty : Type} [DecidableEq Ty] {Q : SeqRun (Started SiteCode) SourcePt Ty}
    {now : Prop} {K : Machine SourcePt → Prop} {m : Machine SourcePt} {prior : ReadOrigins.History}
    {r d : Root} {v : Held} {ts : List Place}
    (path : Execution Q.code Q.env (m :: prior)) (reach : Q.ReachedOver now K m)
    (slot : m.store.root? r = some v) (targets : v.targets = some ts) (named : d ∈ v.rootsNamed) :
    ∃ i e, lastBind m.trace r = some (i, ts, v.support) ∧
      m.trace[i]? = some e ∧ e.kind = .refBind r ts v.support ∧
      (d ∈ ts.map (·.root) ∨ d ∈ v.support.places.map (·.root)) ∧
      BindingSource Q.code Q.env (m :: prior) i e := by
  obtain ⟨i, _, last, event, at_i, kind⟩ := ExitHistory.recordedAt reach r v ts slot targets
  exact ⟨i, event, last, at_i, kind, namedSupport targets named, eventSource path at_i⟩

private theorem startAdmits {st : EntryStart} (formed : st.Formed)
    {d : Root} {ts : List Place} {x : String} {v : Held}
    (mem : (x, v) ∈ st.args) (targets : v.targets = some ts)
    (named : d ∈ ts.map (·.root) ∨ d ∈ v.support.places.map (·.root)) : st.admits d := by
  have admits := formed.refs (x, v) mem
  rcases named with selected | support
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp selected
    apply admits p
    left
    change p ∈ v.targets.getD []
    rw [targets]
    exact hp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp support
  exact admits p (.inr hp)

/-- If a binding target is not the entry caller, its last binding
event was produced by an actual step, even for a support place. -/
theorem BindingSource.step {Ty : Type} {Q : SeqRun (Started SiteCode) SourcePt Ty}
    {ms : ReadOrigins.History} {r : Root} {a : ActId} {n : String}
    {ts : List Place} {b : RefSupport}
    (source : BindingSource Q.code Q.env ms i e)
    (kind : e.kind = .refBind r ts b)
    (named : Root.binding a n ∈ ts.map (·.root) ∨ Root.binding a n ∈ b.places.map (·.root))
    (other : ¬ CallerAct Q a) :
    ∃ u m before src, u :: m :: before <:+ ms ∧ stepAt Q.code Q.env m src = some u ∧
      m.trace.size ≤ i ∧ u.trace[i]? = some e ∧ e ∈ stepEvents m u := by
  rcases source with initial | made
  · have mem := List.mem_of_getElem? ((Array.getElem?_toList).trans initial)
    obtain ⟨_, _, _, obj | ⟨x, v, ps, arg, targets, bind⟩⟩ := Machine.start_event mem
    · obtain ⟨_, _, _, create | share⟩ := obj
      · rw [kind] at create
        cases create
      rw [kind] at share
      cases share
    rw [kind] at bind
    cases bind
    have admits := startAdmits (Code.entryStart_formed (P := SourcePt) Q.code) arg targets named
    obtain ⟨eq, lent⟩ := EntryStart.admits_binding admits rfl
    apply False.elim
    apply other
    refine ⟨eq, fun empty => ?_⟩
    rw [empty] at lent
    cases lent
  exact made

#print axioms BindingSource.step
#print axioms lastBinding

end Kernel.DescribeProof.MemberStacks
