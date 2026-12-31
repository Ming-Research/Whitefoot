module

public import Whitefoot.DerivationProof.PartSettle
public import Whitefoot.DerivationParts
public import Whitefoot.DerivationProof.Compose

/-! # Soundness of refuting a part of a completed problem -/

@[expose] public section


namespace Kernel

open Der

theorem Der.St.PartOf.holds {q st : St} (h : q.PartOf st) {I : Interp}
    (hs : st.Holds I) : q.Holds I := by
  obtain ⟨hr, hl, hi, hd, hc⟩ := hs
  refine ⟨fun r m => hr r (h.reads.subset m), ?_, ?_, ?_, fun c m => hc c (h.choices m)⟩
  · intro l m
    exact hl l (List.mem_append.mpr ((List.mem_append.mp m).imp (fun a => h.lits a) (fun a => h.bounds a)))
  · intro i m
    exact hi i (List.mem_append.mpr ((List.mem_append.mp m).imp (fun a => h.facts a) (fun a => h.insts a)))
  · intro d m
    obtain ⟨d', m', he⟩ := h.defs d m
    rw [← he]
    exact hd d' m'

theorem derPartSound : DerPartSound := by
  rintro s q e h href ⟨I, hs⟩
  exact derDecisionSound derTheorySound s q I (h.holds hs) href

/-- Refuting part of the negation suffices for truth in every model. -/
theorem derPartGoal {p : Problem} {q : Elab} {s : Strategy} {I : Interp}
    (hw : p.WellFormed) (hm : Model p I) (h : q.st.PartOf (elaborate p .negated).st)
    (href : q.refuted s = true) : p.goal.holds I := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨J, hj, _⟩ := NamesProof.elaborate_ext (u := .negated) hw hm hn
  exact derPartSound s q _ h href ⟨J, hj⟩

open Der.Parts Der.Order

private theorem into_expanded {q e : Elab} (h : q.st.PartOf e.st) (hj : q.st.choices = [])
    (s s' : Strategy) :
    Included (q.ctx s) (expand (bare e s') (q.ctx s).pairs (q.ctx s).gains) := by
  constructor
  · intro a b l m sub hc
    apply SetwiseProof.theory_sublist (ch := a.theory) (ch' := b.theory)
      (ls := q.st.bounds ++ l) (ls' := e.st.bounds ++ m) h.reads _ hc
    intro j hm
    exact List.mem_append.mpr ((List.mem_append.mp hm).imp (fun x => h.bounds x) (sub j))
  · exact h.facts
  · exact h.insts
  · intro cs hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨d', hd', he⟩ := h.defs d hd
    exact List.mem_map.mpr ⟨d', hd', he⟩
  · change byJoin q.st.choices ⊆ []
    rw [hj]
    exact List.nil_subset _
  · exact (List.sublist_append_left _ _).subset
  · exact (List.sublist_append_left _ _).subset

private theorem drop_pairs (e : Elab) (s : Strategy) (ps : List (Read × Read)) (gs : List Lit)
    (hp : ps ⊆ readPairs e.st.reads) (hr : (expand (bare e s) ps gs).refutes trialLevels e.st.lits = true) :
    (bare e s).refutes trialLevels e.st.lits = true := by
  cases h : (bare e s).clash e.st.lits with
  | true =>
    rw [trialLevels, Ctx.refutes, Decide.close_of_clash h]
    rfl
  | false =>
    have fixed : Fixed (bare e s) e.st.lits ps := by
      intro pr hm
      by_cases hm' : pr ∈ (bare e s).pairs
      · exact .inl hm'
      · exact .inr (closed_case (c := bare e s) (M := e.st.lits) (hp hm) hm' h)
    have hg : e.st.lits ⊆ (bare e s).gains := by
      intro l hl
      change l ∈ e.gains (e.ctx s).pairs
      unfold Elab.gains Elab.source
      repeat' apply List.mem_append_left
      exact hl
    exact simulate (supply e s) gs _ _ _ hg fixed (supports_sub (fun _ m => m)) hr

theorem derPartRefutes : DerPartRefutes := by
  intro s s' q e h hj hr
  have hi := into_expanded h hj s s'
  have hm := refutes_included hi trialLevels trialLevels s s' q.st.lits e.st.lits
    (Nat.le_refl _) (fun _ m => h.lits m) hr
  have hp : (q.ctx s).pairs ⊆ readPairs e.st.reads := by
    intro pr hpr
    apply SolveProof.readPairs_sublist h.reads
    change pr ∈ openPairs s.theory q.st.reads q.st.bounds q.st.lits at hpr
    unfold openPairs at hpr
    split at hpr
    · cases hpr
    · exact (List.mem_filter.mp hpr).1
  have hb := drop_pairs e s' _ (q.ctx s).gains hp hm
  have hfull : Included (bare e s') (e.ctx s') :=
    ⟨(Included.self derTheorySetMonotone (e.ctx s')).clash, fun _ m => m, fun _ m => m,
      fun _ m => m, List.nil_subset _, fun _ m => m, fun _ m => m⟩
  exact refutes_included hfull trialLevels trialLevels s' s' e.st.lits e.st.lits
    (Nat.le_refl _) (fun _ m => m) hb

theorem derPartShortcutSound : DerPartShortcutSound := by
  intro part hp s₀ s p o ho
  unfold partShortcut at ho
  dsimp only at ho
  cases hc : (elaborate p .negated).ceiling <;> rw [hc] at ho
  · cases hq : part (elaborate p .negated) with
    | none => rw [hq] at ho; cases ho
    | some q =>
      rw [hq] at ho
      obtain ⟨hs, hj⟩ := hp _ _ hq
      cases hr : q.refuted s₀ with
      | false => simp [hr] at ho
      | true =>
        simp [hr] at ho
        subst o
        simp [derive, hc, derPartRefutes s₀ s q _ hs hj hr]
  · cases ho

end Kernel
