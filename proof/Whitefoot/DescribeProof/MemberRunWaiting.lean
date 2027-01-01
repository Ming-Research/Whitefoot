module

public import Whitefoot.DescribeProof.MemberRunContext

/-!
# Earlier rows of an activation that waits on a stack

A frame gets below another only when a row puts frames above the running
one. The waiting activation then either took that row itself, or began in
the same step as a member below the first one. Follow the list of machines,
so the row found lies in the recorded prefix itself.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env}

/-- A step of strand `s` in the listed prefix, after which activation `a`
waits: `a` took the row, or did not exist before it. -/
def WaitsFrom (b : Started SiteCode) (env : Env) (ms : ReadOrigins.History) (s : StrandId)
    (a : ActId) : Prop :=
  ∃ u v rest src k, u :: v :: rest <:+ ms ∧ stepAt b env v src = some u ∧ src.concerns = s ∧
    Kernel.Ready v s k ∧ (k.act = a ∨ ¬ FrameStep.Allocated v a) ∧
      ∃ y ∈ u.strands, y.id = s ∧ a ∈ (stackActs y).tail

theorem waitsFrom : ∀ {prior : ReadOrigins.History} {t : Machine SourcePt},
    Execution b env (t :: prior) → ∀ y ∈ t.strands, ∀ a ∈ (stackActs y).tail,
      WaitsFrom b env (t :: prior) y.id a
  | [], t, ex, y, hy, a, mem => by
    change t = Machine.start b at ex
    subst t
    cases List.mem_singleton.mp hy
    change a ∈ ([] : List ActId) at mem
    cases mem
  | m :: before, t, ex, y, hy, a, mem => by
    obtain ⟨⟨src, step⟩, earlier⟩ := execution_tail ex
    have h := struct_reaches (newest_reached earlier)
    have back : ∀ x ∈ m.strands, x.id = y.id → a ∈ (stackActs x).tail →
        WaitsFrom b env (t :: m :: before) y.id a := by
      intro x hx id low
      obtain ⟨u, v, rest, from_, k, sub, facts⟩ := waitsFrom earlier x hx a low
      rw [id] at facts
      exact ⟨u, v, rest, from_, k, sub.trans (List.suffix_cons _ _), facts⟩
    rcases taken h.inv h.nd h.org step with ⟨eq, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · exact back y (eq ▸ hy) rfl mem
    rcases moved.strands y hy with eq | ⟨old, _⟩ | born
    · subst X
      have hx := List.mem_of_find?_eq_some look
      have turn := moved.turn
      have same : stackActs y = stackActs x → WaitsFrom b env (t :: m :: before) y.id a := by
        intro e
        rw [e] at mem
        exact back x hx moved.id.symm mem
      cases turn with
      | same eq | drop eq | joined _ eq => exact same (congrArg (List.map Prod.fst) eq)
      | push mode pending xs ys _ _ fresh =>
        have shape := congrArg (List.map Prod.fst) xs
        have all := List.mem_of_mem_tail mem
        rw [show stackActs y = _ from congrArg (List.map Prod.fst) ys, List.map_append, List.map_cons] at all
        cases fr : x.frames with
        | nil => simp [FrameReach.keys, fr] at xs
        | cons k fs =>
          simp only [FrameReach.keys, fr, List.map_cons, List.cons.injEq] at xs
          have found : m.strand? y.id = some x := by
            rw [moved.id, Lineage.foundId look]
            exact look
          have here : (k.act = a ∨ ¬ FrameStep.Allocated m a) → WaitsFrom b env (t :: m :: before) y.id a :=
            fun origin => ⟨t, m, before, src, k, List.suffix_refl _, step, (moved.id.trans (Lineage.foundId look)).symm,
              ⟨running_of_stepAt step, x, found, moved.live, pending, mode, fs, fr⟩, origin, y, hy, rfl, mem⟩
          rcases List.mem_append.mp all with added | old
          · obtain ⟨e, he, eq⟩ := List.mem_map.mp added
            rw [← eq]
            rw [← eq] at here
            exact here (.inr (fresh e he).1)
          rcases List.mem_cons.mp old with top | lower
          · exact here (.inl ((congrArg Prod.fst xs.1).trans top.symm))
          · refine back x hx moved.id.symm ?_
            rw [show stackActs x = _ from shape]
            exact lower
      | pop _ _ xs ys =>
        have all := List.mem_of_mem_tail mem
        rw [show stackActs y = _ from congrArg (List.map Prod.fst) ys] at all
        refine back x hx moved.id.symm ?_
        rw [show stackActs x = _ from congrArg (List.map Prod.fst) xs]
        exact all
      | discard _ _ _ ys =>
        have all := List.mem_of_mem_tail mem
        rw [show stackActs y = _ from congrArg (List.map Prod.fst) ys] at all
        simp at all
      | link _ _ xs ys =>
        exact same ((congrArg (List.map Prod.fst) ys).trans (congrArg (List.map Prod.fst) xs).symm)
      | tail _ _ xs ys =>
        rw [show stackActs y = _ from congrArg (List.map Prod.fst) ys] at mem
        refine back x hx moved.id.symm ?_
        rw [show stackActs x = _ from congrArg (List.map Prod.fst) xs]
        exact mem
    · exact back y old rfl mem
    · have born := Struct.moved_born moved y born
      rw [show stackActs y = _ from congrArg (List.map Prod.fst) born.keys] at mem
      simp at mem

#print axioms waitsFrom

end Kernel.DescribeProof.MemberStacks
