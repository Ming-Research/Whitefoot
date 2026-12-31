module

public import Whitefoot.DescribeProof.EntryWay
public import Whitefoot.DescribeProof.VersionsKept

/-!
# Where a state's records of joins come from

A state's joins record, of each join passed on every way to its point, the inputs a
run can have taken there. The join itself makes the record, of the inputs its basis
leaves, under no condition (`JoinStages.join_head`). Every state after it keeps the
record's inputs as they are (`records_headed`): an act, a loop's header, a call's
continuation and an invariant statement keep the joins, and a later join keeps each
of an input's records, one that not every input has under the input it is of.
-/

@[expose] public section


namespace Kernel.DescribeProof.ReferencesSelect

open StateProof StateProof.Extend FormsProof
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- The join at the point `q`, named `j`, records the inputs `is`. -/
def HeadAt (c : SrcCode σ) (derives : State σ → Obligation → Bool) (q : SPt) (j : String) (is : List Nat) : Prop :=
  ∃ st fork ins, stateAt c derives q = some st ∧ SymCode.into c q = .join j fork ins ∧ ([], j, is) ∈ st.joins

/-- The acts of an edge keep the joins. -/
theorem acts_joins (laws : StateLaws σ) : ∀ (acts : List (Act σ)) (st : State σ), st.WellFormed = true →
    st.actsFormed acts = true → (st.applyAll acts).joins = st.joins ∧ (st.applyAll acts).WellFormed = true
  | [], _, wf, _ => ⟨rfl, wf⟩
  | act :: acts, st, wf, formed => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have one := perform_addsWF laws (wellFormed_iff.1 wf) act formed.1
    have rest := acts_joins laws acts (st.perform act) one.2.wellFormed formed.2
    exact ⟨rest.1.trans one.1.joins, rest.2⟩

/-- Each record of a state is the record of a join of the same function, but for the
condition it is under. -/
theorem records_headed {c : SrcCode σ} {derives : State σ → Obligation → Bool} (laws : StateLaws σ)
    (formed : CodeFormed σ c derives) (states : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    (named : ∀ p q, q ∈ (SymCode.into c p).incoming → q.fn = p.fn) :
    ∀ p st, stateAt c derives p = some st → ∀ e ∈ st.joins, ∃ q, q.fn = p.fn ∧ HeadAt c derives q e.2.1 e.2.2 := by
  let P : SPt → State σ → Prop := fun p st => ∀ e ∈ st.joins,
    (∃ fork ins, SymCode.into c p = .join e.2.1 fork ins ∧ ([], e.2.1, e.2.2) ∈ st.joins) ∨
      ∃ q, q.fn = p.fn ∧ HeadAt c derives q e.2.1 e.2.2
  have settle : ∀ p st, stateAt c derives p = some st → P p st → ∀ e ∈ st.joins,
      ∃ q, q.fn = p.fn ∧ HeadAt c derives q e.2.1 e.2.2 := by
    intro p st at_ holds e he
    rcases holds e he with ⟨fork, ins, into, mem⟩ | other
    · exact ⟨p, rfl, st, fork, ins, at_, into, mem⟩
    · exact other
  have moved : ∀ p q s T, q ∈ (SymCode.into c p).incoming → stateAt c derives q = some s → P q s →
      T.joins = s.joins → P p T := by
    intro p q s T from_ at_ holds same e he
    rw [same] at he
    obtain ⟨r, fn, head⟩ := settle q s at_ holds e he
    exact .inr ⟨r, fn.trans (named p q from_), head⟩
  have all : ∀ p st, stateAt c derives p = some st → P p st := by
    refine states_induction formed P ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p st holds e he
      have same := (readMeasures_kept st).joins
      rw [same] at he
      rcases holds e he with ⟨fork, ins, into, mem⟩ | other
      · exact .inl ⟨fork, ins, into, by rw [same]; exact mem⟩
      · exact .inr other
    · intro p _ sig _ sigFormed e he
      have none_ : (stateAtEntry σ sig).joins = [] := by
        rw [← (readMeasures_kept (stateAtEntry σ sig)).joins, (DescribeProof.entry_state laws sigFormed).1.adds.joins,
          (entryRoots_shape sigFormed).joins]
      rw [none_] at he
      cases he
    · intro p _ q acts s into at_ holds actsFormed
      exact moved p q s _ (by rw [into]; exact List.mem_cons_self) at_ holds
        (acts_joins laws acts s (states q s at_) actsFormed).1
    · intro p _ j fork ins fs sts into _ _ joined inputs e he
      have some_ := (JoinStages.joinFormed_parts joined).nonempty
      have given : ∀ i s, (i, s) ∈ liveInputs σ sts → ∀ e ∈ s.joins,
          ∃ q, q.fn = p.fn ∧ HeadAt c derives q e.2.1 e.2.2 := by
        intro i s hs e he
        obtain ⟨x, hx, t, at_, holds, actsFormed, rfl⟩ := inputs s (List.mem_of_getElem? (JoinStages.mem_liveInputs hs))
        rw [(acts_joins laws x.2 t (states x.1 t at_) actsFormed).1] at he
        obtain ⟨r, fn, head⟩ := settle x.1 t at_ holds e he
        exact ⟨r, fn.trans (named p x.1 (by rw [into]; exact List.mem_map_of_mem (f := Prod.fst) hx)), head⟩
      rw [(JoinStages.join_whole_grows j fs sts).joins] at he
      obtain ⟨k, first, live, _, grows, _⟩ := JoinStages.join_grows (j := j) (fork := fs) some_
      have made : (JoinStages.versionsOf j fs sts first).joins =
          (joinBase j fs sts (joinRemaining σ sts) (liveInputs σ sts) first).joins :=
        (JoinStages.joinVersions_made j sts _ _).joins
      rw [grows.joins, made] at he
      unfold joinBase at he
      dsimp only at he
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_cons.1 he with rfl | he
        · exact .inl ⟨fork, ins, into, JoinStages.join_head some_⟩
        · exact .inr (given k first live e (List.mem_filter.1 he).1)
      · obtain ⟨⟨i, s⟩, hs, he⟩ := List.mem_flatMap.1 he
        obtain ⟨⟨cond, j', is⟩, mem, rfl⟩ := List.mem_map.1 he
        exact .inr (given i s hs (cond, j', is) (List.mem_filter.1 mem).1)
    · intro p _ q acts h nexts s into at_ holds actsFormed headed
      have acted := acts_joins laws acts s (states q s at_) actsFormed
      have values := headerValues_wf laws derives (wellFormed_iff.1 acted.2) (headerOk_of headed)
      have whole := header_wf laws derives values.2
      exact moved p q s _ (by rw [into]; exact List.mem_cons_self) at_ holds
        (whole.1.adds.joins.trans (values.1.joins.trans ((headerSummaries_joins _ h).trans acted.1)))
    · intro p _ q before info after s into at_ holds beforeFormed called afterFormed
      have acted := acts_joins laws before s (states q s at_) beforeFormed
      have goes := callContinuation_wf laws (wellFormed_iff.1 acted.2) called
      have rest := acts_joins laws after _ goes.2.wellFormed afterFormed
      exact moved p q s _ (by rw [into]; exact List.mem_cons_self) at_ holds
        (rest.1.trans (goes.1.joins.trans acted.1))
    · intro p _ q acts inv site s into at_ holds actsFormed
      have acted := acts_joins laws acts s (states q s at_) actsFormed
      exact moved p q s _ (by rw [into]; exact List.mem_cons_self) at_ holds
        ((FormsProof.invariant_quiet laws derives _ inv site acted.2).1.adds.joins.trans acted.1)
  exact fun p st at_ => settle p st at_ (all p st at_)

end Kernel.DescribeProof.ReferencesSelect
