module

public import Whitefoot.DescribeProof.ArgumentCaptures

/-! # Composing comparisons of generated argument blocks -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st : State σ} {act : Act σ} {xs ys : List (Act σ)}
  {a b : ArrivalAt σ} {v w : SValuation}

/-- Cut the two executions separately. Each intermediate valuation
comes with its own coverage, even for a cut before the first act. -/
theorem cut (trace : ActInputs σ st (xs ++ ys) a b v w) (cov : CoversUnder σ st a v) :
    ∃ c u, ActInputs σ st xs a c v u ∧ CoversUnder σ (st.applyAll xs) c u ∧
      ActInputs σ (st.applyAll xs) ys c b u w := by
  induction xs generalizing st a v with
  | nil => exact ⟨a, v, .nil _ _ _, cov, trace⟩
  | cons x xs ih =>
    cases trace with
    | cons fresh one out after rest =>
      obtain ⟨c, u, first, cu, last⟩ := ih rest after
      exact ⟨c, u, .cons fresh one out after first, cu, last⟩

def Replayable (xs : List (Act σ)) : Prop :=
  ∀ {st : State σ} {a a' b b' : ArrivalAt σ} {v w u z : SValuation},
    StateLaws σ → st.WellFormed = true → st.actsFormed xs = true →
    Agree st a a' v w → CoversUnder σ st a v → CoversUnder σ st a' w →
    ActInputs σ st xs a b v u → ActInputs σ st xs a' b' w z →
    Agree (st.applyAll xs) b b' u z

theorem Replayable.append (first : Replayable xs) (last : Replayable ys) :
    Replayable (xs ++ ys) := by
  intro st a a' b b' v w u z laws wf formed eq cv cw left right
  obtain ⟨one, two⟩ := RootTypes.formed_append formed
  obtain ⟨_, _, l, cl, l'⟩ := cut left cv
  obtain ⟨_, _, r, cr, r'⟩ := cut right cw
  rw [State.applyAll_append]
  exact last laws (Identities.acts_ok laws xs st wf one).2 two
    (first laws wf one eq cv cw l r) cl cr l' r'

theorem Replayable.nil : Replayable ([] : List (Act σ)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ eq _ _ left right
  cases left
  cases right
  exact eq

/-- All argument acts except the fresh descriptor extent are determined
in isolation. An extent is constrained by the next formation. -/
theorem step_determined (arg : argumentAct act = true)
    (single : ∀ x ty, act ≠ .own x ty)
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : act.formedIn st = true) :
    Determines st act := by
  cases act with
  | own x ty => exact False.elim (single x ty rfl)
  | lit x y ty => exact ReadAct.determines (.lit x y ty) laws wf formed
  | read x r p => exact read_determined laws wf formed
  | readThrough x r p => exact ReadAct.determines (.through x r p) laws wf formed
  | measureAt x r p m => exact measure_determined laws wf formed
  | measureThrough x r p m => exact ReadAct.determines (.measuredThrough x r p m) laws wf formed
  | lengthOf x r => exact ReadAct.determines (.length x r) laws wf formed
  | form x root path ty extent =>
    cases extent with
    | none => exact form_determined laws wf formed
    | some => cases arg
  | formRange => exact range_determined laws wf formed
  | refPart => exact part_determined laws wf formed
  | slice => exact slice_determined laws wf formed
  | entries => exact entries_determined laws wf formed
  | write root path kind ver =>
    cases path with
    | cons => cases kind <;> simp [argumentAct] at arg
    | nil =>
      cases kind with
      | consumed => exact ReadAct.determines (.move root ver) laws wf formed
      | _ => simp [argumentAct] at arg
  | _ => simp [argumentAct] at arg

theorem Replayable.one (arg : argumentAct act = true) (single : ∀ x ty, act ≠ .own x ty) :
    Replayable [act] := by
  intro st a a' b b' v w u z laws wf formed eq cv cw left right
  have first := (RootTypes.formed_cons formed).1
  cases left with
  | cons fresh one out cover rest =>
    cases right with
    | cons fresh' two out' cover' rest' =>
      cases rest
      cases rest'
      refine Agree.step laws wf first arg (step_determined arg single laws wf first) ?_
        (coversUnder_supply _ fresh cv) (coversUnder_supply _ fresh' cw) one two out out' cover cover'
      exact ⟨eq.entry, eq.store, eq.place, eq.took, by
        rw [evalAll_supply _ _ _ fresh, evalAll_supply _ _ _ fresh', eq.memo]⟩

theorem Replayable.of_single_steps (args : ArgumentActs xs)
    (single : ∀ x ty, Act.own x ty ∉ xs) : Replayable xs := by
  induction xs with
  | nil => exact Replayable.nil
  | cons act acts ih =>
    have first : Replayable [act] := Replayable.one (args act List.mem_cons_self) (by
      intro x ty eq
      exact single x ty (List.mem_cons.mpr (.inl eq.symm)))
    exact Replayable.append first (ih (fun a ha => args a (List.mem_cons_of_mem _ ha))
      (fun x ty h => single x ty (List.mem_cons_of_mem _ h)))

theorem Replayable.flat {α : Type} {l : List α} {f : α → List (Act σ)}
    (blocks : ∀ i ∈ l, Replayable (f i)) : Replayable (l.flatMap f) := by
  induction l with
  | nil => exact Replayable.nil
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact Replayable.append (blocks i List.mem_cons_self)
      (ih fun j hj => blocks j (List.mem_cons_of_mem _ hj))

theorem Replayable.operands (blocks : Replayable xs) (laws : StateLaws σ)
    (wf : st.WellFormed = true) (formed : st.actsFormed xs = true)
    (info : CallInfo σ) (prior : SValuation → Prop) : OperandsDetermined st xs info a prior := by
  intro u _ cu b b' v w left right name x _
  have eq : Agree st a a u u := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [(blocks laws wf formed eq cu cu left right).memo]

end Kernel.DescribeProof.ArgumentReplay
