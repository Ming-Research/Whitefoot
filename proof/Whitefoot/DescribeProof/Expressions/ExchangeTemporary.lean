module

public import Whitefoot.DescribeProof.Expressions.AfterTaken
public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.PassedLive

/-!
# An unbound exchange operand across a second walk [REF-1, REF-2]

An offset move creates a version, but the new version binds no value.
The absence of a current holder alone would not show this.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting} {S : State σ} {x : String}

private theorem temporary_step (laws : StateLaws σ) (wf : S.WellFormed = true)
    {op : Act σ} (formed : op.formedIn S = true) (arg : Formed.argumentAct op = true)
    (has_ : S.has x = true) (temp : S.temporaryReference x = true) :
    (S.perform op).temporaryReference x = true := by
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) op formed
  have node := node?_cases wf (wellFormed_iff.2 well) adds.nodes (.inl has_)
  unfold State.temporaryReference at temp ⊢
  rw [Bool.and_eq_true] at temp ⊢
  refine ⟨by rw [node]; exact temp.1, ?_⟩
  rcases PassedLive.argument_act_cases arg with ⟨root, ver, rfl⟩ | ⟨quiet, _⟩
  · have old := temp.2
    simp only [State.perform, State.canonWrite, SPath.canonical, List.map_nil, State.write]
    split
    · split
      · simp only [State.setRoot, State.addNode, State.writeVersion]
        split
        · exact old
        · simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨by cases h : S.projectionOf root <;> rfl, old⟩
      · exact old
    · exact old
  · have keeps := (perform_quiet laws (wellFormed_iff.1 wf) op formed quiet).1
    refine List.all_eq_true.2 fun n mem => ?_
    cases kind : n.kind with
    | val _ => rfl
    | ver k =>
      have ok := List.all_eq_true.1 temp.2 n (keeps.versions n mem k kind)
      rw [kind] at ok
      exact ok

theorem exchange_unbound (laws : StateLaws σ) {bs : List (Act σ)}
    (wf : S.WellFormed = true) (formed : S.actsFormed bs = true)
    (args : Formed.ArgumentActs bs) (has_ : S.has x = true) (temp : S.temporaryReference x = true) :
    (S.applyAll bs).temporaryReference x = true := by
  induction bs generalizing S with
  | nil => exact temp
  | cons op rest ih =>
    rw [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) op formed.1
    exact ih (wellFormed_iff.2 well) formed.2 (fun a ha => args a (List.mem_cons_of_mem _ ha))
      (has_of_sub adds.nodes has_) (temporary_step laws wf formed.1 (args op List.mem_cons_self) has_ temp)

/-- At an unheld operand the direct-name alternative must be checked
against the operand's placement, even if the canonical node is fresh. -/
theorem exchange_unheld_source {a : ArrivalAt σ} {v : SValuation} {ref : String} {g : Held}
    (empty : S.holdersOf ref = []) (valid : referenceValid S a v ref = true)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) :
    (∃ p, a.place ref = some p ∧ σ.refValid a.history p.root = true ∧ a.store.get? p = some g) ∨
    (S.temporaryReference (S.canon ref) = true ∧ ((a.place ref).bind a.store.get?).isNone = true) := by
  rcases Bool.or_eq_true_iff.1 valid with named | temp
  · left
    unfold heldReferenceValid validReferenceSource at named
    simp only [empty, List.isEmpty_nil, ↓reduceIte, Bool.false_and, Bool.false_eq_true] at named
    obtain ⟨p, loc, checks⟩ := (Option.any_eq_true _ _).1 named
    rw [Bool.and_eq_true, Bool.and_eq_true] at checks
    exact ⟨p, loc, checks.1.1, (sameHeld_eq checks.2).trans content⟩
  · exact .inr (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 temp).1)

private theorem absent_after {s t : Store} (empty : Emptied s t) {p : Place}
    (none_ : (s.get? p).isNone = true) : (t.get? p).isNone = true := by
  rcases empty.roots p.root with same | gone
  · unfold Store.get? at none_ ⊢
    rw [same]
    exact none_
  · cases p with
    | mk r path =>
      change t.root? r = none at gone
      cases path <;> simp [Store.get?, gone]

/-- The name still denotes a temporary and has no store binding.
Use only the same covered valuation carried over the operand acts. -/
theorem exchange_temporary_after (laws : StateLaws σ)
    {rd : ActReads σ} {name : String} {fuel : Nat} {operand : Tree} {right : PlaceAt}
    {bs : List (Act σ)} (made : placeActs rd name fuel operand = some (bs, right))
    (formed : S.actsFormed bs = true) {act : ActId} {a b : ArrivalAt σ} {v w : SValuation}
    (after : AfterTaken act S (S.applyAll bs) a.store b.store v w)
    (before : CoversUnder σ S a v) (later : CoversUnder σ (S.applyAll bs) b w)
    {ref : String} {g : Held} {tr : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr)
    (temp : S.temporaryReference (S.canon ref) = true)
    (none_ : ((a.place ref).bind a.store.get?).isNone = true) :
    referenceValid (S.applyAll bs) b w ref = true ∧ (S.applyAll bs).holdersOf ref = [] := by
  have carry := after.carried
  have has_ := has_of_tyOf typed
  have now : (S.applyAll bs).temporaryReference ((S.applyAll bs).canon ref) = true := by
    rw [carry.names ref (known_of_content content)]
    exact exchange_unbound laws carry.before formed ((Formed.argument_walks rd fuel).place _ _ _ made) has_ temp
  refine ⟨Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2
    ⟨Bool.and_eq_true_iff.2 ⟨now, ?_⟩, ?_⟩)), temporary_unheld now⟩
  · rw [← later.2.1, carry.place, before.2.1]
    cases here : a.place ref with
    | none => rfl
    | some p =>
      rw [here, Option.bind_some] at none_
      exact absent_after after.store none_
  · rw [carry.names ref (known_of_content content), carry.content has_, content]
    rfl

end Kernel.DescribeProof
