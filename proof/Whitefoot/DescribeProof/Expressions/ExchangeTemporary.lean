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

/-- A snapshot records a non-reference node, so it cannot bind a temporary. -/
theorem observed_not_temporary {y : String} (wf : S.WellFormed = true) (seen : ObservedValue S y)
    (isRef : (match S.node? x with
      | some ⟨_, .val (.ref _), _⟩ => true
      | _ => false) = true) : (y != x) = true := by
  apply bne_iff_ne.2
  intro eq
  obtain ⟨n, mem, named, plain⟩ := seen
  rw [← eq, ← named, node?_of_mem (wf_parts wf).1 mem] at isRef
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | ver => cases isRef
  | val k =>
    cases k <;> first | cases isRef; done | exact plain _ rfl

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
      rcases keeps.versions n mem k kind with old | ⟨y, rfl, seen⟩
      · have ok := List.all_eq_true.1 temp.2 n old
        rw [kind] at ok
        exact ok
      · apply observed_not_temporary (wellFormed_iff.2 well) seen (x := x)
        rw [node]
        exact temp.1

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

/-- The name still denotes a temporary with the content it had. -/
theorem exchange_temporary_after (laws : StateLaws σ)
    {rd : ActReads σ} {name : String} {fuel : Nat} {operand : Tree} {right : PlaceAt}
    {bs : List (Act σ)} (made : placeActs rd name fuel operand = some (bs, right))
    (formed : S.actsFormed bs = true) {act : ActId} {a b : ArrivalAt σ} {v w : SValuation}
    (after : AfterTaken act S (S.applyAll bs) a.store b.store v w)
    {ref : String} {g : Held} {tr : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr)
    (temp : S.temporaryReference (S.canon ref) = true) :
    referenceValid (S.applyAll bs) b w ref = true ∧ (S.applyAll bs).holdersOf ref = [] := by
  have carry := after.carried
  have has_ := has_of_tyOf typed
  have now : (S.applyAll bs).temporaryReference ((S.applyAll bs).canon ref) = true := by
    rw [carry.names ref (known_of_content content)]
    exact exchange_unbound laws carry.before formed ((Formed.argument_walks rd fuel).place _ _ _ made) has_ temp
  refine ⟨Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨now, ?_⟩)), temporary_unheld now⟩
  rw [carry.names ref (known_of_content content), carry.content has_, content]
  rfl

end Kernel.DescribeProof
