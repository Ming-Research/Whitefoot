module

public import Whitefoot.DescribeProof.ReferentVersions.WrittenOperands

/-! # Selection along an edge

The temporary list licenses uses by later acts. Independently, a name
already evaluated keeps its selection even if a consumption clears the
list. Only a covered predecessor is needed, as supplied by FromAct. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing FormsProof
  DescribeProof.HeldReferences DescribeProof.ReferencesSelect

variable {σ : StateSetting} {S : State σ} {u w : SValuation} {a b : ArrivalAt σ}
  {act : Act σ} {made : List String} {prior out : SValuation → Prop} {acts : List (Act σ)}

structure ReadyOperands (S : State σ) (u : SValuation) (made : List String) : Prop where
  plain : PlainBindings S
  parameters : PlainParameters S
  bindings : BindingOperands S u
  temps : ∀ x ∈ made, OperandName S u x

private theorem formal_unplaced (wf : WF S) (formed : act.formedIn S = true)
    {r : String} {d : FormalReads} (formal : S.formal? r = some d) : placed act ≠ some r := by
  intro eq
  have no : S.placementFresh r = true → False :=
    fun fresh => known_ne_of_placed wf fresh _ (known_of_formal formal) rfl
  cases act <;> cases eq
  case declare =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact no formed.1.2
  case atomic =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact no formed.1.1.1.2

theorem ReadyOperands.advance (laws : StateLaws σ) (wf : WF S)
    (formed : act.formedIn S = true) (edge : S.edgeAct act = true)
    (kept : ActKept S made act) (known : (S.perform act).known = S.known)
    (from_ : FromAct S act a b prior w) (took : w.took = b.took) (place : w.place = b.place) :
    ∃ v, prior v ∧ CoversUnder σ S a v ∧
      (∀ x, OperandName S v x → OperandName (S.perform act) w x) ∧
      (ReadyOperands S v made → ReadyOperands (S.perform act) w (madeNext S made act) ∧
        ∀ name, act.makesReference? = some name →
          OperandName (S.perform act) w ((S.perform act).canon name)) := by
  obtain ⟨v, batch, holds, cover, fresh, taken, output⟩ := from_
  have supply : KeepsInputs S v (v.supply batch) := fun n _ => by rw [evalAll_supply v S batch fresh]
  have covered := coversUnder_supply batch fresh cover
  obtain ⟨adds, wt⟩ := perform_addsWF laws wf act formed
  obtain ⟨_, same, fixed⟩ := act_keeps taken
  have choices := (took.trans same).trans covered.1.symm
  have unchanged : ∀ r d, S.formal? r = some d → w.place r = (v.supply batch).place r := by
    intro r d formal
    rw [place, covered.2.1]
    exact fixed r (formal_unplaced wf formed formal)
  have lift : ∀ x, OperandName S v x → OperandName S (v.supply batch) x := fun _ old =>
    old.move wf wf (fun _ h => h) rfl supply rfl (fun _ _ _ => rfl)
  have move : ∀ x, OperandName S v x → OperandName (S.perform act) w x := fun x old =>
    (lift x old).move wf wt adds.nodes known output.1 choices unchanged
  refine ⟨v, holds, cover, move, ?_⟩
  intro was
  have change := fun r x (mem : (r, x) ∈ (S.perform act).roots) => binding_change laws wf formed edge mem
  have bindings := was.bindings.quiet wf wf (Quiet.refl S) supply rfl rfl
  have temps := fun x mem => lift x (was.temps x mem)
  have makes : ∀ name, act.makesReference? = some name →
      OperandName (S.perform act) w ((S.perform act).canon name) := by
    intro name gives
    have quiet : act.quiet = true := by cases act <;> first | rfl | cases gives
    have eq := quiet_same quiet taken
    exact bindings.makes laws wf was.parameters was.plain temps kept formed covered taken output choices
      (place.trans ((congrArg ArrivalAt.place eq).trans covered.2.1.symm)) gives
  refine ⟨⟨was.plain.after wf wt adds.nodes change, was.parameters.move wf wt known,
    bindings.after wf wt adds.nodes known output.1 choices unchanged temps kept change, ?_⟩, makes⟩
  intro x mem
  rcases mem_madeNext mem with ⟨old, _⟩ | ⟨_, ⟨name, eq, rfl⟩ | old⟩
  · exact move x (was.temps x old)
  · exact makes name eq
  · exact move x (was.temps x old)

/-- At a cut, both lists are covered by the available operands. Only
the second list can keep a temporary across a disjoint part move. -/
def KeptFrom (S : State σ) (made : List String) (acts : List (Act σ)) : Prop :=
  ∃ listed parts, S.temporariesKept listed acts parts = true ∧
    (∀ x ∈ listed, x ∈ made) ∧ (∀ x ∈ parts, x ∈ made)

private theorem kept_prefix_with {listed parts : List String} {tail : List (Act σ)}
    (kept : S.temporariesKept listed (acts ++ tail) parts = true)
    (bound : ∀ x ∈ listed, x ∈ made) (parted : ∀ x ∈ parts, x ∈ made) :
    S.temporariesKept listed acts parts = true ∧
      KeptFrom (S.applyAll acts) (madeAfter S made acts) tail := by
  induction acts generalizing S made listed parts with
  | nil => exact ⟨rfl, listed, parts, kept, bound, parted⟩
  | cons act acts ih =>
    obtain ⟨_, _, rest⟩ := kept_first (act := act) (acts := acts ++ tail) kept bound parted
    obtain ⟨next, formed⟩ := listed_next (S := S) (act := act) bound parted
    obtain ⟨first, last⟩ := ih rest next formed
    refine ⟨?_, last⟩
    rw [List.cons_append, State.temporariesKept, Bool.and_eq_true] at kept
    rw [State.temporariesKept, Bool.and_eq_true]
    exact ⟨kept.1, first⟩

theorem kept_prefix {tail : List (Act σ)} (kept : S.temporariesKept made (acts ++ tail) = true) :
    S.temporariesKept made acts = true ∧
      KeptFrom (S.applyAll acts) (madeAfter S made acts) tail :=
  kept_prefix_with kept (fun _ h => h) (fun _ h => nomatch h)

theorem ReadyOperands.divided (ready : ReadyOperands S u made) (laws : StateLaws σ) (wf : WF S)
    (kept : KeptFrom S made (act :: acts)) {ref : String}
    (divides : ref ∈ act.divides) (reads : S.readsVal ref = true) (known : S.placesKnown ref = true)
    (isRef : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true) :
    OperandAt S u (S.canon ref) := by
  obtain ⟨_, _, check, bound, parted⟩ := kept
  exact ready.bindings.divided laws wf ready.plain ready.temps (kept_first check bound parted).1
    divides reads known isRef

private theorem edge_operands_with (laws : StateLaws σ) (taken : ActsTaken σ S acts a b prior out)
    (wf : WF S) (formed : S.actsFormed acts = true) {listed parts : List String}
    (kept : S.temporariesKept listed acts parts = true) (bound : ∀ x ∈ listed, x ∈ made) (parted : ∀ x ∈ parts, x ∈ made)
    (known : ∀ pre post, acts = pre ++ post → (S.applyAll pre).known = S.known)
    (admits : out w) (took : w.took = b.took) (place : w.place = b.place) :
    ∃ v, prior v ∧ (CoversUnder σ S a v ∨ (acts = [] ∧ a = b ∧ v = w)) ∧
      (∀ x, OperandName S v x → OperandName (S.applyAll acts) w x) ∧
      (ReadyOperands S v made → ReadyOperands (S.applyAll acts) w (madeAfter S made acts) ∧
        ∀ pre one post name, acts = pre ++ one :: post → one.makesReference? = some name →
          OperandName (S.applyAll acts) w (((S.applyAll pre).perform one).canon name)) := by
  induction acts generalizing S a prior made listed parts with
  | nil =>
    cases taken
    refine ⟨w, admits, .inr ⟨rfl, rfl, rfl⟩, fun _ h => h, fun was => ⟨was, ?_⟩⟩
    intro pre one post name eq
    cases pre <;> cases eq
  | cons act acts ih =>
    obtain ⟨mid, _, source, remaining⟩ := taken_cons taken
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp formed
    obtain ⟨first, edge, rest⟩ := kept_first kept bound parted
    obtain ⟨bound, parted⟩ := listed_next (S := S) (act := act) bound parted
    have after : (S.perform act).known = S.known := known [act] acts rfl
    obtain ⟨u, from_, covered, move, next_⟩ := ih remaining (perform_addsWF laws wf act head).2 tail rest bound parted
      (fun pre post eq => (known (act :: pre) post (by rw [eq]; rfl)).trans after.symm)
    have same : u.took = mid.took ∧ u.place = mid.place := by
      rcases covered with c | ⟨_, eq, same⟩
      · exact ⟨c.1, c.2.1⟩
      · rw [eq, same]
        exact ⟨took, place⟩
    obtain ⟨v, input, cover, step, advance⟩ :=
      ReadyOperands.advance laws wf head edge first after (source u from_) same.1 same.2
    refine ⟨v, input, .inl cover, fun x old => move x (step x old), ?_⟩
    intro was
    obtain ⟨now, makes⟩ := advance was
    obtain ⟨last, madeHere⟩ := next_ now
    refine ⟨last, ?_⟩
    intro pre one post name eq gives
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact move _ (makes name gives)
    | cons hd pre =>
      obtain ⟨rfl, tailEq⟩ := List.cons.inj eq
      exact madeHere pre one post name tailEq gives

theorem edge_operands (laws : StateLaws σ) (taken : ActsTaken σ S acts a b prior out)
    (wf : WF S) (formed : S.actsFormed acts = true) (kept : S.temporariesKept made acts = true)
    (known : ∀ pre post, acts = pre ++ post → (S.applyAll pre).known = S.known)
    (admits : out w) (took : w.took = b.took) (place : w.place = b.place) :
    ∃ v, prior v ∧ (CoversUnder σ S a v ∨ (acts = [] ∧ a = b ∧ v = w)) ∧
      (∀ x, OperandName S v x → OperandName (S.applyAll acts) w x) ∧
      (ReadyOperands S v made → ReadyOperands (S.applyAll acts) w (madeAfter S made acts) ∧
        ∀ pre one post name, acts = pre ++ one :: post → one.makesReference? = some name →
          OperandName (S.applyAll acts) w (((S.applyAll pre).perform one).canon name)) :=
  edge_operands_with laws taken wf formed kept (fun _ h => h) (fun _ h => nomatch h) known admits took place

end Kernel.ReferentVersions
