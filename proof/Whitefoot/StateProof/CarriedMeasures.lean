module

public import Whitefoot.StateProof.JoinMeasures
public import Whitefoot.StateProof.Header
public import Whitefoot.StateProof.RunConstants
public import Whitefoot.DescribeProof.EdgeMeasures

/-! # Carry the sources of future join bounds across non-join transfers -/

@[expose] public section


namespace Kernel.StateProof
open Extend

variable {σ : StateSetting} {s t : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {prior out : SValuation → Prop} {acts : List (Act σ)}

private theorem through_carried (st : State σ) (ref : String) (ts : List RefTarget)
    (path : SPath) (edit : WriteKind) (ver : String) (region : State.ThroughSource) :
    (st.writeThrough ref ts path edit ver region).carried = st.carried := by
  unfold State.writeThrough
  apply foldl_preserves State.carried
  rintro u ⟨target,i⟩
  dsimp only
  split
  · split
    · simp only [State.setRoot, addNode_carried]
    · rfl
  · rfl

private theorem read_carried (st : State σ) (x root : String) (path : SPath) :
    (st.readInto x root path).carried = st.carried := by
  unfold State.readInto
  split
  · split
    · simp only [State.readVer]
      split
      · rfl
      · split
        · unfold State.addTypeFacts
          rw [foldl_preserves State.carried, alias_carried]
          rintro z ⟨_,_⟩
          exact (addFact_facts _ _ _ _ _ _).carried
        · exact addValue_carried _ _ _ _
    · split
      · exact addValue_carried _ _ _ _
      · rfl
  · rfl

private theorem perform_carried (laws : StateLaws σ) (wf : WF s) (act : Act σ)
    (ok : act.formedIn s = true) : (s.perform act).carried = s.carried := by
  cases h : act.quiet with
  | true => exact (perform_quiet laws wf act ok h).1.carried
  | false =>
    cases act with
    | constant =>
      simp only [State.perform, State.constRead]
      have fact : ∀ (u : State σ) id cond body src, (u.addFact id cond body src).carried = u.carried :=
        fun _ _ _ _ _ => (addFact_facts _ _ _ _ _ _).carried
      split <;> simp only [fact, read_carried, State.constRoot] <;>
        split <;> first | rfl | exact addNode_carried _ _ _ _
    | declare =>
      simp only [State.perform, State.declare]
      split
      · exact addNode_carried _ _ _ _
      · rfl
    | write =>
      simp only [State.perform, State.write]
      split
      · split
        · exact addNode_carried _ _ _ _
        · rfl
      · rfl
    | through => exact through_carried _ _ _ _ _ _ _
    | atomic =>
      simp only [State.perform, State.atomicEntry]
      rw [foldl_preserves State.carried, read_carried]
      · exact addNode_carried _ _ _ _
      · rintro u ⟨_,_⟩
        split
        · unfold State.addRead
          split
          · exact (addFact_facts _ _ _ _ _ _).carried
          · rfl
        · rfl
    | leave => rfl
    | _ => simp [Act.quiet] at h

theorem acts_carried (laws : StateLaws σ) (wf : WF s) (ok : s.actsFormed acts = true) :
    (s.applyAll acts).carried = s.carried := by
  induction acts generalizing s with
  | nil => rfl
  | cons act rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    exact (ih (perform_addsWF laws wf act ok.1).2 ok.2).trans (perform_carried laws wf act ok.1)

theorem call_carried (laws : StateLaws σ) (wf : WF s) {info : CallInfo σ}
    (ok : info.formedIn s = true) : (callContinuation σ s info).carried = s.carried := by
  rw [(callContinuation_quiet laws wf ok).1.carried]
  have written : (callWritten σ s info).carried = s.carried := by
    unfold callWritten
    apply foldl_preserves State.carried
    rintro u ⟨⟨_,_⟩,_⟩
    exact through_carried _ _ _ _ _ _ _
  unfold callValued
  split
  · refine (foldl_preserves State.carried ?_ _ _).trans written
    intro u x
    unfold storedStep
    split
    · split
      · exact addNode_carried _ _ _ _
      · rfl
    · rfl
  · exact written

theorem invariant_carried (laws : StateLaws σ) (wf : WF s) (derive : State σ → Obligation → Bool)
    (inv : LocalInvariant) (site : String) : (s.localInvariant derive inv site).carried = s.carried := by
  unfold State.localInvariant
  split
  · dsimp only
    rw [addMapped_carried]
    exact (valuesFor_inv laws wf _ _ _).quiet.carried
  · rfl

theorem entry_carried (laws : StateLaws σ) {sig : EntrySig σ} (ok : sig.formed = true) :
    (stateAtEntry σ sig).carried = [] := by
  unfold stateAtEntry
  dsimp only
  rw [foldl_preserves State.carried, foldl_preserves State.carried]
  · exact (valuesFor_inv laws (wellFormed_iff.mp (entryRoots_wellFormed laws ok)) _ _ _).quiet.carried.trans
      (entryRoots_shape ok).carried
  all_goals
    rintro u ⟨_,_⟩
    exact addMapped_carried _ _ _ _ _ _

end Kernel.StateProof
