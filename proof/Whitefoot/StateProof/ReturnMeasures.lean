module

public import Whitefoot.StateProof.MappedMeasures

/-! # Returning calls and their postconditions -/

@[expose] public section


namespace Kernel.StateProof
open Extend ReadMapProof

variable {σ : StateSetting}

/-- Keep the actual write and clause supplies with the typed continuation. -/
theorem call_measure_inputs {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {v : SValuation} {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (typed : MeasuresTyped σ st v) :
    ∃ w,
      (∃ before, KeepsInputs st v before ∧ CallInputs st info a' before ∧
        CoversUnder σ (callValued σ st info) a' before ∧ KeepsInputs (callValued σ st info) before w ∧
        w = before.supply ((info.result, some result.held) :: (callReadMap σ st info).2.batch σ
          (returnFrame σ params result a.store a'.store a'.history)) ∧
        before = v.supply (CallWrites.newInputs st (callWritten σ st info) (rootContent st a')) ∧
        CallWrites.Reached st before (rootContent st a') (CallWrites.PathAt st info before a.store)
          (CallWrites.PathAt st info before a.store) (callWritten σ st info) ∧
        CallWrites.Storing st (callWritten σ st info) info a a' before (callValued σ st info)) ∧
      FromCall st info a a' result.held prior w ∧ KeepsInputs st v w ∧
      CoversUnder σ (callContinuation σ st info) a' w ∧ MeasuresTyped σ (callContinuation σ st info) w :=
by
  obtain ⟨w, ⟨nodes, keep, sub, facts, agrees⟩, fromCall, raw, writes, selected⟩ :=
    call_batches laws wf formed input covered returned args res posts invs
  refine ⟨w, writes, fromCall, keep, raw, ?_⟩
  let s := (callReadMap σ st info).1
  let m := (callReadMap σ st info).2
  have ws : WF s := wellFormed_iff.mp (CallReads.reads_wf transfersExtend laws wf formed)
  have base : MeasuresTyped σ s w := by
    apply typed.of_facts (wellFormed_iff.mp wf) ws sub keep
    intro f hf new _ r eq p hp
    obtain ⟨_, _, _, _, h⟩ := (facts f hf).resolve_left new
    rw [eq] at h
    rw [type_no_measure h] at hp
    cases hp
  have clauses : info.clausesFormed = true := by
    simp only [CallInfo.formedIn, Bool.and_eq_true] at formed
    exact formed.2.1
  let Q := fun t : State σ => t.nodes = s.nodes ∧ MeasuresTyped σ t w
  have step : ∀ (t : State σ) (id : String) (c : Stated) (tag : Option String), Q t →
      (c, tag) ∈ info.returnClauses → MapSource σ.toRelSetting info.returnCtx .postcondition c →
      Q (t.addMapped id c m .call (tag.map fun z => (info.result, z))) := by
    rintro t id c tag ⟨same, old⟩ member source
    refine ⟨(addMapped_nodes_eq _ _ _ _ _ _).trans same, ?_⟩
    unfold State.addMapped
    split
    · next body checked =>
      apply old.addRead
      intro _ route r eq
      subst body
      cases tag with
      | some z => cases route
      | none =>
        obtain ⟨past, revalidated⟩ := countHistory_exists laws info.contract
          (returnFrame σ params result a.store a'.store a'.history)
        have ag := agrees (c, none) member (fun _ h => by cases h) _ _ checked past revalidated
        cases c with
        | range =>
          have impossible := (checkedValues_stable checked).1
          cases impossible
        | rel rel =>
          have shape : RelShaped [] rel := shaped_source laws source
          have result : ∀ p ∈ r.valueMeasures, TypedName s w p.1 := by
            apply measured_names (TypedName s w) shape checked
            · exact fun u hu => typedName_of_frame ws (ag.2.2 u hu)
            · intro u hu sel len y hy
              obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp sel
              obtain ⟨x,ty,held,good⟩ := selected _ member u hu b y hb hy len
              have chosen : Holds1 s w y x ty := by
                refine ⟨?_, ?_⟩
                · rw [← show (callContinuation σ st info).nodes = s.nodes from nodes]
                  exact held.node
                · rw [← evalAll_of_nodes w (show (callContinuation σ st info).nodes = s.nodes from nodes)]
                  exact held.content
              exact typedName_of_held ws chosen good
          unfold TypedName
          rw [same, evalAll_of_nodes w same]
          exact result
    · exact old
  have postsDone : Q (info.contract.ensures.zipIdx.foldl (fun t (e,k) =>
      let (c, tag) := e.atResult info.contract.result
      t.addMapped s!"{info.site} postcondition {k}" c m .call (tag.map fun z => (info.result,z))) s) := by
    refine foldl_inv Q _ ?_ s ⟨rfl,base⟩
    rintro t ⟨e,k⟩ mem prev
    have he := mem_of_mem_zipIdx mem
    have hc := clauses
    simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at hc
    have member : e.atResult info.contract.result ∈ info.returnClauses :=
      List.mem_append_left _ (List.mem_map_of_mem he)
    dsimp only
    cases eq : e.atResult info.contract.result with
    | mk c tag =>
      rw [eq] at member
      exact step t _ c tag prev member (.inr (.inl ⟨rfl,e,info.contract.result,info.resultTy,rfl,hc.1 e he,by rw [eq]⟩))
  have allDone : Q (callContinuation σ st info) := by
    unfold callContinuation
    dsimp only
    refine foldl_inv Q _ ?_ _ postsDone
    rintro t ⟨c,k⟩ mem prev
    have hc := mem_of_mem_zipIdx mem
    exact step t _ c none prev (List.mem_append_right _ (List.mem_map_of_mem (f := fun s => (s,none)) hc))
      (mapSource_of_mem_carriedPosts clauses hc)
  exact allDone.2

theorem call_measures {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {v : SValuation} {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (typed : MeasuresTyped σ st v) :
    ∃ w, FromCall st info a a' result.held prior w ∧ KeepsInputs st v w ∧
      CoversUnder σ (callContinuation σ st info) a' w ∧ MeasuresTyped σ (callContinuation σ st info) w :=
by
  obtain ⟨w, _, rest⟩ := call_measure_inputs laws wf formed input covered returned args res posts invs typed
  exact ⟨w, rest⟩

end Kernel.StateProof
