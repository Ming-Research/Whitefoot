module

public import Whitefoot.StateProof.CheckedTyping
public import Whitefoot.StateProof.MappedMeasures

/-! # Returning calls and their postconditions -/

@[expose] public section


namespace Kernel.StateProof
open Extend ReadMapProof

variable {σ : StateSetting}

/-- Measure typing after the original map has been extended with private
operands. Only the actual input witnesses supply whole-value typing. -/
theorem return_posts_typed {info : CallInfo σ} {s : State σ} {w : SValuation}
    {m : ReadMap} {bs : List ContractMeasures.Binding} {f : RelFrame σ.toRelSetting}
    {entry now : Store} {history : σ.History}
    (laws : StateLaws σ) (ws : WF s) (base : MeasuresTyped σ s w)
    (clauses : info.clausesFormed = true)
    (agrees : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f
      (frameOf σ s (evalAll σ w s) entry now history) info.contract.result c)
    (selected : ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
      u.mapped m = some y → m.length u.root = none →
      ∃ x ty, Holds1 s w y x ty ∧ typedHeld σ (.owned x) ty = true)
    (bindings : ∀ b ∈ bs, TypedName s w b.checked) :
    MeasuresTyped σ (ContractMeasures.posts s info m bs) w := by
  let Q := fun t : State σ => t.nodes = s.nodes ∧ MeasuresTyped σ t w
  have step : ∀ (t : State σ) (id : String) (c : Stated) (tag : Option String), Q t →
      (c, tag) ∈ info.returnClauses → MapSource σ.toRelSetting info.returnCtx .postcondition c →
      Q (ContractMeasures.addPost t bs id c m (tag.map fun z => (info.result, z))) := by
    rintro t id c tag ⟨same, old⟩ member source
    unfold ContractMeasures.addPost
    split
    · next body checked =>
      refine ⟨(addRead_nodes_eq _ _ _ _ _ _).trans same, ?_⟩
      apply old.addRead
      intro _ route r eq
      cases tag with
      | some z => cases route
      | none =>
        have ag := agrees (c, none) member (fun _ h => by cases h) _ _ checked
        cases body with
        | range => cases eq
        | rel out =>
          change Stated.rel (ContractMeasures.relation bs out) = Stated.rel r at eq
          cases eq
          cases c with
          | range =>
            have impossible := (checkedValues_stable checked).1
            cases impossible
          | rel rel =>
            have shape : RelShaped [] rel := shaped_source laws source
            have result : ∀ p ∈ out.valueMeasures, TypedName s w p.1 := by
              apply measured_names (TypedName s w) shape checked
              · exact fun u hu => typedName_of_frame ws (ag.2.2 u hu)
              · intro u hu sel len y hy
                obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp sel
                obtain ⟨_, _, held, good⟩ := selected _ member u hu b y hb hy len
                exact typedName_of_held ws held good
            unfold TypedName
            rw [same, evalAll_of_nodes w same]
            exact ContractMeasures.relation_names (P := TypedName s w) result bindings
    · exact ⟨same, old⟩
  have postsDone : Q (info.contract.ensures.zipIdx.foldl (fun t (e,k) =>
      let (c, tag) := e.atResult info.contract.result
      ContractMeasures.addPost t bs s!"{info.site} postcondition {k}" c m (tag.map fun z => (info.result,z))) s) := by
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
  have allDone : Q (ContractMeasures.posts s info m bs) := by
    unfold ContractMeasures.posts
    refine foldl_inv Q _ ?_ _ postsDone
    rintro t ⟨c,k⟩ mem prev
    have hc := mem_of_mem_zipIdx mem
    exact step t _ c none prev (List.mem_append_right _ (List.mem_map_of_mem (f := fun s => (s,none)) hc))
      (mapSource_of_mem_carriedPosts clauses hc)
  exact allDone.2

/-- Private observations introduce no new facts. A checked measure
gets its typing from the observed part, even for a projected path. -/
theorem prepared_posts_typed {info : CallInfo σ} {s t : State σ} {w : SValuation}
    {m : ReadMap} {bs : List ContractMeasures.Binding} {f : RelFrame σ.toRelSetting}
    {entry now : Store} {history : σ.History} {versions : String → Option String}
    (laws : StateLaws σ) (ws : WF s) (wt : WF t) (base : MeasuresTyped σ s w)
    (clauses : info.clausesFormed = true)
    (prepared : ContractMeasures.Prepared s m versions
      (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs))
    (realized : ∀ b ∈ bs, ContractMeasures.Realized t w
      (frameOf σ t (evalAll σ w t) entry now history) b)
    (agrees : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f
      (frameOf σ t (evalAll σ w t) entry now history) info.contract.result c)
    (selected : ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
      u.mapped m = some y → m.length u.root = none →
      ∃ x ty, Holds1 s w y x ty ∧ typedHeld σ (.owned x) ty = true) :
    MeasuresTyped σ (ContractMeasures.posts t info m bs) w := by
  have grow : Grow s t := prepared.1
  have facts : t.facts = s.facts := prepared.2.1
  have kept : KeepsInputs s w w := fun _ _ => rfl
  have initial : MeasuresTyped σ t w := by
    apply base.of_facts ws wt grow.mem kept
    intro f mem fresh
    exact (fresh (facts ▸ mem)).elim
  refine return_posts_typed laws wt initial clauses agrees ?_
    (ContractMeasures.Prepared.typed laws prepared wt.wellFormed realized)
  intro c member u used b y time mapped whole
  obtain ⟨x, ty, held, good⟩ := selected c member u used b y time mapped whole
  exact ⟨x, ty, held.kept_in ws.wellFormed wt.wellFormed grow.mem kept, good⟩

open ContractMeasures in
private theorem number_nil : ∀ x, number [] x = x
  | .add a b => by simp only [number, number_nil a, number_nil b]
  | .sub a b => by simp only [number, number_nil a, number_nil b]
  | .mul a b => by simp only [number, number_nil a, number_nil b]
  | .measure .. | .lit .. | .flt .. | .name .. | .entry .. => rfl
  | .field .. | .payload .. | .index .. | .deref .. | .row .. => rfl

open ContractMeasures in
private theorem relation_nil : ∀ r, relation [] r = r
  | .truth1 _ a => by rw [relation, relation_nil a]
  | .truth2 _ a b => by simp only [relation, relation_nil a, relation_nil b]
  | .cmp .. => by simp only [relation, number_nil]
  | .paired .. => by simp only [relation, number_nil]
  | .defined .. | .isV .. | .unchanged .. | .bare .. => rfl

private theorem post_nil (s : State σ) (id : String) (c : Stated) (m : ReadMap)
    (route : Option (String × String)) :
    ContractMeasures.addPost s [] id c m route = s.addMapped id c m .call route := by
  unfold ContractMeasures.addPost State.addMapped
  cases c.checkedValues σ m (route.toList.map Prod.fst) with
  | none => rfl
  | some body =>
    cases body with
    | range => rfl
    | rel r => simp only [ContractMeasures.stated, relation_nil]

private theorem posts_nil (st : State σ) (info : CallInfo σ) :
    ContractMeasures.posts (callReadMap σ st info).1 info (callReadMap σ st info).2 [] =
      callContinuation σ st info := by
  unfold ContractMeasures.posts callContinuation
  cases callReadMap σ st info
  simp only [post_nil]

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
  obtain ⟨w, ⟨nodes, keep, sub, facts, delivery⟩, fromCall, raw, writes, selected⟩ :=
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
  have deliver : ∀ t bs, ContractMeasures.Prepared s m st.rootVer
      (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs) → WF t →
      MeasuresTyped σ (ContractMeasures.posts t info m bs) w := by
    intro t bs prepared wt
    obtain ⟨_, _, realized, agrees⟩ := delivery t bs prepared wt.wellFormed
    refine prepared_posts_typed laws ws wt base clauses prepared realized agrees ?_
    intro c member u used b y time mapped single
    obtain ⟨x, ty, held, good⟩ := selected c member u used b y time mapped single
    refine ⟨x, ty, ⟨?_, ?_⟩, good⟩
    · rw [← show (callContinuation σ st info).nodes = s.nodes from nodes]
      exact held.node
    · rw [← evalAll_of_nodes w (show (callContinuation σ st info).nodes = s.nodes from nodes)]
      exact held.content
  rw [← posts_nil st info]
  exact deliver s [] ⟨Grow.refl _, rfl, fun _ h => nomatch h⟩ ws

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
