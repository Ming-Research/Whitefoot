module

public import Whitefoot.StateProof.CheckedTyping
public import Whitefoot.StateProof.MappedMeasures

/-! # Returning calls and their postconditions -/

@[expose] public section


namespace Kernel.StateProof
open Extend ReadMapProof

variable {σ : StateSetting}

/-- Protecting an exit changes neither the plain measures of its
equation nor the nodes in which they are read. -/
private theorem written_measures {t st batch : State σ} {info : CallInfo σ} {w : SValuation}
    {id : String} {body : Stated} {m : ReadMap} {tag : Option String} (laws : StateLaws σ)
    (old : MeasuresTyped σ (t.addMapped id body m .call (tag.map fun z => (info.result, z))) w) :
    MeasuresTyped σ (t.addWritten st batch info id body m tag) w := by
  unfold State.addWritten
  split
  · next d found =>
    obtain ⟨rfl, ⟨mapped, checked, link⟩, reads, bound, stable, _⟩ := checkedExit_some found
    obtain ⟨_, _, _, _, _, _, _, _, image, _⟩ := back_occurrence laws link
    rw [image] at checked
    change MeasuresTyped σ (t.addMapped id body m .call none) w at old
    have plainEq : t.addMapped id body m .call none =
        t.addFact id [] d.lengthClause .call none := by
      simp [State.addMapped, checked, State.addRead, reads, bound, stable]
    rw [plainEq] at old
    unfold State.publishFact State.addFact
    unfold State.addFact at old
    split
    · next dup =>
      have dup : (t.facts.any fun x => x.id == id) = true := dup
      rw [ite_eq_left dup] at old
      exact old
    · next fresh =>
      have fresh : ¬(t.facts.any fun x => x.id == id) = true := fresh
      rw [ite_eq_right fresh] at old
      rintro p ⟨f, hf, plain, r, hr, hm⟩
      rcases List.mem_append.mp hf with prev | added
      · exact old p ⟨f, List.mem_append_left _ prev, plain, r, hr, hm⟩
      · obtain rfl := List.mem_singleton.mp added
        exact old p ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, r, hr, hm⟩
  · exact old

/-- Measure typing after the original map has been extended with private
operands. Only the actual input witnesses supply whole-value typing. -/
theorem return_posts_typed (before batch : State σ) {info : CallInfo σ} {s : State σ} {w : SValuation}
    {m : ReadMap} {bs : List ContractMeasures.Binding} {f : RelFrame σ.toRelSetting}
    {entry now : Store} {history : σ.History}
    (laws : StateLaws σ) (ws : WF s) (base : MeasuresTyped σ s w)
    (clauses : info.clausesFormed = true)
    (agrees : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f
      (frameOf σ s (evalAll σ w s) entry now history) info.contract c)
    (selected : ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
      u.mapped m = some y → m.length u.root = none →
      ∃ x ty, Holds1 s w y x ty ∧ typedHeld σ (.owned x) ty = true)
    (bindings : ∀ b ∈ bs, TypedName s w b.checked) :
    MeasuresTyped σ (ContractMeasures.posts s before batch info m bs) w := by
  let Q := fun t : State σ => t.nodes = s.nodes ∧ MeasuresTyped σ t w
  have step : ∀ (plain : Bool) (t : State σ) (id : String) (c : Stated) (tag : Option String), Q t →
      (c, tag) ∈ info.returnClauses → MapSource σ.toRelSetting info.returnCtx .postcondition c →
      Q (match c.checkedValues σ m ((tag.map fun z => (info.result, z)).toList.map Prod.fst) with
        | some body => t.addRead id [] (if plain then body else ContractMeasures.stated bs body)
            .call (tag.map fun z => (info.result, z))
        | none => t) := by
    rintro plain t id c tag ⟨same, old⟩ member source
    split
    · next body checked =>
      refine ⟨(addRead_nodes_eq _ _ _ _ _ _).trans same, ?_⟩
      apply old.addRead
      intro _ route r eq
      cases tag with
      | some z => cases route
      | none =>
        obtain ⟨past, revalidated⟩ := countHistory_exists laws info.contract f
        have ag := agrees (c, none) member (fun _ h => by cases h) _ _ checked past revalidated
        cases body with
        | range => cases plain <;> cases eq
        | rel out =>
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
            cases plain with
            | false =>
              change Stated.rel (ContractMeasures.relation bs out) = Stated.rel r at eq
              cases eq
              unfold TypedName
              rw [same, evalAll_of_nodes w same]
              exact ContractMeasures.relation_names (P := TypedName s w) result bindings
            | true =>
              change Stated.rel out = Stated.rel r at eq
              cases eq
              unfold TypedName
              rw [same, evalAll_of_nodes w same]
              exact result
    · exact ⟨same, old⟩
  have postsDone : Q (info.contract.ensures.zipIdx.foldl (fun t (e,k) =>
      let (c, tag) := e.atResult info.contract.result
      ContractMeasures.addEnsured t before batch info bs s!"{info.site} postcondition {k}" c m tag) s) := by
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
      have source : MapSource σ.toRelSetting info.returnCtx .postcondition c :=
        .inr (.inl ⟨rfl,e,info.contract.result,info.resultTy,rfl,hc.1 e he,by rw [eq]⟩)
      let id := s!"{info.site} postcondition {k}"
      unfold ContractMeasures.addEnsured
      split
      · next d found =>
        have typed := written_measures (st := before) (batch := batch) (t := t)
          (info := info) (id := id) (body := c) (m := m) (tag := tag) (w := w) laws
          (step true t id c tag prev member source).2
        unfold State.addWritten at typed
        dsimp only [id] at typed
        rw [found] at typed
        refine ⟨?_, typed⟩
        unfold State.publishFact State.addFact
        split <;> exact prev.1
      · exact step false t id c tag prev member source
  have allDone : Q (ContractMeasures.posts s before batch info m bs) := by
    unfold ContractMeasures.posts
    refine foldl_inv Q _ ?_ _ postsDone
    rintro t ⟨c,k⟩ mem prev
    have hc := mem_of_mem_zipIdx mem
    exact step false t s!"{info.site} invariant {k}" c none prev (List.mem_append_right _ (List.mem_map_of_mem (f := fun s => (s,none)) hc))
      (mapSource_of_mem_carriedPosts clauses hc)
  exact allDone.2

/-- Private observations introduce no new facts. A checked measure
gets its typing from the observed part, even for a projected path. -/
theorem prepared_posts_typed (before : State σ) {info : CallInfo σ} {s t : State σ} {w : SValuation}
    {m : ReadMap} {bs : List ContractMeasures.Binding} {f : RelFrame σ.toRelSetting}
    {entry now : Store} {history : σ.History} {versions : String → Option String}
    (laws : StateLaws σ) (ws : WF s) (wt : WF t) (base : MeasuresTyped σ s w)
    (clauses : info.clausesFormed = true)
    (prepared : ContractMeasures.Prepared s m versions
      (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs))
    (realized : ∀ b ∈ bs, ContractMeasures.Realized t w
      (frameOf σ t (evalAll σ w t) entry now history) b)
    (agrees : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f
      (frameOf σ t (evalAll σ w t) entry now history) info.contract c)
    (selected : ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
      u.mapped m = some y → m.length u.root = none →
      ∃ x ty, Holds1 s w y x ty ∧ typedHeld σ (.owned x) ty = true) :
    MeasuresTyped σ (ContractMeasures.posts t before s info m bs) w := by
  have grow : Grow s t := prepared.1
  have facts : t.facts = s.facts := prepared.2.1
  have kept : KeepsInputs s w w := fun _ _ => rfl
  have initial : MeasuresTyped σ t w := by
    apply base.of_facts ws wt grow.mem kept
    intro f mem fresh
    exact (fresh (facts ▸ mem)).elim
  refine return_posts_typed before s laws wt initial clauses agrees ?_
    (ContractMeasures.Prepared.typed laws prepared wt.wellFormed realized)
  intro c member u used b y time mapped whole
  obtain ⟨x, ty, held, good⟩ := selected c member u used b y time mapped whole
  exact ⟨x, ty, held.kept_in ws.wellFormed wt.wellFormed grow.mem kept, good⟩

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
  obtain ⟨w, ⟨keep, sub, observed, facts, delivery⟩, fromCall, raw, writes, _⟩ :=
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
  let uses := info.returnClauses.flatMap fun p => p.1.readUses
  let made := ContractMeasures.prepare s m st.rootVer uses
  have prepared : ContractMeasures.Prepared s m st.rootVer uses (made.1, made.2) :=
    ContractMeasures.prepare_spec laws s m st.rootVer uses
  have wt : WF made.1 := (prepare_quiet laws ws m st.rootVer uses).2
  obtain ⟨_, _, realized, agrees⟩ := delivery made.1 made.2 prepared wt.wellFormed
  exact prepared_posts_typed st laws ws wt base clauses prepared realized agrees observed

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
