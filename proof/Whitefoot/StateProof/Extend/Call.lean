module

public import Whitefoot.StateProof.CallReadInputs
public import Whitefoot.StateProof.Extend.Checked

/-!
# A call's continuation keeps a state well formed: `CallExtends`

The continuation is built in three steps, and each keeps every node, fact,
join and carried form and leaves the state well formed:

- the writes of the callee's row (`callWritten_inv`), each through a passed
  reference at every target it has (`throughStep_inv`), then the windows an
  operation table row gives (`callValued_inv`). Each version is named
  from the call's site, which names nothing in the state before the call, so
  a version's name is new or a version's already (`ThroughInv`);
- the result and the reads of the referents the clauses ask for
  (`callReadMap_inv`), each read through the value a passed reference stands
  for;
- the postconditions and the type invariants, each added only where the state
  can read it (`addMapped_wf`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs CallReads

variable {σ : StateSetting}

/-! ## What a formed call gives -/

/-- What the proof reads of `CallInfo.argumentsFormed`: what `Formed` gives,
that the callee's parameters are distinct, what each of its writes names, and
that no alias has a name of the call's. -/
structure CallFormed (info : CallInfo σ) (st : State σ) : Prop where
  formed : CallReads.Formed info st
  distinct : info.contract.params.Nodup
  writes : ∀ w ∈ σ.rowWrites info.callee, ∃ ref row, info.actualWrite st.canon w = some (ref, row) ∧
    (∀ p ∈ row.positions, st.isVal p = true) ∧ st.has ref = true
  aliases : ∀ a ∈ st.aliases, ¬ Prefixed info.site a.1

theorem callFormed_of {info : CallInfo σ} {st : State σ} (h : info.formedIn st = true) : CallFormed info st := by
  have hF := CallReads.formed_of h
  unfold CallInfo.formedIn at h
  rw [Bool.and_eq_true] at h
  have h := h.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h9⟩, _⟩, _⟩, _⟩, _⟩, h14⟩, _⟩ := h
  refine ⟨hF, of_decide_eq_true h2, ?_, fun a ha => not_prefixed (List.all_eq_true.1 h14 a ha)⟩
  · intro w hm
    have h := List.all_eq_true.1 h9 w hm
    cases ha : info.actualWrite st.canon w with
    | none =>
      rw [ha] at h
      cases h
    | some p =>
      obtain ⟨ref, row⟩ := p
      rw [ha] at h
      have h' : ((!(st.targetsOf st.nodes.length ref).isEmpty && row.positions.all st.isVal) &&
        ((st.tyOf ref).bind σ.referent).any (fun ty =>
          row.typedAt σ ty && (st.targetsOf st.nodes.length ref).all fun t =>
            t.writable && (st.versionType t.root t.path).any fun backing =>
              if t.capture.isSaved then !st.fromMap t
              else if !t.capture.isRun then (st.placeTy (st.rootVer t.root |>.getD t.ver) t).any (σ.sameTy · ty)
              else (σ.element ty).any fun el => (σ.element backing).any (σ.sameTy el))) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h'
      refine ⟨ref, row, rfl, List.all_eq_true.1 h'.1.2, ?_⟩
      cases ht : st.tyOf ref with
      | none =>
        have h2 := h'.2
        rw [ht] at h2
        cases h2
      | some ty => exact has_of_tyOf ht

/-! ## A passed reference stands for a value -/

/-- Each passed reference is a parameter's, since the arguments are as many
as the parameters, so formation has checked it. -/
theorem ref_readsVal {info : CallInfo σ} {st : State σ} (hf : CallFormed info st) :
    ∀ p r, (p, r) ∈ info.refs → st.readsVal r = true := by
  intro p r hm
  have hk : p ∈ info.refs.map (·.1) := List.mem_map.2 ⟨(p, r), hm, rfl⟩
  have hin : ∀ x ∈ info.contract.params, x ∈ info.values.map (·.1) ++ info.refs.map (·.1) := by
    intro x hx
    rw [← hf.formed.params] at hx
    obtain ⟨⟨y, ty⟩, hy, he⟩ := List.mem_map.1 hx
    have he' : y = x := he
    subst he'
    obtain ⟨v, hl, _⟩ := hf.formed.args y ty hy
    split at hl
    · exact List.mem_append_right _ (List.mem_map.2 ⟨(y, v), mem_of_lookup _ hl, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨(y, v), mem_of_lookup _ hl, rfl⟩)
  have hp := nodup_full _ _ hf.distinct hin (Nat.le_of_eq hf.formed.count) p (List.mem_append_right _ hk)
  rw [← hf.formed.params] at hp
  obtain ⟨⟨q, ty⟩, hq, he⟩ := List.mem_map.1 hp
  have he' : q = p := he
  subst he'
  obtain ⟨v, hl, hv⟩ := hf.formed.args q ty hq
  split at hl
  · rw [lookup_of_mem (nodup_right hf.formed.keys) hm] at hl
    rw [Option.some.inj hl]
    exact hv
  · exact absurd hk (nodup_apart hf.formed.keys q (List.mem_map.2 ⟨(q, v), mem_of_lookup _ hl, rfl⟩))

/-! ## The names a call makes

Each begins with the call's site and a space (`Prefixed`). -/

theorem writeName_prefixed (info : CallInfo σ) (i : Nat) : Prefixed info.site (info.writeName i) :=
  prefixed_more (written_prefixed (y := info.site ++ " write ") (r := []) (List.append_nil _).symm) (toString i)

theorem prefixed_plain {site y : String} (hs : State.madeByTransfer (site ++ " ") = false) (h : Prefixed site y) :
    Plain y.toList := by
  obtain ⟨s, hs'⟩ := h
  rw [← hs']
  refine Plain.append ⟨?_, fun hp => ?_⟩ s
  · rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  · have h1 := not_v_of_made hs
    have h2 : (site ++ " ").startsWith "v " = true := by
      rw [String.startsWith_string_iff, show "v ".toList = ['v', ' '] by decide]
      exact hp
    rw [h1] at h2
    cases h2

theorem prefixed_version (hl : StateLaws σ) {st : State σ} {info : CallInfo σ} (hf : CallFormed info st) {x : String}
    (h : Prefixed info.site x) : VersionName st x := by
  have hp := prefixed_plain hf.formed.site h
  refine ⟨?_, ?_, noConst_of_space hl hp.1, not_v_of_plain hp⟩
  · rw [has_false_iff]
    intro n hn he
    exact hf.formed.nodes n hn (by rw [he]; exact h)
  · cases ha : st.aliases.lookup x with
    | none => rfl
    | some b => exact absurd h (hf.aliases _ (mem_of_lookup _ ha))

/-! ## The writes -/

theorem ThroughInv.start {st : State σ} (w : WF st) : ThroughInv st st := ⟨Rooted.refl st, w, fun _ h => Or.inl h⟩

/-- One write of the call, whatever writes of the same call came before. -/
theorem writeThrough_inv {st s : State σ} (h : ThroughInv st s) {ref : String} {targets : List RefTarget}
    {place : SPath} {wk : WriteKind} {ver : String} {region : State.ThroughSource}
    (ht : ∀ t ∈ targets, TargetOk s t)
    (hn : ∀ i, VersionName st (State.writtenVersion ver i) ∧ VersionName st (ver ++ "?" ++ toString i))
    (href : st.has (st.canon ref) = true) (hw : WriteReads st place wk)
    (hrow : ∀ e, region.entry = some e → RowReads st e) :
    ThroughInv st (s.writeThrough ref targets place wk ver region) := by
  rw [writeThrough_eq]
  exact (foldl_inv (fun u => ThroughInv st u ∧ ∀ t ∈ targets, TargetOk u t) targets.zipIdx
    (g := throughStep ref place wk ver region) (fun u a ha hu => by
      obtain ⟨t, i⟩ := a
      refine ⟨throughStep_inv hu.1 (hu.2 t (mem_of_mem_zipIdx ha)) (hn i).1 (hn i).2 href hw hrow, fun t' ht' => ?_⟩
      exact (hu.2 t' ht').mono (throughStep_kept ref place wk ver region u (t, i))) s ⟨h, ht⟩).1

theorem callWritten_inv (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : CallFormed info st) : ThroughInv st (callWritten σ st info) := by
  unfold callWritten
  dsimp only
  refine foldl_inv (ThroughInv st) _ (fun s a ha h => ?_) st (ThroughInv.start w)
  obtain ⟨⟨r, row⟩, i⟩ := a
  have hm : (r, row) ∈ callWrites σ info st.canon := mem_of_mem_zipIdx ha
  unfold callWrites at hm
  obtain ⟨wr, hwr, hact⟩ := List.mem_filterMap.1 hm
  obtain ⟨ref, row', he, hpos, href⟩ := hf.writes wr hwr
  rw [hact] at he
  cases he
  have hposh : ∀ p ∈ row.positions, st.has p = true := fun p hp => has_of_isVal (hpos p hp)
  have hname := writeName_prefixed info i
  dsimp only
  refine writeThrough_inv h (targetsOf_ok h.wf _ _) (fun j => ⟨?_, ?_⟩) ?_ ⟨fun p hp => ?_, fun x hx => by cases hx⟩
    fun e he => ?_
  · exact prefixed_version hl hf (prefixed_more (prefixed_more hname "#") (toString j))
  · exact prefixed_version hl hf (prefixed_more (prefixed_more hname "?") (toString j))
  · rw [w.canon href]
    exact href
  · rw [subscripts_append] at hp
    refine hposh p ?_
    unfold RowRegion.positions
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hp
  · rw [← Option.some.inj he]
    exact ⟨hposh, fun rv hrv => has_of_isVer (w.rootsVer rv hrv)⟩

/-! ## What a table row gives -/

/-- A target of a table row's call: one of a passed reference, whose version
before the call it names. -/
theorem tableTarget_spec {st : State σ} {info : CallInfo σ} {op : String} {t : TableTarget}
    (h : t ∈ (tableCall st info op).targets) :
    ∃ p r before, (p, r) ∈ info.refs ∧ t.target ∈ st.targetsOf st.nodes.length (st.canon r) ∧
      st.rootVer t.target.root = some before ∧
        t = ⟨t.target, st.writeSource (st.locationsOf t.target) t.target.root (st.canon r), before⟩ := by
  obtain ⟨o, ho, ht⟩ := List.mem_flatMap.1 h
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 ho
  cases hr : info.refs.lookup x with
  | none =>
    simp only [hr] at hx
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 hx
    cases ht
  | some r =>
    simp only [hr, Option.some.injEq] at hx
    subst hx
    obtain ⟨t0, ht0, h1⟩ := List.mem_filterMap.1 ht
    obtain ⟨before, hb, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨x, r, before, mem_of_lookup _ hr, ht0, hb, rfl⟩

theorem windows_targets {c : TableCall} {k : Nat} {t : TableTarget} (h : (k, t) ∈ c.windows) : t ∈ c.targets := by
  unfold TableCall.windows at h
  obtain ⟨⟨ts, i⟩, hts, ht⟩ := List.mem_flatMap.1 h
  obtain ⟨t', ht', he⟩ := List.mem_map.1 ht
  cases he
  obtain ⟨o, ho, h1⟩ := List.mem_filterMap.1 (mem_of_mem_zipIdx hts)
  cases o with
  | value _ => cases h1
  | ref us =>
    cases h1
    exact table_target_mem ho ht'

/-- A table row's call reads the values it is passed, and each reference with
what its paths are read through. -/
theorem tableCall_has {st : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st) (op : String) :
    ∀ y ∈ (tableCall st info op).reads, st.has y = true := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨o, ho, hyo⟩ := List.mem_flatMap.1 hy
    obtain ⟨x, hx, hxo⟩ := List.mem_filterMap.1 ho
    cases hr : info.refs.lookup x with
    | some r =>
      simp only [hr, Option.some.injEq] at hxo
      subst hxo
      cases hyo
    | none =>
      simp only [hr] at hxo
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hxo
      have hyv : y = st.canon v := List.mem_singleton.1 hyo
      subst hyv
      rw [← hf.formed.params] at hx
      obtain ⟨⟨x', ty⟩, hm, he⟩ := List.mem_map.1 hx
      have he' : x' = x := he
      subst he'
      obtain ⟨v', hl, hval⟩ := hf.formed.args x' ty hm
      split at hl
      · rw [hr] at hl
        cases hl
      · rw [hv] at hl
        rw [Option.some.inj hl]
        exact has_of_isVal hval
  · obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.1 hy
    obtain ⟨p, r, before, hm, htg, hb, he⟩ := tableTarget_spec ht
    have href : st.has (st.canon r) = true := has_of_isVal (ref_readsVal hf p r hm)
    have hsrc := rangeSource_has w t.target.root (ref := st.canon r) (by rw [w.canon href]; exact href)
    have hok := targetsOf_ok w _ _ _ htg
    rw [he] at hyt
    have hyt' : y ∈ before :: (st.rangeSource t.target.root (st.canon r)).ref ::
        ((st.rangeSource t.target.root (st.canon r)).projection.toList ++ choiceReads t.target.choice) := hyt
    rcases List.mem_cons.1 hyt' with h | h
    · rw [h]
      exact has_of_isVer (w.rootsVer _ (mem_of_lookup _ hb))
    rcases List.mem_cons.1 h with h | h
    · exact hsrc y (by rw [h]; exact List.mem_cons_self)
    rcases List.mem_append.1 h with h | h
    · exact hsrc y (List.mem_cons_of_mem _ h)
    · exact choice_has hok y h

/-- One window of a row's call keeps what the writes keep. -/
theorem storedStep_inv (hl : StateLaws σ) {st s : State σ} {info : CallInfo σ} (hf : CallFormed info st)
    {c : TableCall} (hc : ∀ y ∈ c.reads, st.has y = true) (h : ThroughInv st s) {x : Nat × TableTarget}
    (hx : x ∈ c.windows) : ThroughInv st (storedStep info.site c s x) := by
  have kept := h.rooted.adds.kept
  unfold storedStep
  split
  · next old hr =>
    split
    · next ty hty =>
      have hname := prefixed_version hl hf (unused_prefixed s (rowName_prefixed info.site x.1) [])
      obtain ⟨h1, v1⟩ := addNode_version_inv h (v := .stored old c x.1 x.2) (ty := ty) hname (fun y hy => by
        have hy' : y ∈ old :: (c.reads ++ x.2.reads) := hy
        rcases List.mem_cons.1 hy' with hy' | hy'
        · rw [hy']
          exact has_of_tyOf hty
        · rcases List.mem_append.1 hy' with hy' | hy'
          · exact kept.has (hc y hy')
          · exact kept.has (hc y (table_target_reads (windows_targets hx) y hy'))) rfl
      exact ⟨h1.rooted.trans (setRoot_rooted _ x.2.src.root _), (setRoot_wf h1.wf x.2.src.root v1).2, h1.new⟩
    · exact h
  · exact h

theorem callValued_inv (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : CallFormed info st) : ThroughInv st (callValued σ st info) := by
  have h := callWritten_inv hl w hf
  unfold callValued
  split
  · next op _ =>
    exact foldl_inv (ThroughInv st) _ (fun s x hx hs => storedStep_inv hl hf (tableCall_has w hf op) hs hx) _ h
  · exact h

theorem callResult_has {st : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st) :
    ∀ y ∈ (⟨info.result, .val (callResult σ st info), info.resultTy⟩ : SNode σ).reads, st.has y = true := by
  unfold callResult
  split
  · next op _ => exact tableCall_has w hf op
  · intro y hy
    cases hy

/-! ## The result and the reads of the referents -/

/-- The result is added to the state after the call's writes, and the reads of
the referents then only add values. -/
theorem callReadMap_result (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : CallFormed info st) :
    Quiet (callValued σ st info)
        ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) ∧
      MapInv ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy)
        (callReadMap σ st info) := by
  have h1 := callValued_inv hl w hf
  have hv := callResult_has w hf
  have hk : ∀ T : State σ, kindOk T ⟨info.result, .val (callResult σ st info), info.resultTy⟩ = true := by
    intro T
    unfold callResult
    split <;> rfl
  unfold callReadMap
  dsimp only
  generalize callValued σ st info = T at h1 ⊢
  generalize callResult σ st info = sv at hv hk ⊢
  have hn := fresh_name hf.formed.fresh
  have h2 := addValue_wf h1.wf (name := info.result) (sv := sv) (ty := info.resultTy) fun _ =>
    ⟨by rw [h1.rooted.aliases]; exact hn.free, hn.noConst, fun y hy => h1.rooted.adds.kept.has (hv y hy), hk T,
      readNamed_of_not_v hn.notRead⟩
  generalize T.addValue info.result sv info.resultTy = U at h2 ⊢
  have hU : NodesKept st U := (h1.rooted.adds.trans h2.1.adds).kept
  refine ⟨h2.1, foldl_inv (MapInv U) _ (fun acc a ha h => ?_) _ (MapInv.start h2.2 rfl)⟩
  obtain ⟨s, m⟩ := acc
  obtain ⟨p, r⟩ := a
  have hr : st.has (st.canon r) = true := has_of_isVal (ref_readsVal hf p r ha)
  have hs : NodesKept st s := fun x n hx => h.quiet.adds.kept x n (hU x n hx)
  dsimp only
  split
  · exact h
  · split
    · next t ht =>
      refine mapSelections_inv hl h ((singleTarget_ok w ht).mono hs) (hs.has hr) _ _ false fun _ => ⟨?_, ?_⟩
      · exact prefixed_plain hf.formed.site (exitName_prefixed info.site p)
      · intro e he
        obtain ⟨ov, _, hov⟩ := Option.map_eq_some_iff.1 he
        rw [← hov]
        exact prefixed_plain hf.formed.site (entryName_prefixed info.site p)
    · exact mapAlternatives_inv hl h p (hs.has hr) st.rootVer

/-- The result and the reads of the referents only add values to the state
after the call's writes. -/
theorem callReadMap_inv (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : CallFormed info st) : QuietWF (callValued σ st info) (callReadMap σ st info).1 :=
  have h := callReadMap_result hl w hf
  ⟨h.1.trans h.2.quiet, h.2.wf⟩

/-! ## The statement -/

private theorem addPost_wf {st : State σ} (w : WF st) (bs : List ContractMeasures.Binding)
    (id : String) (body : Stated) (m : ReadMap) (route : Option (String × String)) :
    FactsWF st (ContractMeasures.addPost st bs id body m route) := by
  unfold ContractMeasures.addPost
  split
  · exact addRead_wf w id [] _ .call route (.inr rfl)
  · exact ⟨Facts.refl st, w⟩

/-- After private operands have been prepared, installing the checked
clauses changes only facts, including under result tags. -/
theorem posts_wf {st : State σ} (w : WF st) (info : CallInfo σ) (m : ReadMap)
    (bs : List ContractMeasures.Binding) : FactsWF st (ContractMeasures.posts st info m bs) := by
  unfold ContractMeasures.posts
  have written := factsWF_foldl w info.contract.ensures.zipIdx
    (g := fun (s : State σ) ((e, k) : Ensures × Nat) =>
      let (body, tag) := e.atResult info.contract.result
      ContractMeasures.addPost s bs s!"{info.site} postcondition {k}" body m
        (tag.map fun v => (info.result, v)))
    fun s _ ws a _ => by
      obtain ⟨e, k⟩ := a
      dsimp only
      generalize e.atResult info.contract.result = q
      obtain ⟨body, tag⟩ := q
      exact addPost_wf ws _ _ _ _ _
  have carried := factsWF_foldl written.2 info.carriedPosts.zipIdx
    (g := fun (s : State σ) ((c, k) : Stated × Nat) =>
      ContractMeasures.addPost s bs s!"{info.site} invariant {k}" c m)
    fun s _ ws a _ => by
      obtain ⟨c, k⟩ := a
      exact addPost_wf ws _ _ _ _ none
  exact ⟨written.1.trans carried.1, carried.2⟩

/-- The promises of the callee only add facts to the state that has the
result. -/
theorem callFacts_quiet (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : QuietWF (callReadMap σ st info).1 (callContinuation σ st info) := by
  have h := callReadMap_inv hl w (callFormed_of hf)
  unfold callContinuation
  generalize callReadMap σ st info = r at h ⊢
  obtain ⟨T, m⟩ := r
  dsimp only at h ⊢
  have h1 := factsWF_foldl h.2 info.contract.ensures.zipIdx
    (g := fun (st : State σ) ((e, k) : Ensures × Nat) =>
      let (body, tag) := e.atResult info.contract.result
      st.addMapped s!"{info.site} postcondition {k}" body m .call (tag.map fun v => (info.result, v)))
    fun s _ ws a _ => by
      obtain ⟨e, k⟩ := a
      dsimp only
      generalize e.atResult info.contract.result = q
      obtain ⟨body, tag⟩ := q
      exact addMapped_wf ws _ _ _ _ _ (Or.inr rfl)
  exact h1.quiet.trans (factsWF_foldl h1.2 _ fun s _ ws a _ => by
    obtain ⟨c, k⟩ := a
    exact addMapped_wf ws _ _ _ _ none (Or.inl rfl)).quiet

/-- A call's continuation only adds values and facts to the state after the
call's writes. -/
theorem callContinuation_quiet (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : QuietWF (callValued σ st info) (callContinuation σ st info) :=
  (callReadMap_inv hl w (callFormed_of hf)).trans (callFacts_quiet hl w hf)

theorem callContinuation_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : AddsWF st (callContinuation σ st info) :=
  have h := callContinuation_quiet hl w hf
  ⟨(callValued_inv hl w (callFormed_of hf)).rooted.adds.trans h.1.adds, h.2⟩

end Extend
end StateProof

open StateProof StateProof.Extend

/-- What a table row's call reads names nodes of the state before the call. -/
theorem tableReads : StateProof.CallReads.TableReads :=
  fun _ _ _ hw hf op => tableCall_has (wellFormed_iff.1 hw) (callFormed_of hf) op

theorem callExtends : CallExtends := by
  intro σ hl st info hw hf
  have h := callContinuation_wf hl (wellFormed_iff.1 hw) hf
  exact ⟨h.1.extends, h.2.wellFormed⟩

end Kernel
