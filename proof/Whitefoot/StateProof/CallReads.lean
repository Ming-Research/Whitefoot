module

public import Whitefoot.StateProof.Extend.Call

/-!
# Piece 9b of part L8's proofs: the reads of a call's continuation (#1681)

The ordinary read map is well formed at the end of its own construction.
This keeps the proof independent of the nodes that projected measures
require later. The public implications retain their existing arguments.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallReads

open Growing

variable {σ : StateSetting}

theorem reads_wf (_ht : TransfersExtend) (hl : StateLaws σ) {st : State σ} {info : CallInfo σ}
    (hw : st.WellFormed = true) (hf : info.formedIn st = true) :
    (callReadMap σ st info).1.WellFormed = true :=
  (Extend.callReadMap_inv hl (Extend.wellFormed_iff.1 hw) (Extend.callFormed_of hf)).2.wellFormed

/-- A selection the map gives a name has a leg in the map. -/
theorem leg_used {m : ReadMap} {u : ReadUse} {a : Bool} {y : String} (sel : u.selection = some a)
    (mapped : u.mapped m = some y) : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
  obtain ⟨leg, resolved, _⟩ := mapped_selection sel mapped
  cases a with
  | false =>
    change m.deref u.root = some leg at resolved
    exact Or.inl (by rw [resolved]; rfl)
  | true =>
    change m.entryDeref u.root = some leg at resolved
    exact Or.inr (by rw [resolved]; rfl)

/-- The map of a range has its length. -/
theorem mapped_length {s : State σ} {w : SValuation} {S : Bool → Store} {m : ReadMap} {u : ReadUse} {h : Held}
    {ty : σ.Ty} {P : Bool → Owned → Prop} {a : Bool} {y : String} {b : RunBase} {es ks : List Place}
    (legs : Mapped s w S m u.root h ty P) (sel : u.selection = some a) (mapped : u.mapped m = some y)
    (held : h = .range b es ks) : ∃ z, m.length u.root = some z := by
  obtain ⟨_, _, _, _, len⟩ := legs
  rw [held] at len
  obtain ⟨z, length, _⟩ := len (leg_used sel mapped)
  exact ⟨z, length⟩

/-- The actual checked map must resolve the requested leg. For a
direct count its mapped name must be the length node, independently
of the contents of either projection. The history only has to have the
argument's binding valid: the count is asked of no store. -/
theorem count_agrees {s : State σ} {w : SValuation} {m : ReadMap} {u : ReadUse}
    {f : RelFrame σ.toRelSetting} {S : Bool → Store} {y : String}
    {P : RootEntry σ.toRelSetting → σ.Ty → Bool → Owned → Prop}
    (wf : s.WellFormed = true) (count : u.CountAvailable σ f) (mapped : u.mapped m = some y)
    (selected : ∀ a, u.selection = some a → ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
      (∀ x, e.held ≠ .owned x) → Mapped s w S m u.root e.held ty (P e ty))
    {h : σ.History} (valid : ∀ e, f.lookup u.root = some e → σ.refValid h e.root = true)
    (entry now : Store) (history : σ.History) :
    u.Agrees σ m { f with history := h } (frameOf σ s (evalAll σ w s) entry now history) := by
  obtain ⟨a, e, ty, b, es, ks, sel, direct, he, ref, _, element, held, _⟩ := count
  obtain ⟨_, _, _, _, len⟩ := selected a sel e ty he ref (by simp [held])
  rw [held] at len
  obtain ⟨leg, resolved, name⟩ := mapped_selection sel mapped
  have used := leg_used sel mapped
  obtain ⟨z, hz, node⟩ := len used
  obtain ⟨t, shape⟩ := Term.measure_of_directLength direct
  have same : y = z := by
    rcases name with ⟨none_, _⟩ | ⟨z', found, h⟩
    · rw [hz] at none_
      cases none_
    cases Option.some.inj (hz.symm.trans found)
    rcases h with ⟨eq, _⟩ | ⟨_, _, notLen⟩
    · exact eq
    · exact absurd shape (notLen t)
  obtain ⟨out, found, val, tp⟩ := holds1_lookup wf node entry now history
  unfold ReadUse.Agrees
  rw [sel, mapped]
  refine ⟨e, ty, out, he, valid e he, ref, same ▸ found, ?_⟩
  unfold ReadUse.selectionAgrees
  rw [held]
  refine ⟨element, by rw [hz]; rfl, ?_⟩
  rw [shape]
  exact ⟨tp, val⟩

/-- Keep the result and the physical return inputs with the selections
of the very valuation that witnesses agreement. Both legs refer to
the call boundary, before or after the actual writes. -/
theorem returned_batch {comparison : Prop} (htr : TransfersExtend) (hrow : TableReads) :
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v w : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → ReturnWith comparison σ st info v a a' params result → ReturnArgs σ st info v params →
    ResultEntry σ info result →
    CoversUnder σ (callValued σ st info) a' w → KeepsInputs st v w →
    (∀ n ∈ (callValued σ st info).nodes, n ∈ st.nodes ∨ n.name.startsWith (info.site ++ " ") = true) →
    let s := (callReadMap σ st info).1
    let m := (callReadMap σ st info).2
    let f := returnFrame σ params result a.store a'.store a'.history
    ∃ w', ReturnBatch st info a a' v w' params result s m ∧ w' = w.supply ((info.result, some result.held) :: m.batch σ f) ∧
      KeepsInputs (callValued σ st info) w w' ∧
      (∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses), ∀ b, u.selection = some b →
        ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
        (∀ x, e.held ≠ .owned x) →
        Mapped s w' (fun b => if b then a.store else a'.store) m u.root e.held ty (fun _ _ => False)) ∧
      (∀ n ∈ st.nodes, n ∈ s.nodes) ∧
      (∀ f ∈ s.facts, f ∈ st.facts ∨ TypeFactHolds s w' f) ∧
      CoversUnder σ s a' w' ∧ KeepsInputs st w w' ∧
      contentIn (evalAll σ w' s) info.result = some result.held ∧
      (∀ n ∈ (callValued σ st info).nodes, w'.own n.name = w.own n.name) ∧
      let g := frameOf σ s (evalAll σ w' s) a'.entry a'.store a'.history
      (∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty) ∧
      ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f g info.contract c := by
  intro σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep _
  have Fm := formed_of hf
  obtain ⟨hsame, _, _, _, _, _, hsrc, _, hconst, hran, hrow'⟩ := hret
  obtain ⟨hentry, hplace, htook, _⟩ := hsame
  have hs := reads_wf htr hl hw hf
  have hW := callValued_versions hw info Fm.nodes
  have hsub : ∀ n ∈ st.nodes, n ∈ (callValued σ st info).nodes := by
    obtain ⟨new, he, _⟩ := hW.nodes
    intro n hn
    rw [he]
    exact List.mem_append_right _ hn
  have hlength : st.nodes.length ≤ (callValued σ st info).nodes.length := by
    obtain ⟨new, he, _⟩ := hW.nodes
    rw [he, List.length_append]
    exact Nat.le_add_left _ _
  obtain ⟨_, hr2, hr3, _⟩ := fresh_parts Fm.fresh
  have hrb := result_fresh Fm hW
  have hfree : NameFree (callValued σ st info) info.result := by
    intro _
    refine ⟨?_, ne_entry_of_made hr3⟩
    rw [hW.aliases]
    exact lookup_none_of_isNone hr2
  have hg0 : Grow (callValued σ st info) ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) :=
    grow_addValue hfree _ _
  have hentryB : ∀ x, (callValued σ st info).has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    obtain ⟨n, hn, he⟩ := node_of_has hx
    obtain ⟨new, hnew, hnamed⟩ := hW.nodes
    rw [hnew] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact absurd he (prefixed_ne_entry Fm.site (hnamed n hn) x)
    · rw [← he]
      exact has_of_mem hn
  have hfacts : ∀ p r, (p, r) ∈ callRefs st info →
      (∀ a, reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a = []) ∨ ∃ h target,
        RefFacts st v (returnFrame σ params result a.store a'.store a'.history)
          (fun b => if b then a.store else a'.store)
          (info.returnClauses.flatMap fun p => p.1.readUses) p r h target := by
    intro p r hm
    obtain ⟨⟨q, x⟩, hx, he⟩ := List.mem_map.1 hm
    cases he
    rcases refFacts_of Fm hargs hres.1 hsrc hx with h | ⟨h, target, F⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, target, F.canon hw⟩
  have hnodup : ((callRefs st info).map (·.1)).Nodup := by
    unfold callRefs
    rw [List.map_map]
    exact nodup_right Fm.keys
  dsimp only
  have hcanon0 : ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).canon = st.canon :=
    funext fun y => (addValue_canon _ _ _ _ y).trans (canon_of_aliases hW.aliases y)
  rw [callReadMap_eq hcanon0] at hs ⊢
  obtain ⟨k1, k2, k3, k4, _, _, k7⟩ := refs_grow st info Fm.site (callRefs st info)
    ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) (startMap st info)
  have hvalue := fun (w' : SValuation) (S : Bool → Store)
      (C : Around st (callValued σ st info)
        ((callRefs st info).foldl (refStep st info)
          ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy, startMap st info)).1 v w' a'.entry S)
      (f : RelFrame σ.toRelSetting) (R : List ReadUse) hR hF hO =>
    refs_value (f := f) (R := R) hl C Fm.site (callRefs st info)
      ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) (startMap st info) hnodup hF hg0 hR rfl
      (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (Grow.refl _) hO
  have hin := k7 _ (Grow.refl _) (InputsOf.nil _ _)
  have hr0 : ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).has info.result = true := by
    refine has_of_mem (n := ⟨info.result, .val (callResult σ st info), info.resultTy⟩) ?_
    rw [addValue_new_nodes _ _ _ _ hrb]
    exact List.mem_cons_self
  have hrn : (⟨info.result, .val (callResult σ st info), info.resultTy⟩ : SNode σ) ∈
      ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).nodes := by
    rw [addValue_new_nodes _ _ _ _ hrb]
    exact List.mem_cons_self
  generalize foldEq : (callRefs st info).foldl (refStep st info)
    ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy, startMap st info) = sm
    at hs k1 k2 k3 k4 hvalue hin ⊢
  obtain ⟨s, m⟩ := sm
  dsimp only at hs k1 k2 k3 k4 hvalue hin ⊢
  have hg : Grow (callValued σ st info) s := hg0.trans k1
  have hwb : (callValued σ st info).WellFormed = true := wf_written hw hs hg hW
  -- The valuation: the result, and each input the reads add.
  obtain ⟨hrname, hrty, W, hheld, hWt⟩ := hres
  let f := returnFrame σ params result a.store a'.store a'.history
  let batch : List (String × Option Held) := (info.result, some result.held) :: m.batch σ f
  have hbatch : ∀ y, y ≠ info.result → batch.lookup y = (m.batch σ f).lookup y := by
    intro y hy
    show List.lookup y ((info.result, some result.held) :: m.batch σ f) = _
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 hy]
  have hfresh : ∀ n ∈ (callValued σ st info).nodes, batch.lookup n.name = none := by
    intro n hn
    have hh := has_of_mem hn
    rw [hbatch _ (fun he => by rw [he, hrb] at hh; cases hh)]
    exact batch_lookup_none hin f (hg0.has hh)
  have hown : ∀ i ∈ m.inputs, (w.supply batch).own i.name = i.content σ f := by
    intro i hi
    refine supply_own w ?_
    rw [hbatch _ (fun he => by
      have h1 := (hin.new i hi).2
      rw [he, hr0] at h1
      cases h1)]
    exact batch_lookup hin f hi
  have hrown : (w.supply batch).own info.result = some result.held := by
    refine supply_own w ?_
    show List.lookup info.result ((info.result, some result.held) :: m.batch σ f) = _
    rw [List.lookup_cons, beq_self_eq_true]
  have hcb' := coversUnder_supply batch hfresh hcb
  have hevalSt : evalAll σ (w.supply batch) st = evalAll σ w st :=
    evalAll_supply w st batch fun n hn => hfresh n (hsub n hn)
  -- The contents of the state before the call.
  have hst : ∀ y, contentIn (evalAll σ v st) y = contentIn (evalAll σ (w.supply batch) st) y := by
    intro y
    rw [hevalSt]
    cases hy : st.has y with
    | true =>
      obtain ⟨n, hn, rfl⟩ := node_of_has hy
      exact hkeep n hn
    | false => rw [contentIn_of_not_has hy, contentIn_of_not_has hy]
  have hsubS : ∀ n ∈ st.nodes, n ∈ s.nodes := fun n hn => hg.mem n (hsub n hn)
  have hcon : ∀ y, st.has y = true →
      contentIn (evalAll σ (w.supply batch) s) y = contentIn (evalAll σ v st) y := by
    intro y hy
    rw [content_cases (w.supply batch) hw hs hsubS (Or.inl hy), hst y]
  have hpl : (w.supply batch).place = v.place := by
    rw [supply_place, hcb.2.1, hplace, hc.2.1]
  have htk : (w.supply batch).took = v.took := by
    rw [supply_took, hcb.1, htook, hc.1]
  have hroots := roots_grow hwb hs hg.mem hg.kept.roots hg.kept.known hg.kept.names hg.kept.entry hcb'
  have hbefore : ∀ r ver, st.rootVer r = some ver → ∃ p, a.place r = some p ∧
      RootAgreement st (evalAll σ v st) a.entry a.store r ver p := by
    intro r ver hr
    exact hc.2.2.2.1 (r, ver) (mem_of_lookup _ hr)
  have C : Around st (callValued σ st info) s v (w.supply batch) a'.entry
      (fun b => if b then a.store else a'.store) := by
    refine ⟨hw, hs, hg, hsub, hlength, hW.aliases, hg.kept.names.trans hW.names, hg.kept.known.trans hW.known,
      hcon, htk, hpl, hW.types, ?_, ?_, ?_⟩
    · intro r ver hr p' hp'
      obtain ⟨p, hp, hagree⟩ := hbefore r ver hr
      rw [hc.2.1, hp] at hp'
      cases hp'
      refine versionOf_of_agreement hl ?_
      rw [hentry]
      exact rootAgreement_grow (w.supply batch) hw hs hsubS (fun x hx => hentryB x (hg.kept.entry x hx))
        (formal?_of_eq (hg.kept.known.trans hW.known) (hg.kept.names.trans hW.names) r) (mem_of_lookup _ hr)
        (rootAgreement_memo hw hst (mem_of_lookup _ hr) hagree)
    · intro r ver hr p' hp'
      have hr' : s.rootVer r = some ver := by
        unfold State.rootVer at hr ⊢
        rw [hg.kept.roots]
        exact hr
      obtain ⟨p, hp, hagree⟩ := hroots (r, ver) (mem_of_lookup _ hr')
      rw [hc.2.1, ← hplace] at hp'
      have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
      subst hpp
      exact versionOf_of_agreement hl hagree
    · intro r ver baseTy c hr hty hproj
      obtain ⟨p, _, hagree⟩ := hbefore r ver hr
      exact formal_base hl hw hagree hproj hty
  -- The result's value.
  have hresult : Holds1 s (w.supply batch) info.result W info.resultTy := by
    refine holds1_of_node hs (k1.mem _ hrn) rfl ?_ (inTypeRange_of_typed hl hWt)
    refine result_content hheld (fun op _ => ?_) hran hrow' hrown
    have hr := hrow σ st info hw hf op
    exact tableGives_congr _ (fun y hy => hcon y (hr y hy)) (fun y hy => tyOf_cases hw hs hsubS (Or.inl (hr y hy)))
      (fun t _ => by unfold SValuation.holds; rw [htk]) (fun t _ => by rw [hpl])
  obtain ⟨hnew, hmapped⟩ := hvalue (w.supply batch) _ C f
    (info.returnClauses.flatMap fun p => p.1.readUses) rfl hfacts hown
  have facts : ∀ f ∈ s.facts, f ∈ (callValued σ st info).facts ∨ TypeFactHolds s (w.supply batch) f := by
    intro f hf
    exact (hnew f hf).elim (addValue_facts_typed hresult f) Or.inr
  -- The state of the reads covers the arrival.
  have hcover : CoversUnder σ s a' (w.supply batch) := by
    refine kept_covers hwb hs hg.mem hg.kept (fun fact hfact => ?_) hcb'
    have htrue : TypeFactHolds s (w.supply batch) fact → FactTrue s a' (w.supply batch) fact := by
      rintro ⟨n, hn, ⟨sv, hk⟩, hcn, hsn⟩
      exact typeFact_true hl hs a' hn hk hcn hsn
    exact (facts fact hfact).imp_right htrue
  have selected : ∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses), ∀ b, u.selection = some b →
      ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
      (∀ x, e.held ≠ .owned x) →
      Mapped s (w.supply batch) (fun b => if b then a.store else a'.store) m u.root e.held ty
        (fun _ _ => False) := by
      intro u huR at0 hsel e ty he hty hnowned
      -- The referent's parameter is a reference the call passes.
      have hkey : ∃ r, (u.root, r) ∈ info.refs := by
        have hroots : e ∈ result :: params := List.mem_of_find?_eq_some he
        have hname : e.name = u.root := by simpa using List.find?_some he
        rcases List.mem_cons.1 hroots with h | h
        · rw [h, hheld] at hnowned
          exact absurd rfl (hnowned W)
        · obtain ⟨_, h1 | h1⟩ := hargs.2.2 e h
          · obtain ⟨x, w0, _, h2, _⟩ := h1
            exact absurd h2 (hnowned w0)
          · obtain ⟨r, _, h2, _⟩ := h1
            rw [hname] at h2
            exact ⟨r, mem_of_lookup _ h2⟩
      obtain ⟨r, hrm⟩ := hkey
      rcases hmapped u.root (st.canon r) (List.mem_map.2 ⟨(u.root, r), hrm, rfl⟩) with h | ⟨h, target, F, M⟩
      · have h1 := mem_reqs.2 ⟨huR, rfl, hsel⟩
        rw [h at0] at h1
        cases h1
      · obtain ⟨e0, h1, h2, h3⟩ := F.entry
        have he0 : e = e0 := Option.some.inj (he.symm.trans h1)
        subst he0
        have hty0 : ty = target := Option.some.inj (hty.symm.trans h3)
        subst hty0
        subst h2
        exact M
  have useAgrees : ∀ h, CountHistory σ info.contract f h → ∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses),
      (u.mapped m).isSome = true ∨
        u.selection = none ∧ m.shadowed u.root = false ∧ (σ.constant u.root).isSome = true →
      u.Agrees σ m { f with history := h } (frameOf σ s (evalAll σ (w.supply batch) s) a'.entry a'.store a'.history) := by
    intro h revalidated u huR hok
    cases hsel : u.selection with
    | none =>
      refine name_agrees C Fm hargs ⟨hrname, hrty, W, hheld, hWt⟩ hheld hresult k2 k4 hsel ?_ ?_ h
      · rcases hok with h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rw [hentry]
        exact hconst
    | some at0 =>
      have hsome : (u.mapped m).isSome = true := by
        rcases hok with h | ⟨h, _⟩
        · exact h
        · rw [hsel] at h
          cases h
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨⟨s0, tag⟩, member, used⟩ := List.mem_flatMap.1 huR
      rcases hsrc s0 tag member u used with ⟨hav, _⟩ | ⟨param, free, _, count, _⟩
      case inr =>
        refine count_agrees hs count hy (selected u huR) (fun e found => ?_) a'.entry a'.store a'.history
        obtain ⟨n, value⟩ := count.contract param free
        exact revalidated.2 _ _ n found value
      have av := available_revalidated hl hav (h := h) fun e _ live => revalidated.1 _ live
      obtain ⟨e, ty, W0, he, hvalid, hty, hW0, hmatch, hbind⟩ := available_selection hsel av
      have M := selected u huR at0 hsel e ty he hty (by
        intro x hx
        rw [hx] at hmatch
        exact hmatch)
      have hW1 : captureContents ((fun b : Bool => if b then a.store else a'.store) at0) e.held = some W0 := by
        cases at0 <;> exact hW0
      obtain ⟨e', h4, h5⟩ := selection_agrees (S := fun b : Bool => if b then a.store else a'.store)
        (target := ty) hs k3 huR hsel hy hW1 (by cases at0 <;> exact hmatch) hbind M
        (fun _ h => nomatch h) a'.entry a'.store a'.history
      unfold ReadUse.Agrees
      rw [hsel, hy]
      refine ⟨e, ty, e', he, hvalid, hty, h4, ?_⟩
      cases at0 <;> exact h5
  have evidence : ReturnBatch st info a a' v (w.supply batch) params result s m :=
    ⟨C, ⟨_, hg0, foldEq⟩, k2, k3, ⟨W, hresult⟩, hown,
      fun h revalidated u hu ok => useAgrees h revalidated u hu (.inl ok)⟩
  rw [hW.facts] at facts
  refine ⟨w.supply batch, evidence, rfl, ?_, selected, hsubS, facts, hcover, fun n hn => ?_, ?_, fun n hn => ?_, ?_, ?_⟩
  · intro n _
    rw [evalAll_supply w _ _ hfresh]
  · rw [hevalSt]
  · rw [hheld]
    exact hresult.content
  · show (batch.lookup n.name).getD (w.own n.name) = w.own n.name
    rw [hfresh n hn]
    rfl
  · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs hresult a'.entry a'.store a'.history
    exact ⟨e, h1, h2.trans hheld.symm, h3.trans hrty.symm⟩
  · intro c hcm _ avoid body hbody h revalidated
    refine ⟨rfl, rfl, fun u hu => ?_⟩
    have hok := checked_reads hbody u hu
    have huR : u ∈ info.returnClauses.flatMap fun p => p.1.readUses := List.mem_flatMap.2 ⟨c, hcm, hu⟩
    exact useAgrees h revalidated u huR hok

/-- Keep the result and the physical return inputs with the selections
of the very valuation that witnesses agreement. Both legs refer to
the call boundary, before or after the actual writes. -/
theorem returned_reads {comparison : Prop} (htr : TransfersExtend) (hrow : TableReads) :
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v w : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → ReturnWith comparison σ st info v a a' params result → ReturnArgs σ st info v params →
    ResultEntry σ info result →
    CoversUnder σ (callValued σ st info) a' w → KeepsInputs st v w →
    (∀ n ∈ (callValued σ st info).nodes, n ∈ st.nodes ∨ n.name.startsWith (info.site ++ " ") = true) →
    let s := (callReadMap σ st info).1
    let m := (callReadMap σ st info).2
    let f := returnFrame σ params result a.store a'.store a'.history
    ∃ w', w' = w.supply ((info.result, some result.held) :: m.batch σ f) ∧
      KeepsInputs (callValued σ st info) w w' ∧
      (∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses), ∀ b, u.selection = some b →
        ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
        (∀ x, e.held ≠ .owned x) →
        Mapped s w' (fun b => if b then a.store else a'.store) m u.root e.held ty (fun _ _ => False)) ∧
      (∀ n ∈ st.nodes, n ∈ s.nodes) ∧
      (∀ f ∈ s.facts, f ∈ st.facts ∨ TypeFactHolds s w' f) ∧
      CoversUnder σ s a' w' ∧ KeepsInputs st w w' ∧
      contentIn (evalAll σ w' s) info.result = some result.held ∧
      (∀ n ∈ (callValued σ st info).nodes, w'.own n.name = w.own n.name) ∧
      let g := frameOf σ s (evalAll σ w' s) a'.entry a'.store a'.history
      (∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty) ∧
      ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f g info.contract c := by
  intro σ st info a a' v w params result laws well formed covered returned args res written keep names
  obtain ⟨w', _, rest⟩ := returned_batch htr hrow σ st info a a' v w params result
    laws well formed covered returned args res written keep names
  exact ⟨w', rest⟩

/-- **The reads of a call's continuation agree with the frame of its return**
(`CallReadMapAgrees`), where the transfers keep states well formed. -/
theorem callReadMapAgrees_of (htr : TransfersExtend) (hrow : TableReads) : CallReadMapAgrees := by
  intro σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep names
  obtain ⟨w', _, _, _, _, _, agrees⟩ :=
    returned_reads htr hrow σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep names
  exact ⟨w', agrees⟩

end CallReads

/-- **Piece 9b**: `CallReadMapAgrees` from piece 3's `TransfersExtend` and
what a table row's call reads. -/
theorem callReadMapAgrees_of (htr : TransfersExtend) (hrow : CallReads.TableReads) : CallReadMapAgrees :=
  CallReads.callReadMapAgrees_of htr hrow

end StateProof
end Kernel
