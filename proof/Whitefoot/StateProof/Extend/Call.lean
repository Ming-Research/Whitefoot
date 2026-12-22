import Whitefoot.StateProof.Extend.Acts

/-!
# A call's continuation keeps a state well formed: `CallExtends`

The continuation is built in three steps, and each keeps every node, fact,
join and carried form and leaves the state well formed:

- the writes of the callee's row (`callWritten_inv`), each through a passed
  reference at every target it has (`throughStep_inv`). Each version is named
  from the call's site, which names nothing in the state before the call, so
  a version's name is new or a version's already (`ThroughInv`);
- the result and the reads of the referents the clauses ask for
  (`callReadMap_inv`), each read through the value a passed reference stands
  for;
- the postconditions and the type invariants, each added only where the state
  can read it (`addMapped_wf`).
-/

namespace Kernel
namespace StateProof
namespace Extend

open ValueActs

variable {σ : StateSetting}

/-! ## What a formed call gives -/

/-- What the proof reads of `CallInfo.argumentsFormed`. -/
structure CallFormed (info : CallInfo σ) (st : State σ) : Prop where
  params : info.ctx.params.map (·.1) = info.contract.params
  distinct : info.contract.params.Nodup
  keys : (info.values.map (·.1) ++ info.refs.map (·.1)).Nodup
  count : (info.values.map (·.1) ++ info.refs.map (·.1)).length = info.contract.params.length
  args : ∀ x ty, (x, ty) ∈ info.ctx.params → ∃ v,
    (if (σ.referent ty).isSome then info.refs else info.values).lookup x = some v ∧ st.readsVal v = true
  writes : ∀ w ∈ σ.rowWrites info.callee, ∃ ref row, info.actualWrite st.canon w = some (ref, row) ∧
    (∀ p ∈ row.positions, st.isVal p = true) ∧ st.has ref = true
  site : State.madeByTransfer (info.site ++ " ") = false
  result : st.fresh info.result = true
  aliases : ∀ a ∈ st.aliases, a.1.startsWith (info.site ++ " ") = false
  nodes : ∀ n ∈ st.nodes, n.name.startsWith (info.site ++ " ") = false

theorem callFormed_of {info : CallInfo σ} {st : State σ} (h : info.formedIn st = true) : CallFormed info st := by
  unfold CallInfo.formedIn at h
  rw [Bool.and_eq_true] at h
  have h := h.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, h6⟩, _⟩, _⟩, h9⟩, _⟩, h11⟩, h12⟩, _⟩, h14⟩, h15⟩ := h
  refine ⟨beq_iff_eq.1 h1, of_decide_eq_true h2, of_decide_eq_true h3, beq_iff_eq.1 h4, ?_, ?_, ?_, h12, ?_, ?_⟩
  · intro x ty hm
    have h := List.all_eq_true.1 h6 _ hm
    have h' : ((if (σ.referent ty).isSome then info.refs else info.values).lookup x).any (fun v =>
      st.readsVal v && (st.tyOf (st.canon v)).any (σ.sameTy ty)) = true := h
    cases hl : (if (σ.referent ty).isSome then info.refs else info.values).lookup x with
    | none =>
      rw [hl] at h'
      cases h'
    | some v =>
      rw [hl] at h'
      exact ⟨v, rfl, (Bool.and_eq_true_iff.1 h').1⟩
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
            (st.versionType t.root t.path).any fun backing =>
              if t.capture == .plain then σ.sameTy backing ty
              else (σ.element ty).any fun el => (σ.element backing).any (σ.sameTy el))) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h'
      refine ⟨ref, row, rfl, List.all_eq_true.1 h'.1.2, ?_⟩
      cases ht : st.tyOf ref with
      | none =>
        have h2 := h'.2
        rw [ht] at h2
        cases h2
      | some ty => exact has_of_tyOf ht
  · cases hb : State.madeByTransfer (info.site ++ " ") with
    | false => rfl
    | true =>
      rw [hb] at h11
      cases h11
  · intro a ha
    have h := List.all_eq_true.1 h14 a ha
    rw [Bool.not_eq_true'] at h
    exact h
  · intro n hn
    have h := List.all_eq_true.1 h15 n hn
    rw [Bool.not_eq_true'] at h
    exact h

/-! ## A passed reference stands for a value -/

theorem lookup_of_mem {β : Type} : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup → ∀ {x : String} {b : β},
    (x, b) ∈ l → l.lookup x = some b
  | [], _, _, _, h => by cases h
  | (y, c) :: l, hd, x, b, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with h | h
    · cases h
      rw [beq_self_eq_true]
    · have hne : (x == y) = false := beq_eq_false_iff_ne.2 fun he => hd.1 (List.mem_map.2 ⟨(x, b), h, he⟩)
      rw [hne]
      exact lookup_of_mem hd.2 h

/-- A list without repeats inside one no longer than it has every element of
that one. -/
theorem nodup_full : ∀ (l l' : List String), l.Nodup → (∀ x ∈ l, x ∈ l') → l'.length ≤ l.length →
    ∀ x ∈ l', x ∈ l
  | [], l', _, _, hlen, x, hx => by
    cases l' with
    | nil => cases hx
    | cons a t =>
      rw [List.length_cons] at hlen
      exact absurd hlen (Nat.not_succ_le_zero _)
  | a :: l, l', hd, hs, hlen, x, hx => by
    rw [List.nodup_cons] at hd
    by_cases hxa : x = a
    · rw [hxa]
      exact List.mem_cons_self
    · have ha := hs a List.mem_cons_self
      have he := List.length_erase_of_mem ha
      refine List.mem_cons_of_mem _ (nodup_full l (l'.erase a) hd.2 (fun y hy => ?_) ?_ x ?_)
      · exact (List.mem_erase_of_ne fun h => hd.1 (by rw [← h]; exact hy)).2 (hs y (List.mem_cons_of_mem _ hy))
      · rw [List.length_cons] at hlen
        omega
      · exact (List.mem_erase_of_ne hxa).2 hx

/-- Each passed reference is a parameter's, since the arguments are as many
as the parameters, so formation has checked it. -/
theorem ref_readsVal {info : CallInfo σ} {st : State σ} (hf : CallFormed info st) :
    ∀ p r, (p, r) ∈ info.refs → st.readsVal r = true := by
  intro p r hm
  have hk : p ∈ info.refs.map (·.1) := List.mem_map.2 ⟨(p, r), hm, rfl⟩
  have hin : ∀ x ∈ info.contract.params, x ∈ info.values.map (·.1) ++ info.refs.map (·.1) := by
    intro x hx
    rw [← hf.params] at hx
    obtain ⟨⟨y, ty⟩, hy, he⟩ := List.mem_map.1 hx
    have he' : y = x := he
    subst he'
    obtain ⟨v, hl, _⟩ := hf.args y ty hy
    split at hl
    · exact List.mem_append_right _ (List.mem_map.2 ⟨(y, v), mem_of_lookup _ hl, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨(y, v), mem_of_lookup _ hl, rfl⟩)
  have hp := nodup_full _ _ hf.distinct hin (Nat.le_of_eq hf.count) p (List.mem_append_right _ hk)
  rw [← hf.params] at hp
  obtain ⟨⟨q, ty⟩, hq, he⟩ := List.mem_map.1 hp
  have he' : q = p := he
  subst he'
  obtain ⟨v, hl, hv⟩ := hf.args q ty hq
  obtain ⟨_, hrefs, hapart⟩ := List.nodup_append.1 hf.keys
  split at hl
  · rw [lookup_of_mem hrefs hm] at hl
    rw [Option.some.inj hl]
    exact hv
  · exact absurd rfl (hapart q (List.mem_map.2 ⟨(q, v), mem_of_lookup _ hl, rfl⟩) q hk)

/-! ## The names a call makes -/

/-- The text begins with the call's site and a space. -/
def OfSite (site : String) (l : List Char) : Prop := ∃ s, l = (site ++ " ").toList ++ s

theorem OfSite.append {site : String} {x : String} (h : OfSite site x.toList) (y : String) :
    OfSite site (x ++ y).toList := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s ++ y.toList, by rw [String.toList_append, hs, List.append_assoc]⟩

theorem ofSite_space (site : String) : OfSite site (site ++ " ").toList := ⟨[], (List.append_nil _).symm⟩

theorem ofSite_write (site : String) (i : Nat) : OfSite site (site ++ " write " ++ toString i).toList := by
  refine OfSite.append ⟨"write ".toList, ?_⟩ _
  rw [String.toList_append, String.toList_append, List.append_assoc,
    show " write ".toList = " ".toList ++ "write ".toList by decide]

theorem ofSite_plain {site : String} (hs : State.madeByTransfer (site ++ " ") = false) {l : List Char}
    (h : OfSite site l) : Plain l := by
  obtain ⟨s, hs'⟩ := h
  rw [hs']
  refine Plain.append ⟨?_, fun hp => ?_⟩ s
  · rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  · have h1 := not_v_of_made hs
    have h2 : (site ++ " ").startsWith "v " = true := by
      rw [String.startsWith_string_iff, show "v ".toList = ['v', ' '] by decide]
      exact hp
    rw [h1] at h2
    cases h2

theorem ofSite_version (hl : StateLaws σ) {st : State σ} {info : CallInfo σ} (hf : CallFormed info st) {x : String}
    (h : OfSite info.site x.toList) : VersionName st x := by
  have hp := ofSite_plain hf.site h
  have hs : x.startsWith (info.site ++ " ") = true := by
    rw [String.startsWith_string_iff]
    obtain ⟨s, hs⟩ := h
    exact ⟨s, hs.symm⟩
  refine ⟨?_, ?_, noConst_of_space hl hp.1, not_v_of_plain hp⟩
  · rw [has_false_iff]
    intro n hn he
    have h1 := hf.nodes n hn
    rw [he, hs] at h1
    cases h1
  · cases ha : st.aliases.lookup x with
    | none => rfl
    | some b =>
      have h1 := hf.aliases _ (mem_of_lookup _ ha)
      have h2 : x.startsWith (info.site ++ " ") = false := h1
      rw [hs] at h2
      cases h2

/-! ## The writes -/

theorem ThroughInv.start {st : State σ} (w : WF st) : ThroughInv st st := ⟨Rooted.refl st, w, fun _ h => Or.inl h⟩

/-- One write of the call, whatever writes of the same call came before. -/
theorem writeThrough_inv {st s : State σ} (h : ThroughInv st s) {ref : String} {targets : List RefTarget}
    {place : SPath} {wk : WriteKind} {ver : String} {region : Option RowRegion}
    (ht : ∀ t ∈ targets, TargetOk s t)
    (hn : ∀ i, VersionName st (State.writtenVersion ver i) ∧ VersionName st (ver ++ "?" ++ toString i))
    (href : st.has (st.canon ref) = true) (hw : WriteReads st place wk)
    (hrow : ∀ row, region = some row → ∀ p ∈ row.positions, st.has p = true) :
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
  refine foldl_inv (ThroughInv st) _ (fun s a ha h => ?_) st (ThroughInv.start w)
  obtain ⟨⟨r, row⟩, i⟩ := a
  have hm : (r, row) ∈ callWrites σ info st.canon := mem_of_mem_zipIdx ha
  unfold callWrites at hm
  obtain ⟨wr, hwr, hact⟩ := List.mem_filterMap.1 hm
  obtain ⟨ref, row', he, hpos, href⟩ := hf.writes wr hwr
  rw [hact] at he
  cases he
  have hposh : ∀ p ∈ row.positions, st.has p = true := fun p hp => has_of_isVal (hpos p hp)
  have hname : OfSite info.site (info.writeName i).toList := ofSite_write info.site i
  dsimp only
  refine writeThrough_inv h (targetsOf_ok h.wf _ _) (fun j => ⟨?_, ?_⟩) ?_ ⟨fun p hp => ?_, fun x hx => by cases hx⟩
    fun row2 hrow2 => ?_
  · exact ofSite_version hl hf ((hname.append "#").append (toString j))
  · exact ofSite_version hl hf ((hname.append "?").append (toString j))
  · rw [w.canon href]
    exact href
  · rw [subscripts_append] at hp
    refine hposh p ?_
    unfold RowRegion.positions
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hp
  · split at hrow2
    · cases hrow2
    · rw [← Option.some.inj hrow2]
      exact hposh

/-! ## The result and the reads of the referents -/

theorem callReadMap_inv (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : CallFormed info st) : AddsWF st (callReadMap σ st info).1 := by
  have h1 := callWritten_inv hl w hf
  unfold callReadMap
  dsimp only
  generalize callWritten σ st info = T at h1 ⊢
  have hn := fresh_name hf.result
  have h2 := addValue_wf h1.wf (name := info.result) (sv := .own) (ty := info.resultTy) fun _ =>
    ⟨by rw [h1.rooted.aliases]; exact hn.free, hn.noConst, fun y hy => (by cases hy), rfl, readNamed_of_not_v hn.notRead⟩
  generalize T.addValue info.result .own info.resultTy = U at h2 ⊢
  have hU : NodesKept st U := (h1.rooted.adds.trans h2.1.adds).kept
  refine (fun h => (⟨(h1.rooted.adds.trans h2.1.adds).trans h.quiet.adds, h.wf⟩ : AddsWF st _))
    (foldl_inv (MapInv U) info.refs (fun acc a ha h => ?_) _ (MapInv.start h2.2 rfl))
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
      · exact ofSite_plain hf.site (((ofSite_space info.site).append p).append "^ at the exit")
      · intro e he
        obtain ⟨ov, _, hov⟩ := Option.map_eq_some_iff.1 he
        rw [← hov]
        exact ofSite_plain hf.site (((ofSite_space info.site).append p).append "^ at entry")
    · exact mapAlternatives_inv hl h p (hs.has hr) st.rootVer

/-! ## The statement -/

theorem callContinuation_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : AddsWF st (callContinuation σ st info) := by
  have h := callReadMap_inv hl w (callFormed_of hf)
  unfold callContinuation
  generalize callReadMap σ st info = r at h ⊢
  obtain ⟨T, m⟩ := r
  dsimp only at h ⊢
  have h1 := factsWF_foldl h.2 info.contract.ensures.zipIdx
    (g := fun (st : State σ) ((e, k) : Ensures × Nat) =>
      let (body, tag) := e.atResult info.contract.result
      st.addMapped s!"{info.site} postcondition {k}" body m .call (tag.map fun v => (info.result, v)))
    fun s _ ws a _ => addMapped_wf ws _ _ _ _ _ (Or.inr rfl)
  refine (h.trans h1.quiet.addsWF).trans (factsWF_foldl h1.2 _ fun s _ ws a _ => ?_).quiet.addsWF
  obtain ⟨⟨x, binder, c⟩, k⟩ := a
  dsimp only
  split
  · exact addMapped_wf ws _ _ _ _ none (Or.inl rfl)
  · exact ⟨Facts.refl s, ws⟩

end Extend
end StateProof

open StateProof StateProof.Extend

theorem callExtends : CallExtends := by
  intro σ hl st info hw hf
  have h := callContinuation_wf hl (wellFormed_iff.1 hw) hf
  exact ⟨h.1.extends, h.2.wellFormed⟩

end Kernel
