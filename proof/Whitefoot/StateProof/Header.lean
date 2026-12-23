import Whitefoot.StateProof.Extend.ValuesFor

/-!
# Piece 8 of part L8's proofs: a loop's header (#901)

This file holds lemmas of the header's overlay, by which a header version
takes the places a loop changes from the header's own value [STATE-5]: an
overlay of a content on itself gives it back, and a pattern naming the whole
root gives the own value. It then proves that a loop's header covers every
iteration (`headerCoversEveryIteration_of`) from the statements of its parts:
the header extends the entering state (`HeaderExtends`), its versions agree
with the arrival (`HeaderIterationsKept`), so do its summaries
(`HeaderSummariesAgree`), and its counted binder and its invariants keep it
covering (`HeaderBinderCovered`, proved in `Header/Binder.lean`, and
`HeaderInvariantsCovered`, proved in `Header/Invariants.lean`).
`research/investigations/spec-redesign/LEAN-L8.md`, "Piece 8 split (item
901)", gives each part its file and what it can read.
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## A header version over the content it overlays

A header version's content is the entering content with the places the loop
may change taken from the header's own value [STATE-5]. Where the own value is
the entering content itself, the overlay gives that content back: the base
case of a changed root. -/

/-- Setting a part to what it holds leaves the parts as they are. -/
theorem set?_get? : ∀ (ps : Parts) (i : Nat) (x : Option Owned),
    ps.get? i = some x → ps.set? i x = some ps
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, x, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    subst h
    rfl
  | .full _ _, 0, x, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    subst h
    rfl
  | .vacant r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_get? r i x h]
  | .full _ r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_get? r i x h]

/-- There is no part to set where there is no part to read. -/
theorem set?_none_of_get? : ∀ (ps : Parts) (i : Nat) (x : Option Owned),
    ps.get? i = none → ps.set? i x = none
  | .nil, _, _, _ => rfl
  | .vacant _, 0, _, h => by simp [Parts.get?] at h
  | .full _ _, 0, _, h => by simp [Parts.get?] at h
  | .vacant r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_none_of_get? r i x h]
  | .full _ r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_none_of_get? r i x h]

/-- Emptying a part that holds no value changes nothing, and so does
emptying a part a value does not have. -/
theorem setAt_vacant_self (o : Owned) (i : Nat) (h : o.at? [i] = none) :
    (o.setAt [i] none).getD o = o := by
  cases o
  case agg hp tg ps =>
    cases hg : ps.get? i with
    | none => simp [Owned.setAt, set?_none_of_get? ps i none hg]
    | some c =>
      cases c with
      | none => simp [Owned.setAt, set?_get? ps i none hg]
      | some w => simp [Owned.at?, hg] at h
  case keyed s =>
    have vacant : s.get i = none := by
      cases hg : s.get i with
      | none => rfl
      | some w => simp [Owned.at?, hg] at h
    show (s.set? i none).getD (.keyed s) = .keyed s
    rw [← vacant, Sparse.set_get]
    rfl
  all_goals simp [Owned.setAt]

theorem overlayWith_self (k : Owned → Owned → Owned) (hk : ∀ a, k a a = a) :
    ∀ ps : Parts, Parts.overlayWith k ps ps = ps
  | .nil => rfl
  | .vacant r => by simp [Parts.overlayWith, overlayWith_self k hk r]
  | .full a r => by simp [Parts.overlayWith, hk, overlayWith_self k hk r]

theorem overlayPart_self (o : Owned) (i : Nat) (k : Owned → Owned → Owned)
    (hk : ∀ a, k a a = a) : overlayPart o o i k = o := by
  unfold overlayPart
  cases ha : o.at? [i] with
  | none => exact setAt_vacant_self o i ha
  | some a =>
    dsimp only
    rw [hk, Owned.setAt_of_at? [] o i a ha]
    rfl

theorem withSlotsOf_self (o : Owned) (pre : Path) : withSlotsOf o o pre = o := by
  unfold withSlotsOf
  cases o.at? pre with
  | none => rfl
  | some c => cases c <;> first | rfl | simp

theorem withPartOf_self (o : Owned) (i : Nat) (q : Path) : withPartOf o o (i :: q) = o := by
  unfold withPartOf
  cases hp : o.at? (i :: q) with
  | none => rfl
  | some c =>
    dsimp only
    rw [Owned.setAt_of_at? q o i c hp]
    rfl

theorem overlayWord_self (o : Owned) (ty : σ.Ty) (m : String) : overlayWord σ o o ty m = o := by
  unfold overlayWord
  split
  · rw [withSlotsOf_self, withPartOf_self]
  · rfl

theorem overlayAt_self {word : Option String} : ∀ (pat : SPath) (projected : Bool) (o : Owned) (ty : σ.Ty),
    overlayAt σ word projected o o ty pat = o
  | [], _, o, ty => by
    cases word with
    | none => simp [overlayAt]
    | some m =>
      rw [overlayAt]
      exact overlayWord_self o ty m
  | .field f :: rest, _, o, ty => by
    rw [overlayAt]
    cases hf : σ.field ty f with
    | none => rfl
    | some p =>
      obtain ⟨i, ty'⟩ := p
      exact overlayPart_self o i (fun a b => overlayAt σ word false a b ty' rest)
        (fun a => overlayAt_self rest false a ty')
  | .payload vn f :: rest, _, o, ty => by
    rw [overlayAt]
    cases hf : σ.payloadField ty vn f with
    | none => rfl
    | some p =>
      obtain ⟨i, ty'⟩ := p
      exact overlayPart_self o i (fun a b => overlayAt σ word false a b ty' rest)
        (fun a => overlayAt_self rest false a ty')
  | .index x :: rest, projected, o, ty => by
    rw [overlayAt]
    dsimp only
    generalize hpre : (if projected = true then [] else σ.slotsPath ty) = pre
    cases he : σ.element ty with
    | none => rfl
    | some ty' =>
      cases hp : o.at? pre with
      | none => rfl
      | some c =>
        cases c
        case agg hb tg ps =>
          dsimp only
          rw [overlayWith_self (fun a b => overlayAt σ word false a b ty' rest)
            (fun a => overlayAt_self rest false a ty') ps]
          split
          · rename_i hempty
            have hnil : pre = [] := List.isEmpty_iff.mp hempty
            subst hnil
            simp only [Owned.at?, Option.some.injEq] at hp
            exact hp.symm
          · rename_i hne
            have hq : pre ≠ [] := by
              intro hnil
              subst hnil
              exact hne rfl
            obtain ⟨j, tail, hcons⟩ := List.exists_cons_of_ne_nil hq
            subst hcons
            rw [Owned.setAt_of_at? tail o j _ hp]
            rfl
        all_goals rfl

/-- The overlay of a content on itself is that content. -/
theorem headerOverlay_self (projected : Bool) (o : Owned) (ty : σ.Ty) (pats : List ChangedPlace) :
    headerOverlay σ projected o o ty pats = o := by
  unfold headerOverlay
  induction pats with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, overlayAt_self, ih]

/-- A pattern naming the whole root makes the overlay the later content: a
loop that writes the root whole may give it any content. -/
theorem headerOverlay_of_nil_mem (projected : Bool) (o x : Owned) (ty : σ.Ty) (pats : List ChangedPlace)
    (hmem : { path := [] } ∈ pats) : headerOverlay σ projected o x ty pats = x := by
  unfold headerOverlay
  induction pats generalizing o with
  | nil => cases hmem
  | cons p ps ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with hp | hp
    · subst hp
      have h0 : overlayAt σ none projected o x ty [] = x := by simp [overlayAt]
      change List.foldl _ (overlayAt σ none projected o x ty []) ps = x
      rw [h0]
      have hself := headerOverlay_self (σ := σ) projected x ty ps
      unfold headerOverlay at hself
      exact hself
    · exact ih (overlayAt σ p.word projected o x ty p.path) hp

/-! ## What the header keeps of the entering state

The header records no join and carries no form of its own. -/

section Keeps

open Extend

/-- What a node, a value and a new version of a root the loop writes or
summarizes keep of a state, the header's versions and summaries keep. -/
theorem headerSummaries_inv (P : State σ → Prop) {entering : State σ} {h : HeaderInfo}
    (hnode : ∀ st name k ty, P st → P (st.addNode name k ty))
    (hvalue : ∀ st name sv ty, P st → P (st.addValue name sv ty))
    (hroot : ∀ st r ver, r ∈ h.overlayRoots ∨ h.summaries.any (·.1 == r) = true → P st → P (st.setRoot r ver))
    (h0 : P entering) : P (headerSummaries entering h) := by
  have hnodes : ∀ (l : List String) (k : NodeKind) (ty : σ.Ty) (st : State σ), P st →
      P (l.foldl (fun s key => s.addNode key k ty) st) := fun l k ty st h1 =>
    foldl_inv P l (fun s key _ hs => hnode s key k ty hs) st h1
  have hbases : P (headerBases entering h) := by
    unfold headerBases
    dsimp only
    refine foldl_inv P _ ?_ _ (hnodes _ _ _ _ (foldl_inv P _ ?_ _ h0))
    · intro st x _ hst
      obtain ⟨r, ts⟩ := x
      dsimp only
      generalize h.selectorNames entering r ts = q
      obtain ⟨positions, parents⟩ := q
      dsimp only
      split
      · exact hnodes _ _ _ _ hst
      · exact hnodes _ _ _ _ (hnodes _ _ _ _ hst)
    · intro st r hr hst
      split
      · split
        · exact hroot _ _ _ (Or.inl hr) (hnode _ _ _ _ hst)
        · exact hst
      · exact hst
  unfold headerSummaries
  dsimp only
  refine foldl_inv P _ ?_ _ hbases
  intro st x hx hst
  obtain ⟨r, ts⟩ := x
  dsimp only
  split
  · exact hroot _ _ _ (Or.inr (List.any_eq_true.2 ⟨(r, ts), hx, beq_self_eq_true r⟩))
      (hnode _ _ _ _ (hvalue _ _ _ _ (hnodes _ _ _ _ hst)))
  · exact hst

/-- A part of a state that a node, a fact and a root's version leave as it is,
the header's versions and summaries leave as it is. -/
theorem headerSummaries_keeps {β : Type} (P : State σ → β)
    (hnode : ∀ st name k ty, P (st.addNode name k ty) = P st)
    (hfact : ∀ st id c s src, P (st.addFact id c s src) = P st)
    (hroot : ∀ st r ver, P (st.setRoot r ver) = P st) (entering : State σ) (h : HeaderInfo) :
    P (headerSummaries entering h) = P entering := by
  have hvalue : ∀ (st : State σ) name v ty, P (st.addValue name v ty) = P st := by
    intro st name v ty
    simp only [State.addValue, State.addTypeFacts]
    split
    · rfl
    · rw [foldl_preserves P, hnode]
      intro st' a
      obtain ⟨s, i⟩ := a
      exact hfact _ _ _ _ _
  exact headerSummaries_inv (fun s => P s = P entering) (fun st name k ty h1 => (hnode st name k ty).trans h1)
    (fun st name v ty h1 => (hvalue st name v ty).trans h1) (fun st r ver _ h1 => (hroot st r ver).trans h1) rfl

theorem headerSummaries_joins (entering : State σ) (h : HeaderInfo) :
    (headerSummaries entering h).joins = entering.joins :=
  headerSummaries_keeps State.joins addNode_joins addFact_joins setRoot_joins entering h

theorem headerSummaries_carried (entering : State σ) (h : HeaderInfo) :
    (headerSummaries entering h).carried = entering.carried :=
  headerSummaries_keeps State.carried addNode_carried
    (fun st id c s src => (addFact_facts st id c s src none).carried) (fun _ _ _ => rfl) entering h

theorem addValue_carried (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    (st.addValue name v ty).carried = st.carried := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves State.carried, addNode_carried]
    intro st' a
    obtain ⟨s, i⟩ := a
    exact (addFact_facts _ _ _ _ _ _).carried

theorem addMapped_carried (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : (st.addMapped id s m src route).carried = st.carried := by
  unfold State.addMapped
  split
  · unfold State.addRead
    split
    · exact (addFact_facts _ _ _ _ _ _).carried
    · rfl
  · rfl

theorem headerValues_carried (hl : StateLaws σ) (derives : State σ → Obligation → Bool) (entering : State σ)
    (h : HeaderInfo) (w : WF (headerSummaries entering h)) :
    (headerValues σ derives entering h).carried = entering.carried := by
  rw [← headerSummaries_carried entering h]
  unfold headerValues
  dsimp only
  generalize headerSummaries entering h = st at w ⊢
  split
  · next b _ =>
    have hq := (valuesFor_inv hl w [b.lower, b.upper] (fun _ => none) (some [])).quiet.carried
    generalize st.valuesFor [b.lower, b.upper] (fun _ => none) (some []) = q at hq ⊢
    obtain ⟨t, m⟩ := q
    dsimp only at hq ⊢
    have hf : ∀ (s : State σ) id c body src, (s.addFact id c body src).carried = s.carried :=
      fun s id c body src => (addFact_facts s id c body src none).carried
    split
    · split
      · next lo hi _ _ _ ty _ =>
        have hb : ∀ names, ({ ((t.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot
            b.root b.ver with names := names } : State σ).carried = st.carried := by
          intro names
          show ((t.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).carried = st.carried
          rw [addNode_carried, addValue_carried]
          exact hq
        split
        · rw [hf, hf]
          exact hb _
        · rw [hf]
          exact hb _
      · exact hq
    · exact hq
  · rfl

theorem header_carried (hl : StateLaws σ) (derives : State σ → Obligation → Bool) (entering : State σ)
    (h : HeaderInfo) (w : WF (headerSummaries entering h)) (w' : WF (headerValues σ derives entering h)) :
    (header σ derives entering h).carried = entering.carried := by
  rw [← headerValues_carried hl derives entering h w]
  unfold header
  dsimp only
  generalize headerValues σ derives entering h = st at w' ⊢
  split
  · generalize h.invariants.map HeaderInvariant.stated = ss
    have hq := (valuesFor_inv hl w' (ss.flatMap Stated.names).eraseDups (fun _ => none)
      (some (ss.flatMap Stated.readUses))).quiet.carried
    generalize st.valuesFor (ss.flatMap Stated.names).eraseDups (fun _ => none)
      (some (ss.flatMap Stated.readUses)) = q at hq ⊢
    obtain ⟨t, m⟩ := q
    dsimp only at hq ⊢
    refine (foldl_preserves State.carried ?_ _ _).trans hq
    intro s x
    obtain ⟨c, i⟩ := x
    exact addMapped_carried _ _ _ _ _ _
  · rfl

end Keeps

/-! ## What every arrival keeps of the first

Each arrival at the header keeps the places, the entry store, the constants,
the entering state's values and the inputs of the joins it names from the
arrival on entering the loop, which the entering state covers. -/

theorem constantsKept_trans {τ : RelSetting} {s t u : Store} (h1 : ConstantsKept τ s t)
    (h2 : ConstantsKept τ t u) : ConstantsKept τ s u :=
  fun x ty k hk => (h1 x ty k hk).trans (h2 x ty k hk)

theorem headerArrival_first {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) :
    ∃ a0 v0, CoversUnder σ entering a0 v0 ∧ CarriedHold σ entering v0 a0.entry a0.store a0.history ∧
      KeepsInputs entering v0 v ∧ a.place = a0.place ∧ a.entry = a0.entry ∧
      ConstantsKept σ.toRelSetting a0.store a.store ∧ TookKept entering a0 a := by
  induction ha with
  | base a v hc hf _ _ _ _ _ _ =>
    exact ⟨a, v, hc, hf, fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | next previous prev a st u v _ _ _ hk hun _ _ ht _ _ _ _ ih =>
    obtain ⟨a0, v0, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    exact ⟨a0, v0, h1, h2, fun n hn => (h3 n hn).trans (hk n hn), hun.1.trans h4, hun.2.1.trans h5,
      constantsKept_trans h6 hun.2.2.1, fun j hj => (ht j hj).trans (h7 j hj)⟩

theorem headerArrival_folds {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) : StoresFold a := by
  cases ha <;> assumption

theorem headerArrival_covers {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) :
    CoversUnder σ input a v := by
  cases ha <;> assumption

/-! ## Facts and joins of the entering state in the header -/

/-- A condition holds under two valuations alike where they give each join it
names one input. -/
theorem holds_of_took {v w : SValuation} (c : Cond) (h : ∀ t ∈ c, w.took t.join = v.took t.join) :
    w.holds c = v.holds c := by
  unfold SValuation.holds
  apply listAll_congr c
  intro t ht
  show (w.took t.join == some t.input) = (v.took t.join == some t.input)
  rw [h t ht]

theorem condNamesJoin_of_mem {c : Cond} {j : String} (hc : condNamesJoin c j = false) : ∀ t ∈ c, t.join ≠ j := by
  intro t ht he
  have h := List.any_eq_false.1 hc t ht
  simp [he] at h

/-- A state names each join a fact's condition names. -/
theorem namesJoin_of_fact {st : State σ} {f : Fact} (hf : f ∈ st.facts) :
    ∀ t ∈ f.cond, st.namesJoin t.join = true := by
  intro t ht
  cases hn : st.namesJoin t.join with
  | true => rfl
  | false => exact absurd rfl (condNamesJoin_of_mem ((namesJoin_parts hn).2.1 f hf) t ht)

/-- A state names each join it records and each its condition names. -/
theorem namesJoin_of_join {st : State σ} {e : Cond × String × List Nat} (he : e ∈ st.joins) :
    st.namesJoin e.2.1 = true ∧ ∀ t ∈ e.1, st.namesJoin t.join = true := by
  refine ⟨?_, fun t ht => ?_⟩
  · cases hn : st.namesJoin e.2.1 with
    | true => rfl
    | false =>
      have h := ((namesJoin_parts hn).1 e he).1
      simp at h
  · cases hn : st.namesJoin t.join with
    | true => rfl
    | false => exact absurd rfl (condNamesJoin_of_mem ((namesJoin_parts hn).1 e he).2 t ht)

/-- What a fact that holds in a state states holds in a larger one: the
converse of `factsHold_of_extends`, for one fact. -/
theorem fact_of_sub {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {v : SValuation} {entry now : Store} {history : σ.History}
    (h : FactsHold σ st v entry now history) {fact : Fact} (hm : fact ∈ st.facts)
    (hc : v.holds fact.cond = true) :
    (fact.Selected (frameOf σ st' (evalAll σ v st') entry now history) →
      Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') entry now history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
      (contentIn (evalAll σ v st') x).isSome = true) := by
  obtain ⟨h1, h2⟩ := h fact hm hc
  have hfs := (wf_parts hw).2.2.2 fact hm
  refine ⟨fun hsel => (holds_sub v hw hw' hsub entry now history fact.stated hfs.1 hfs.2).1 (h1 ?_),
    fun hty x hx hval => ?_⟩
  · have hr : st.routeReads fact.route = true := by
      simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
      exact (hw.2.1.2 fact hm).1
    unfold Fact.Selected at hsel ⊢
    cases he : fact.route with
    | none => trivial
    | some p =>
      obtain ⟨x, tag⟩ := p
      rw [he] at hsel hr
      simp only [State.routeReads, Bool.and_eq_true] at hr
      exact (holds_sub v hw hw' hsub entry now history (routeTest x tag) hr.2 rfl).2 hsel
  · rcases fact_name_cases hw' hfs.1 x hx with hh | hh
    · obtain ⟨n, hn, rfl⟩ := node_of_has hh
      have hv : st.isVal n.name = true := by
        unfold State.isVal at hval ⊢
        rw [node?_of_mem (wf_parts hw').1 (hsub n hn)] at hval
        rw [node?_of_mem (wf_parts hw).1 hn]
        exact hval
      rw [content_sub v hw hw' hsub n hn]
      exact h2 hty n.name hx hv
    · rw [has_of_isVal hval] at hh
      cases hh

/-! ## A summary under a larger valuation -/

/-- `summaryAgreement` reads of a valuation its places, the joins' inputs, the
contents of the entering state and of the header's versions and summaries,
and the summaries' own values. -/
theorem summaryAgreement_of_values {entering : State σ} {h : HeaderInfo} {w w' : SValuation} (a : ArrivalAt σ)
    (ht : w'.took = w.took) (hp : w'.place = w.place) (hk : KeepsHeaderValues σ entering h w w')
    (hin : ∀ r ts, (r, ts) ∈ h.summaries → (headerSummaries entering h).has (h.summaryName r) = true) :
    summaryAgreement σ entering h w' a = summaryAgreement σ entering h w a := by
  obtain ⟨he, hs, ho⟩ := hk
  have hh : w'.holds = w.holds := by
    funext c
    exact holds_of_took c fun t _ => by rw [ht]
  have hsel : RefTarget.selected w' = RefTarget.selected w := by
    funext memo t
    simp only [RefTarget.selected, hh]
  have hgroups : ∀ ts memo, entering.summaryGroups ts (some (w', memo)) =
      entering.summaryGroups ts (some (w, memo)) := by
    intro ts memo
    simp only [State.summaryGroups, Option.all, hh, hsel]
  have henabled : ∀ r ts key, h.enabled entering w' r ts key = h.enabled entering w r ts key := by
    intro r ts key
    simp only [HeaderInfo.enabled, State.summaryTargets, he, hgroups]
  have hplace : ∀ root path, placeAtPath σ (headerSummaries entering h) w' root path =
      placeAtPath σ (headerSummaries entering h) w root path := by
    intro root path
    simp only [placeAtPath, rangeAddress, hp, hs]
  have htarget : ∀ s t g ty, targetAt σ (headerSummaries entering h) w' s t g ty =
      targetAt σ (headerSummaries entering h) w s t g ty := by
    intro s t g ty
    simp only [targetAt, hp, hs]
  have hrange : ∀ t saved, summaryRange σ (headerSummaries entering h) w' a t saved =
      summaryRange σ (headerSummaries entering h) w a t saved := by
    intro t saved
    simp only [summaryRange, hplace, hp, hs]
  unfold summaryAgreement
  dsimp only
  apply listAll_congr
  intro x hx
  obtain ⟨r, ts⟩ := x
  have hown := ho _ (hin r ts hx)
  have hnode : ∀ memo tyOf t ty, nodeContent σ w' memo tyOf ⟨h.summaryName r, .val (.ref [t]), ty⟩ =
      nodeContent σ w memo tyOf ⟨h.summaryName r, .val (.ref [t]), ty⟩ := by
    intro memo tyOf t ty
    simp only [nodeContent, hsel, hown, hp]
  simp only [hs, hsel, henabled, htarget, hrange, hnode]

/-- A valuation that keeps the header's versions and summaries keeps what the
summaries deliver. -/
theorem summaryFrom_of_values {entering input : State σ} {h : HeaderInfo} {v w w' : SValuation} {a : ArrivalAt σ}
    (ht : w'.took = w.took) (hp : w'.place = w.place) (hk : KeepsHeaderValues σ entering h w w')
    (hin : ∀ r ts, (r, ts) ∈ h.summaries → ∀ key ∈ h.summaryName r :: h.summaryInputNames entering r ts,
      (headerSummaries entering h).has key = true)
    (hf : SummaryFrom σ entering input h v w a) : SummaryFrom σ entering input h v w' a := by
  refine ⟨?_, fun r ts hm key hkey => ?_⟩
  · show summaryAgreement σ entering h w' a = true
    rw [summaryAgreement_of_values a ht hp hk fun r ts hm => hin r ts hm _ List.mem_cons_self]
    exact hf.1
  · exact (hk.2.2 key (hin r ts hm key (List.mem_cons_of_mem _ hkey))).trans (hf.2 r ts hm key hkey)

/-! ## The names of the overlaid roots' versions -/

/-- The step of `headerBases` that gives a written root its version. -/
def versionStep (st0 : State σ) (h : HeaderInfo) (st : State σ) (r : String) : State σ :=
  match st.rootVer r with
  | some ev =>
    match st.tyOf ev with
    | some ty =>
      let hv := h.name ++ " " ++ r
      let pats := (h.writes.filter (·.1 == r)).map (·.2)
      (st.addNode hv (.ver (.header ev pats (st0.projectionOf r).isSome)) ty).setRoot r hv
    | none => st
  | none => st

theorem versionStep_keeps (st0 : State σ) (h : HeaderInfo) (st : State σ) (r y : String) (hy : st.has y = true) :
    (versionStep st0 h st r).has y = true := by
  unfold versionStep
  split
  · split
    · exact (Extend.addNode_kept st _ _ _).has hy
    · exact hy
  · exact hy

/-- A root of a list, each of whose version is a node, has the header's
version once the versions are given. -/
theorem versionSteps_have (st0 : State σ) (h : HeaderInfo) : ∀ (l : List String) (st : State σ),
    (∀ r ver, st.rootVer r = some ver → st.has ver = true) → ∀ r ∈ l, (st.rootVer r).isSome = true →
      (l.foldl (versionStep st0 h) st).has (h.name ++ " " ++ r) = true
  | [], _, _, _, hr, _ => nomatch hr
  | x :: l, st, hst, r, hr, hs => by
    have keep : ∀ (l : List String) (s : State σ) (y : String), s.has y = true →
        (l.foldl (versionStep st0 h) s).has y = true := fun l s y hy =>
      Extend.foldl_inv (fun s : State σ => s.has y = true) l (fun s r _ hs => versionStep_keeps st0 h s r y hs) s hy
    rw [List.foldl_cons]
    cases hx : st.rootVer x with
    | none =>
      have he : versionStep st0 h st x = st := by
        unfold versionStep
        rw [hx]
      rw [he]
      rcases List.mem_cons.1 hr with hr | hr
      · rw [hr, hx] at hs
        cases hs
      · exact versionSteps_have st0 h l st hst r hr hs
    | some ev =>
      obtain ⟨ty, hty⟩ := tyOf_of_has (hst x ev hx)
      have he : versionStep st0 h st x =
          (st.addNode (h.name ++ " " ++ x) (.ver (.header ev ((h.writes.filter (·.1 == x)).map (·.2))
            (st0.projectionOf x).isSome)) ty).setRoot x (h.name ++ " " ++ x) := by
        unfold versionStep
        rw [hx]
        dsimp only
        rw [hty]
      have hnew : (versionStep st0 h st x).has (h.name ++ " " ++ x) = true := by
        rw [he]
        exact Extend.addNode_has st _ _ ty
      by_cases hrx : r = x
      · rw [hrx]
        exact keep l _ _ hnew
      · have hr' := (List.mem_cons.1 hr).resolve_left hrx
        have hver : ∀ y, y ≠ x → (versionStep st0 h st x).rootVer y = st.rootVer y := by
          intro y hy
          rw [he, setRoot_rootVer_ne _ _ hy, addNode_rootVer]
        refine versionSteps_have st0 h l _ (fun y ver hy => ?_) r hr' (by rw [hver r hrx]; exact hs)
        by_cases hyx : y = x
        · rw [hyx, he, setRoot_rootVer_self] at hy
          rw [← Option.some.inj hy]
          exact hnew
        · rw [hver y hyx] at hy
          exact versionStep_keeps st0 h st x ver (hst y ver hy)

/-- Each version the header gives an input of the arrival's store is a node of
its versions and summaries. -/
theorem rootValues_has {entering : State σ} {h : HeaderInfo} {a : ArrivalAt σ} (hw : entering.WellFormed = true) :
    ∀ x ∈ h.rootValues entering a, (headerSummaries entering h).has x.1 = true := by
  intro x hx
  unfold HeaderInfo.rootValues at hx
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.1 hx
  replace he : (if (entering.rootVer r).isNone then none else
    some (h.name ++ " " ++ r, rootContent entering a r)) = some x := he
  split at he
  · cases he
  · rename_i hn
    have hs : (entering.rootVer r).isSome = true := by
      cases hv : entering.rootVer r with
      | none => rw [hv] at hn; exact absurd rfl hn
      | some _ => rfl
    have h1 := versionSteps_have entering h h.overlayRoots entering
      (fun r ver hv => has_of_isVer ((Extend.wellFormed_iff.1 hw).rootsVer (r, ver) (mem_of_lookup _ hv))) r hr hs
    rw [← Option.some.inj he]
    have keepNode : ∀ (s : State σ) (key : String) (k : NodeKind) (ty : σ.Ty),
        s.has (h.name ++ " " ++ r) = true → (s.addNode key k ty).has (h.name ++ " " ++ r) = true :=
      fun s key k ty hs => (Extend.addNode_kept s key k ty).has hs
    have keepNodes : ∀ (l : List String) (k : NodeKind) (ty : σ.Ty) (s : State σ),
        s.has (h.name ++ " " ++ r) = true →
          (l.foldl (fun s key => s.addNode key k ty) s).has (h.name ++ " " ++ r) = true := fun l k ty s hs =>
      Extend.foldl_inv (fun s : State σ => s.has (h.name ++ " " ++ r) = true) l
        (fun s key _ hs => keepNode s key k ty hs) s hs
    have hbases : (headerBases entering h).has (h.name ++ " " ++ r) = true := by
      unfold headerBases
      dsimp only
      refine Extend.foldl_inv (fun s : State σ => s.has (h.name ++ " " ++ r) = true) _ ?_ _ (keepNodes _ _ _ _ h1)
      intro s y _ hs
      obtain ⟨q, ts⟩ := y
      dsimp only
      generalize h.selectorNames entering q ts = n
      obtain ⟨positions, parents⟩ := n
      dsimp only
      split
      · exact keepNodes _ _ _ _ hs
      · exact keepNodes _ _ _ _ (keepNodes _ _ _ _ hs)
    unfold headerSummaries
    dsimp only
    refine Extend.foldl_inv (fun s : State σ => s.has (h.name ++ " " ++ r) = true) _ ?_ _ hbases
    intro s y _ hs
    obtain ⟨q, ts⟩ := y
    dsimp only
    split
    · refine keepNode _ _ _ _ ?_
      obtain ⟨n, hn, hne⟩ := node_of_has (keepNodes (h.choiceNames entering q ts) (.val .own) _ s hs)
      rw [← hne]
      exact has_of_mem ((addValue_keeps _ _ _ _).1 n hn)
    · exact hs

/-! ## The composition -/

/-- The header's versions and summaries cover every arrival at it: the entering
state's facts, joins and values are those of the first arrival, the versions
agree with this one, and so do the summaries and the facts they add. -/
theorem headerSummaries_covered (hextends : HeaderExtends) (hkept : HeaderIterationsKept)
    (hsummaries : HeaderSummariesAgree) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {input : State σ} {a : ArrivalAt σ} {v : SValuation} (ha : ArrivesAtHeader σ entering h nexts input a v) :
    ∃ w, CoversUnder σ (headerSummaries entering h) a w ∧ KeepsInputs entering v w ∧
      SummaryFrom σ entering input h v w a ∧ ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2 := by
  obtain ⟨_, w, hinputs, hfrom, hroots, hnew⟩ := hsummaries σ entering h nexts input a v ha
  obtain ⟨hl, hw, _, hf, harr⟩ := id ha
  obtain ⟨hx, hw', _⟩ := hextends σ (fun _ _ => false) hl entering h nexts hw hf
  obtain ⟨a0, v0, hc0, _, hk0, _, hentry, hconst, htook⟩ := headerArrival_first harr
  obtain ⟨hkeeps, hwt, hwp, howns⟩ := id hinputs
  have hnamed : ∀ j, entering.namesJoin j = true → w.took j = v0.took j := by
    intro j hj
    rw [hwt, htook j hj, hc0.1]
  have hold : FactsHold σ entering w a.entry a.store a.history := by
    refine factsHold_of_agreement hw (fun n hn => (hk0 n hn).trans (hkeeps n hn)) (fun fact hm hc => ?_) ?_ hconst
      hc0.2.2.2.2
    · rw [← holds_of_took fact.cond fun t ht => hnamed t.join (namesJoin_of_fact hm t ht)]
      exact hc
    · rw [hentry]
      exact fun _ _ _ _ => rfl
  refine ⟨w, ⟨hwt, hwp, ?_, ?_, ?_⟩, hkeeps, hfrom, howns⟩
  · intro e he hc
    rw [headerSummaries_joins] at he
    obtain ⟨hj, hjs⟩ := namesJoin_of_join he
    rw [holds_of_took e.1 fun t ht => hnamed t.join (hjs t ht)] at hc
    obtain ⟨i, hi, htk⟩ := hc0.2.2.1 e he hc
    exact ⟨i, hi, (hnamed _ hj).trans htk⟩
  · intro r hr
    cases hs : h.summaries.any (·.1 == r.1) with
    | true => exact hroots r hr hs
    | false => exact hkept σ entering h nexts input a v w ha hinputs r hr hs
  · intro fact hm hc
    by_cases ho : fact ∈ entering.facts
    · exact fact_of_sub hw hw' hx.1.1 hold ho hc
    · exact hnew fact hm ho hc

/-- STATE-5's arbitrary iteration, from the statements of its parts. -/
theorem headerCoversEveryIteration_of (hextends : HeaderExtends) (hkept : HeaderIterationsKept)
    (hsummaries : HeaderSummariesAgree) (hbinder : HeaderBinderCovered) (hinvariants : HeaderInvariantsCovered) :
    HeaderCoversEveryIteration := by
  intro σ derives entering h formed nexts a hd hl hw hnexts hf hapart hrejection input v out hout harr havail
  have ha : ArrivesAtHeader σ entering h nexts input a v := ⟨hl, hw, hnexts, hf, harr⟩
  obtain ⟨_, hws, _, hwv, hx, hwh⟩ := hextends σ derives hl entering h nexts hw hf
  have hin := (hsummaries σ entering h nexts input a v ha).1
  obtain ⟨w1, hc1, hk1, hs1, ho1⟩ := headerSummaries_covered hextends hkept hsummaries ha
  obtain ⟨w2, hc2, hv2⟩ := hbinder σ derives entering h nexts input a v w1 hd ha hk1 hc1
  have hk2 : KeepsInputs entering v w2 := fun n hn => by
    rw [hv2.1]
    exact hk1 n hn
  have hs2 := summaryFrom_of_values (hc2.1.trans hc1.1.symm) (hc2.2.1.trans hc1.2.1.symm) hv2 hin hs1
  have ho2 : ∀ x ∈ h.rootValues entering a, w2.own x.1 = x.2 := fun x hx =>
    (hv2.2.2 x.1 (rootValues_has hw x hx)).trans (ho1 x hx)
  obtain ⟨w3, hc3, hv3⟩ := hinvariants σ derives entering h formed nexts input a v w2 out hd ha hapart hrejection
    havail ⟨v, hout, headerArrival_covers harr, hk2, hs2, ho2⟩ hc2
  have hk3 : KeepsInputs entering v w3 := fun n hn => by
    rw [hv3.1]
    exact hk2 n hn
  have hs3 := summaryFrom_of_values (hc3.1.trans hc2.1.symm) (hc3.2.1.trans hc2.2.1.symm) hv3 hin hs2
  refine ⟨w3, hc3, hk3, hs3, fun x hx => (hv3.2.2 x.1 (rootValues_has hw x hx)).trans (ho2 x hx), ?_⟩
  obtain ⟨a0, v0, _, hcarried, hk0, _, hentry, hconst, _⟩ := headerArrival_first harr
  refine carriedHold_of_agreement hw hwh hx.1.1 ?_ (fun n hn => (hk0 n hn).trans (hk3 n hn)) ?_ hconst hcarried
  · rw [header_carried hl derives entering h (Extend.wellFormed_iff.1 hws) (Extend.wellFormed_iff.1 hwv)]
    exact fun _ hm => hm
  · rw [hentry]
    exact fun _ _ _ _ => rfl

end StateProof
end Kernel
