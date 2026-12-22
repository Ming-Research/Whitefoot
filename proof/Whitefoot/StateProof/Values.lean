import Whitefoot.StateProof.Basics

/-!
# Piece 1 of part L8's proofs: the acts that make values (#894)

This file will hold the proof of `ValueActsCovered`: a literal, a read, a read through a reference, a row's application, a measure's read, a constant's read, a value of its own, a reference's formation and a payload binder's referent keep a covered arrival covered. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take `TransfersExtend` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L8.md`, "The pieces
of the proofs", says what it proves and what it may take.

It also gives `SourceFactsHold` from `ValueActsCovered` and `EdgeActsCovered`
by cases on the act (`sourceFactsHold_of_pieces`). The case split is
exhaustive, so a constructor of `Act` that neither statement lists, and that
is no write, fails this file's build.
-/

namespace Kernel

/-- Every act but a write is listed by `ValueActsCovered` or by
`EdgeActsCovered`, so the two give `SourceFactsHold`. -/
theorem sourceFactsHold_of_pieces (hv : ValueActsCovered) (he : EdgeActsCovered) :
    SourceFactsHold := by
  intro σ st a a' v act hl hwf hf hc hw ht htk
  cases act with
  | lit n x ty => exact hv σ st a a' v _ hl hwf hf hc (Or.inl ⟨_, _, _, rfl⟩) htk
  | read n r p => exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) htk
  | readThrough n r p =>
    exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))) htk
  | row n r args ty =>
    exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))) htk
  | measure n x m =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))))) htk
  | constant n k =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))) htk
  | own n ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))) htk
  | form n r p ty e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, rfl⟩)))))))) htk
  | formRange n len r p ty sel e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩))))))))) htk
  | payloadRef n s vn f ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, _, _, _, rfl⟩))))))))) htk
  | declare x r y ver => exact he σ st a a' v _ hl hwf hf hc (Or.inl ⟨_, _, _, _, rfl⟩) htk
  | write r p w ver => exact (hw _ _ _ _ rfl).elim
  | through r p w ver => exact (ht _ _ _ _ rfl).elim
  | branch c t site => exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) htk
  | arm s arms k site =>
    exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) htk
  | atomic r ver ty site =>
    exact he σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))) htk
  | binder x u inside site =>
    exact he σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))) htk
  | leave r =>
    exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))) htk

end Kernel

/-! ## Growing a state by values and facts

A step that makes a value adds nodes newest first and facts at the end, and
keeps the roots, joins, places and the arrival. These lemmas carry an old
covering to the larger state; each act's case then proves only what it adds. -/

namespace Kernel
namespace StateProof
namespace ValueActs

variable {σ : StateSetting}

theorem has_of_mem {st : State σ} {n : SNode σ} (hn : n ∈ st.nodes) : st.has n.name = true := by
  unfold State.has State.node?
  exact List.find?_isSome.2 ⟨n, hn, by simp⟩

theorem has_of_sub {st st' : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String}
    (h : st.has y = true) : st'.has y = true := by
  obtain ⟨n, hn, rfl⟩ := node_of_has h
  exact has_of_mem (hsub n hn)

theorem contentIn_of_not_has {v : SValuation} {st : State σ} {y : String} (h : st.has y = false) :
    contentIn (evalAll σ v st) y = none := by
  cases hc : contentIn (evalAll σ v st) y with
  | none => rfl
  | some e =>
    obtain ⟨n, hn, rfl⟩ := node_of_content hc
    rw [has_of_mem hn] at h
    cases h

/-- A name a state has, or one neither state has, keeps its node. -/
theorem node?_cases {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String} (hy : st.has y = true ∨ st'.has y = false) :
    st'.node? y = st.node? y := by
  rcases hy with hy | hy
  · obtain ⟨n, hn, rfl⟩ := node_of_has hy
    rw [node?_of_mem (wf_parts hw').1 (hsub n hn), node?_of_mem (wf_parts hw).1 hn]
  · have hy0 : st.has y = false := by
      cases hh : st.has y
      · rfl
      · rw [has_of_sub hsub hh] at hy
        cases hy
    rw [node?_none_of_has hy, node?_none_of_has hy0]

theorem content_cases (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String}
    (hy : st.has y = true ∨ st'.has y = false) :
    contentIn (evalAll σ v st') y = contentIn (evalAll σ v st) y := by
  rcases hy with hy | hy
  · obtain ⟨n, hn, rfl⟩ := node_of_has hy
    exact content_sub v hw hw' hsub n hn
  · have hy0 : st.has y = false := by
      cases hh : st.has y
      · rfl
      · rw [has_of_sub hsub hh] at hy
        cases hy
    rw [contentIn_of_not_has hy, contentIn_of_not_has hy0]

theorem contentValue_cases (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String}
    (hy : st.has y = true ∨ st'.has y = false) :
    contentValue (evalAll σ v st') y = contentValue (evalAll σ v st) y := by
  unfold contentValue
  rw [content_cases v hw hw' hsub hy]

theorem tyOf_cases {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String} (hy : st.has y = true ∨ st'.has y = false) :
    st'.tyOf y = st.tyOf y := by
  unfold State.tyOf
  rw [node?_cases hw hw' hsub hy]

theorem isVer_cases {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String} (hy : st.has y = true ∨ st'.has y = false) :
    st'.isVer y = st.isVer y := by
  unfold State.isVer
  rw [node?_cases hw hw' hsub hy]

theorem isVal_cases {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String} (hy : st.has y = true ∨ st'.has y = false) :
    st'.isVal y = st.isVal y := by
  unfold State.isVal
  rw [node?_cases hw hw' hsub hy]

/-- A known referent's entry version is a version, and its capture a value. -/
theorem wf_known {st : State σ} (hw : st.WellFormed = true) :
    ∀ e ∈ st.known, st.isVer (entryVerName e.1) = true ∧ st.isVal e.2.capture = true := by
  intro e he
  have hk := by
    unfold State.WellFormed at hw
    simp only [Bool.and_eq_true] at hw
    exact hw.2.2.2.2
  have h := List.all_eq_true.1 hk e he
  obtain ⟨r, d⟩ := e
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- Each root of a well-formed state names a version. -/
theorem wf_rootVer {st : State σ} (hw : st.WellFormed = true) :
    ∀ rv ∈ st.roots, st.isVer rv.2 = true := by
  intro rv hrv
  have hk : st.nodeKinds = true := by
    unfold State.WellFormed at hw
    simp only [Bool.and_eq_true] at hw
    exact hw.2.1.1.1
  unfold State.nodeKinds at hk
  simp only [Bool.and_eq_true] at hk
  exact List.all_eq_true.1 hk.1 rv hrv

theorem known_of_formal {st : State σ} {r : String} {d : FormalReads} (h : st.formal? r = some d) :
    (r, d) ∈ st.known := by
  unfold State.formal? at h
  split at h
  · cases h
  · exact mem_of_lookup _ h

theorem entry_madeByTransfer (x : String) : State.madeByTransfer (entryVerName x) = true := by
  have h : (entryVerName x).startsWith "entry " = true := by
    rw [entryVerName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  unfold State.madeByTransfer
  simp [h]

theorem fresh_parts {st : State σ} {x : String} (h : st.fresh x = true) :
    st.has x = false ∧ (st.aliases.lookup x).isNone = true ∧ State.madeByTransfer x = false ∧
      (σ.constant x).isNone = true := by
  unfold State.fresh at h
  cases h1 : st.has x <;> cases h2 : (st.aliases.lookup x).isNone <;>
    cases h3 : State.madeByTransfer x <;> cases h4 : (σ.constant x).isNone <;>
    simp [h1, h2, h3, h4] at h ⊢

theorem ne_entry_of_made {x : String} (h : State.madeByTransfer x = false) (y : String) :
    x ≠ entryVerName y := by
  intro he
  rw [he, entry_madeByTransfer] at h
  cases h

/-- An old root keeps its agreement in a larger state with the same known
referents and names, where every entry version of the larger state is one
of the smaller. -/
theorem rootAgreement_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hknown : st'.known = st.known) (hnames : st'.names = st.names)
    (hentry : ∀ x, st'.has (entryVerName x) = true → st.has (entryVerName x) = true)
    {entry now : Store} {root ver : String} {p : Place} (hmem : (root, ver) ∈ st.roots)
    (h : RootAgreement st (evalAll σ v st) entry now root ver p) :
    RootAgreement st' (evalAll σ v st') entry now root ver p := by
  have hent : ∀ x, st.has (entryVerName x) = true ∨ st'.has (entryVerName x) = false := by
    intro x
    cases hx : st'.has (entryVerName x)
    · exact Or.inr rfl
    · exact Or.inl (hentry x hx)
  have hverV : st.isVer ver = true := wf_rootVer hw (root, ver) hmem
  have hver : st.has ver = true := by
    unfold State.isVer at hverV
    unfold State.has
    cases hn : st.node? ver with
    | none => rw [hn] at hverV; cases hverV
    | some _ => rfl
  have hformal : st'.formal? root = st.formal? root := by
    unfold State.formal?
    rw [hknown, hnames]
  unfold RootAgreement at h ⊢
  rw [hformal]
  cases hf : st.formal? root with
  | none =>
    rw [hf] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc := content_cases v hw hw' hsub (Or.inl hver)
    have ht := tyOf_cases hw hw' hsub (Or.inl hver)
    refine ⟨by rw [hc]; exact h1, fun h' ty hg hty => h2 h' ty hg (by rw [← ht]; exact hty), fun hh => ?_⟩
    have hh0 := hentry root hh
    obtain ⟨h4, h5⟩ := h3 hh0
    have hc' := content_cases v hw hw' hsub (Or.inl hh0)
    have ht' := tyOf_cases hw hw' hsub (Or.inl hh0)
    exact ⟨by rw [hc']; exact h4, fun h' ty hg hty => h5 h' ty hg (by rw [← ht']; exact hty)⟩
  | some d =>
    rw [hf] at h
    obtain ⟨he, hcap⟩ := wf_known hw (root, d) (known_of_formal hf)
    have hcapH : st.has d.capture = true := has_of_isVal hcap
    have heH : st.has (entryVerName root) = true := by
      unfold State.isVer at he
      unfold State.has
      cases hn : st.node? (entryVerName root) with
      | none => rw [hn] at he; cases he
      | some _ => rfl
    refine formalAgreement_of_lookups (st := st) (st' := st') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro x _
      exact ⟨(tyOf_cases hw hw' hsub (hent x)).symm, (content_cases v hw hw' hsub (hent x)).symm⟩
    · exact (content_cases v hw hw' hsub (Or.inl hcapH)).symm
    · exact (content_cases v hw hw' hsub (hent d.parameter)).symm
    · exact (contentValue_cases v hw hw' hsub (Or.inl heH)).symm
    · exact (contentValue_cases v hw hw' hsub (Or.inl hver)).symm
    · exact (tyOf_cases hw hw' hsub (Or.inl heH)).symm
    · exact (tyOf_cases hw hw' hsub (Or.inl hver)).symm
    · rw [isVer_cases hw hw' hsub (Or.inl heH)]
      exact he
    · rw [isVer_cases hw hw' hsub (Or.inl hver)]
      exact hverV

/-- The facts of a larger state hold where the smaller state's held and
each fact the larger adds holds. -/
theorem factsHold_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    {entry now : Store} {history : σ.History} (hf : FactsHold σ st v entry now history)
    (hnew : ∀ fact ∈ st'.facts, fact ∈ st.facts ∨ (v.holds fact.cond = true →
      (fact.Selected (frameOf σ st' (evalAll σ v st') entry now history) →
        Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') entry now history) fact.stated) ∧
      (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
        (contentIn (evalAll σ v st') x).isSome = true))) :
    FactsHold σ st' v entry now history := by
  intro fact hm hc
  rcases hnew fact hm with hold | hnw
  · obtain ⟨h1, h2⟩ := hf fact hold hc
    have hfs := (wf_parts hw).2.2.2 fact hold
    refine ⟨fun hsel => (holds_sub v hw hw' hsub entry now history fact.stated hfs.1 hfs.2).1 (h1 ?_), ?_⟩
    · have hr : st.routeReads fact.route = true := by
        simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
        exact (hw.2.1.2 fact hold).1
      unfold Fact.Selected at hsel ⊢
      cases he : fact.route with
      | none => trivial
      | some p =>
        obtain ⟨x, tag⟩ := p
        rw [he] at hsel hr
        simp only [State.routeReads, Bool.and_eq_true] at hr
        exact (holds_sub v hw hw' hsub entry now history (routeTest x tag) hr.2 rfl).2 hsel
    · intro hty x hxn hval
      have hhas : st.has x = true := by
        rcases fact_name_cases hw' hfs.1 x hxn with h | h
        · exact h
        · rw [has_of_isVal hval] at h
          cases h
      rw [content_cases v hw hw' hsub (Or.inl hhas)]
      apply h2 hty x hxn
      rw [← isVal_cases hw hw' hsub (Or.inl hhas)]
      exact hval
  · exact hnw hc

/-- STATE-1's covering carried to a larger state with the same joins, whose
roots agree and whose new facts hold. -/
theorem coversUnder_grow {st st' : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hjoins : st'.joins = st.joins)
    (hroots : ∀ r ∈ st'.roots, ∃ p, a.place r.1 = some p ∧
      RootAgreement st' (evalAll σ v st') a.entry a.store r.1 r.2 p)
    (hnew : ∀ fact ∈ st'.facts, fact ∈ st.facts ∨ (v.holds fact.cond = true →
      (fact.Selected (frameOf σ st' (evalAll σ v st') a.entry a.store a.history) →
        Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') a.entry a.store a.history) fact.stated) ∧
      (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
        (contentIn (evalAll σ v st') x).isSome = true)))
    (hc : CoversUnder σ st a v) : CoversUnder σ st' a v := by
  obtain ⟨ht, hp, hch, _, hf⟩ := hc
  refine ⟨ht, hp, ?_, hroots, factsHold_grow v hw hw' hsub hf hnew⟩
  intro e he hh
  rw [hjoins] at he
  exact hch e he hh

/-- The old roots of a covered arrival agree in a larger state with the
same roots, known referents and names, and no new entry version. -/
theorem roots_grow {st st' : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hroots : st'.roots = st.roots) (hknown : st'.known = st.known) (hnames : st'.names = st.names)
    (hentry : ∀ x, st'.has (entryVerName x) = true → st.has (entryVerName x) = true)
    (hc : CoversUnder σ st a v) :
    ∀ r ∈ st'.roots, ∃ p, a.place r.1 = some p ∧
      RootAgreement st' (evalAll σ v st') a.entry a.store r.1 r.2 p := by
  intro r hr
  rw [hroots] at hr
  obtain ⟨p, hp, hag⟩ := hc.2.2.2.1 r hr
  exact ⟨p, hp, rootAgreement_grow v hw hw' hsub hknown hnames hentry hr hag⟩

/-! ### Facts added by folds of `addFact` -/

theorem addFact_mem (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) {f : Fact} (h : f ∈ (st.addFact id c s src route).facts) :
    f ∈ st.facts ∨ f = { id, cond := c, stated := s, source := src, route } := by
  unfold State.addFact at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)

theorem foldl_facts_mem {α : Type} (P : Fact → Prop) (g : State σ → α → State σ) :
    ∀ (l : List α), (∀ st a, a ∈ l → ∀ f ∈ (g st a).facts, f ∈ st.facts ∨ P f) →
      ∀ (st : State σ), ∀ f ∈ (l.foldl g st).facts, f ∈ st.facts ∨ P f
  | [], _, _, _, hf => Or.inl hf
  | a :: l, hg, st, f, hf => by
    rw [List.foldl_cons] at hf
    rcases foldl_facts_mem P g l (fun st' b hb => hg st' b (List.mem_cons_of_mem _ hb)) (g st a) f hf
      with h | h
    · exact hg st a List.mem_cons_self f h
    · exact Or.inr h

theorem fst_mem_of_zipIdx {α : Type} {a : α} {i : Nat} :
    ∀ (l : List α) (n : Nat), (a, i) ∈ l.zipIdx n → a ∈ l
  | [], _, h => by simp at h
  | b :: l, n, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [(Prod.mk.inj h).1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fst_mem_of_zipIdx l (n + 1) h)

theorem addTypeFacts_mem (st : State σ) (site x : String) (ty : σ.Ty) {f : Fact}
    (h : f ∈ (st.addTypeFacts site x ty).facts) :
    f ∈ st.facts ∨ (f.cond = [] ∧ f.source = .type ∧ f.route = none ∧ f.stated ∈ typeFacts σ x ty) := by
  unfold State.addTypeFacts at h
  refine foldl_facts_mem (fun f : Fact => f.cond = [] ∧ f.source = .type ∧ f.route = none ∧
    f.stated ∈ typeFacts σ x ty) _ _ ?_ st f h
  intro st' p hp f' hf'
  obtain ⟨s, i⟩ := p
  rcases addFact_mem st' _ _ _ _ none hf' with h1 | h1
  · exact Or.inl h1
  · subst h1
    exact Or.inr ⟨rfl, rfl, rfl, fst_mem_of_zipIdx _ 0 hp⟩

theorem addTypeFacts_nodes (st : State σ) (site x : String) (ty : σ.Ty) :
    (st.addTypeFacts site x ty).nodes = st.nodes := by
  unfold State.addTypeFacts
  rw [foldl_preserves State.nodes]
  intro st' a
  obtain ⟨s, i⟩ := a
  exact addFact_nodes _ _ _ _ _

theorem addFact_known (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).known = st.known := by
  unfold State.addFact
  split <;> rfl

theorem addFact_names (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).names = st.names := by
  unfold State.addFact
  split <;> rfl

theorem addValue_known (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    (st.addValue name sv ty).known = st.known := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves State.known]
    · unfold State.addNode
      split <;> rfl
    · intro st' a
      obtain ⟨s, i⟩ := a
      exact addFact_known _ _ _ _ _

theorem addValue_names (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    (st.addValue name sv ty).names = st.names := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves State.names]
    · unfold State.addNode
      split <;> rfl
    · intro st' a
      obtain ⟨s, i⟩ := a
      exact addFact_names _ _ _ _ _

theorem addValue_joins (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    (st.addValue name sv ty).joins = st.joins := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves State.joins, addNode_joins]
    intro st' a
    obtain ⟨s, i⟩ := a
    exact addFact_joins _ _ _ _ _

theorem addValue_new_nodes (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) (h : st.has name = false) :
    (st.addValue name sv ty).nodes = ⟨name, .val sv, ty⟩ :: st.nodes := by
  rw [addValue_nodes, addNode_nodes st name _ ty h]

theorem addValue_facts_mem (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) {f : Fact}
    (h : f ∈ (st.addValue name sv ty).facts) :
    f ∈ st.facts ∨ (f.cond = [] ∧ f.source = .type ∧ f.route = none ∧ f.stated ∈ typeFacts σ name ty) := by
  unfold State.addValue at h
  split at h
  · exact Or.inl h
  · rcases addTypeFacts_mem _ name name ty h with h1 | h1
    · rw [addNode_facts] at h1
      exact Or.inl h1
    · exact Or.inr h1

theorem addValue_has {st : State σ} {name : String} {sv : SVal} {ty : σ.Ty} {y : String}
    (h : (st.addValue name sv ty).has y = true) : y = name ∨ st.has y = true := by
  by_cases hy : y = name
  · exact Or.inl hy
  · refine Or.inr ?_
    unfold State.has at h ⊢
    rw [addValue_node?_ne st name sv ty hy] at h
    exact h

/-! ### The names a type fact reads -/

theorem reads_name (x : String) : (Term.name x).reads = [.name x] := by
  first
    | rfl
    | simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]

theorem reads_lit (b : Nat) (s : Bool) (z : Int) : (Term.lit b s z).reads = [] := by
  first
    | rfl
    | simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]

/-- A fact of a value's type reads that value alone. -/
theorem typeFacts_names (x : String) (ty : σ.Ty) :
    ∀ s ∈ typeFacts σ x ty, ∀ y ∈ s.names, y = x := by
  have hname : ∀ y ∈ (Term.name x).reads.filterMap Term.root?, y = x := by
    intro y hy
    rw [reads_name] at hy
    simpa [Term.root?] using hy
  have hlit : ∀ (b : Nat) (s : Bool) (z : Int), ∀ y ∈ (Term.lit b s z).reads.filterMap Term.root?, y = x := by
    intro b s z y hy
    rw [reads_lit] at hy
    simp at hy
  have hrel : ∀ r : Rel, (∀ y ∈ r.reads.filterMap Term.root?, y = x) → ∀ y ∈ (Stated.rel r).names, y = x := by
    intro r h y hy
    exact h y (List.mem_eraseDups.1 hy)
  have hfold : ∀ (ws : List String) (r : Rel), (∀ y ∈ r.reads.filterMap Term.root?, y = x) →
      ∀ y ∈ (ws.foldl (fun r w => Rel.truth2 .bor r (.isV (.name x) false w)) r).reads.filterMap Term.root?,
        y = x := by
    intro ws
    induction ws with
    | nil => intro r h; exact h
    | cons w ws ih =>
      intro r h
      rw [List.foldl_cons]
      apply ih
      intro y hy
      simp only [Rel.reads, List.filterMap_append, List.mem_append] at hy
      rcases hy with hy | hy
      · exact h y hy
      · exact hname y hy
  intro s hs y hy
  unfold typeFacts at hs
  split at hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine hrel _ ?_ y hy
      intro y' hy'
      simp only [Rel.reads, List.filterMap_append, List.mem_append] at hy'
      rcases hy' with hy' | hy'
      · exact hlit _ _ _ y' hy'
      · exact hname y' hy'
    · refine hrel _ ?_ y hy
      intro y' hy'
      simp only [Rel.reads, List.filterMap_append, List.mem_append] at hy'
      rcases hy' with hy' | hy'
      · exact hname y' hy'
      · exact hlit _ _ _ y' hy'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    refine hrel _ ?_ y hy
    apply hfold
    intro y' hy'
    simp only [Rel.reads] at hy'
    exact hname y' hy'
  · simp at hs

/-! ### A value of its own state and its type's facts -/

/-- A new value of a state keeps a covered arrival covered under the same
valuation where it has a content there. -/
theorem addValue_covers (hl : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {name : String} {sv : SVal} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hw' : (st.addValue name sv ty).WellFormed = true) (hfr : st.fresh name = true)
    (hcontent : (contentIn (evalAll σ v (st.addValue name sv ty)) name).isSome = true)
    (hc : CoversUnder σ st a v) : CoversUnder σ (st.addValue name sv ty) a v := by
  obtain ⟨hhas, _, hmade, _⟩ := fresh_parts hfr
  have hsub := (addValue_keeps st name sv ty).1
  have hnodes := addValue_new_nodes st name sv ty hhas
  have hentry : ∀ x, (st.addValue name sv ty).has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    rcases addValue_has hx with h | h
    · exact absurd h.symm (ne_entry_of_made hmade x)
    · exact h
  refine coversUnder_grow hw hw' hsub (addValue_joins st name sv ty)
    (roots_grow hw hw' hsub (addValue_roots st name sv ty) (addValue_known st name sv ty)
      (addValue_names st name sv ty) hentry hc) ?_ hc
  intro fact hm
  rcases addValue_facts_mem st name sv ty hm with h | ⟨_, _, _, hs⟩
  · exact Or.inl h
  · refine Or.inr fun _ => ⟨fun _ => ?_, fun _ x hx _ => ?_⟩
    · have hn : (⟨name, .val sv, ty⟩ : SNode σ) ∈ (st.addValue name sv ty).nodes := by
        rw [hnodes]
        exact List.mem_cons_self
      exact typeFacts_hold hl hw' v a.entry a.store a.history hn rfl fact.stated hs
    · rw [typeFacts_names name ty fact.stated hs x hx]
      exact hcontent

/-- What `TransfersExtend` gives of a formed act. -/
theorem perform_wf (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {act : Act σ}
    (hw : st.WellFormed = true) (hf : act.formedIn st = true) :
    st.Extends (st.perform act) ∧ (st.perform act).WellFormed = true :=
  (hT σ (fun _ _ => false) hl).2.1 st act hw hf

/-- The new node of a value of its own: its content, the act's
`NewNodesTaken` giving it. -/
theorem addValue_taken {st : State σ} {v : SValuation} {act : Act σ} {name : String} {sv : SVal}
    {ty : σ.Ty} (hp : st.perform act = st.addValue name sv ty) (hhas : st.has name = false)
    (hn : NewNodesTaken σ st v act) :
    (contentIn (evalAll σ v (st.addValue name sv ty)) name).isSome = true := by
  have hm : (⟨name, .val sv, ty⟩ : SNode σ) ∈ (st.perform act).nodes := by
    rw [hp, addValue_new_nodes st name sv ty hhas]
    exact List.mem_cons_self
  have := (hn _ hm hhas).1
  rw [hp] at this
  exact this

theorem lit_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name : String} {w : Owned} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.lit name w ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.lit name w ty)) :
    ∃ u, CoversUnder σ (st.perform (.lit name w ty)) a' u ∧ ActOutput st (.lit name w ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.lit name w ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hfr : st.fresh name = true := hf
  have hp : st.perform (.lit name w ty) = st.addValue name (.lit w) ty := rfl
  have hw' := (perform_wf hT hl hw hf).2
  rw [hp] at hw'
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp]
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

theorem own_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name : String} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.own name ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.own name ty)) :
    ∃ u, CoversUnder σ (st.perform (.own name ty)) a' u ∧ ActOutput st (.own name ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.own name ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hfr : st.fresh name = true := hf
  have hp : st.perform (.own name ty) = st.addValue name .own ty := rfl
  have hw' := (perform_wf hT hl hw hf).2
  rw [hp] at hw'
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp]
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

end ValueActs
end StateProof
end Kernel
