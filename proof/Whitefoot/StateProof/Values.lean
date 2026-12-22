import Whitefoot.CoverCheck
import Whitefoot.StateProof.Call

/-!
# Piece 1 of part L8's proofs: the acts that make values (#894)

`valueActsCovered` proves `ValueActsCovered` from `TransfersExtend`: a
literal, a read, a read through a reference, a row's application, a
measure's read, a constant's read, a value of its own, a reference's
formation and a payload binder's referent keep a covered arrival covered
under the same valuation. Such an act leaves the store, the places and the
choices as they were and adds nodes, names for older values and facts, so
each case proves only that the facts it adds hold. A read that names an
older value publishes its type's facts over that value again. A constant's
first read also places the constant's root.

`sourceFactsHold_of_pieces` gives `SourceFactsHold` from `ValueActsCovered`
and `EdgeActsCovered` by cases on the act. The case split is exhaustive, so
a constructor of `Act` that neither statement lists, and that is no write,
fails this file's build.

The file reads the lemmas of `StateProof/Basics.lean` and
`StateProof/Call.lean`. `research/investigations/spec-redesign/LEAN-L8.md`,
"The pieces of the proofs", says what the piece may take.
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

theorem name_of_node? {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) : n.name = x := by
  unfold State.node? at h
  simpa using List.find?_some h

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

/-- Where a larger state has a root at a version of the content and type of
the smaller state's, the root agrees with the stores as it did: the content
of each node a comparison reads is the smaller state's, and an entry version
starts no comparison the smaller state did not make. -/
theorem rootAgreement_moved (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    {root ver ver' : String} (hformal : st'.formal? root = st.formal? root)
    (hentry : ∀ x, st'.has (entryVerName x) = true → st.has (entryVerName x) = true)
    (hver' : st'.isVer ver' = true)
    (hc : contentIn (evalAll σ v st') ver' = contentIn (evalAll σ v st) ver) (ht : st'.tyOf ver' = st.tyOf ver)
    {entry now : Store} {p : Place}
    (h : RootAgreement st (evalAll σ v st) entry now root ver p) :
    RootAgreement st' (evalAll σ v st') entry now root ver' p := by
  have hent : ∀ x, st.has (entryVerName x) = true ∨ st'.has (entryVerName x) = false := by
    intro x
    cases hx : st'.has (entryVerName x)
    · exact Or.inr rfl
    · exact Or.inl (hentry x hx)
  unfold RootAgreement at h ⊢
  rw [hformal]
  cases hf : st.formal? root with
  | none =>
    rw [hf] at h
    obtain ⟨h1, h2, h3⟩ := h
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
    have hcv : contentValue (evalAll σ v st') ver' = contentValue (evalAll σ v st) ver := by
      unfold contentValue
      rw [hc]
    refine formalAgreement_of_lookups (st := st) (st' := st') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro x _
      exact ⟨(tyOf_cases hw hw' hsub (hent x)).symm, (content_cases v hw hw' hsub (hent x)).symm⟩
    · exact (content_cases v hw hw' hsub (Or.inl hcapH)).symm
    · exact (content_cases v hw hw' hsub (hent d.parameter)).symm
    · exact (contentValue_cases v hw hw' hsub (Or.inl heH)).symm
    · exact hcv.symm
    · exact (tyOf_cases hw hw' hsub (Or.inl heH)).symm
    · exact ht.symm
    · rw [isVer_cases hw hw' hsub (Or.inl heH)]
      exact he
    · exact hver'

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
  exact rootAgreement_moved v hw hw' hsub hformal hentry
    (by rw [isVer_cases hw hw' hsub (Or.inl hver)]; exact hverV)
    (content_cases v hw hw' hsub (Or.inl hver)) (tyOf_cases hw hw' hsub (Or.inl hver)) h

/-- What a fact of a state needs to hold there under a valuation:
`NewFactHolds` of its parts. -/
def FactTrue (st : State σ) (a : ArrivalAt σ) (v : SValuation) (fact : Fact) : Prop :=
  NewFactHolds σ st a v fact.id fact.cond fact.stated fact.source fact.route

/-- A fact of the smaller state whose condition holds is true in the larger
one: it reads the same contents there. -/
theorem fact_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    {a : ArrivalAt σ} (hf : FactsHold σ st v a.entry a.store a.history) {fact : Fact} (hold : fact ∈ st.facts)
    (hc : v.holds fact.cond = true) :
    (fact.Selected (frameOf σ st' (evalAll σ v st') a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') a.entry a.store a.history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
      (contentIn (evalAll σ v st') x).isSome = true) := by
  obtain ⟨h1, h2⟩ := hf fact hold hc
  have hfs := (wf_parts hw).2.2.2 fact hold
  refine ⟨fun hsel => (holds_sub v hw hw' hsub a.entry a.store a.history fact.stated hfs.1 hfs.2).1 (h1 ?_), ?_⟩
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
      exact (holds_sub v hw hw' hsub a.entry a.store a.history (routeTest x tag) hr.2 rfl).2 hsel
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

/-- The facts of a larger state hold where the smaller state's held and
each fact the larger adds holds. -/
theorem factsHold_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    {a : ArrivalAt σ} (hf : FactsHold σ st v a.entry a.store a.history)
    (hnew : ∀ fact ∈ st'.facts, fact ∈ st.facts ∨ FactTrue st' a v fact) :
    FactsHold σ st' v a.entry a.store a.history := by
  intro fact hm hc
  rcases hnew fact hm with hold | hnw
  · exact fact_grow v hw hw' hsub hf hold hc
  · exact hnw hc

/-- STATE-1's covering carried to a larger state with the same joins, whose
roots agree and whose new facts hold. -/
theorem coversUnder_grow {st st' : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hjoins : st'.joins = st.joins)
    (hroots : ∀ r ∈ st'.roots, ∃ p, a.place r.1 = some p ∧
      RootAgreement st' (evalAll σ v st') a.entry a.store r.1 r.2 p)
    (hnew : ∀ fact ∈ st'.facts, fact ∈ st.facts ∨ FactTrue st' a v fact)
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
    exact Or.inr ⟨rfl, rfl, rfl, mem_of_mem_zipIdx hp⟩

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

/-! ### What a state keeps through the small transfers -/

/-- `st'` has the roots, joins, formals and names of `st`, and no entry
version `st` lacks. -/
structure Kept (st st' : State σ) : Prop where
  roots : st'.roots = st.roots
  joins : st'.joins = st.joins
  known : st'.known = st.known
  names : st'.names = st.names
  entry : ∀ x, st'.has (entryVerName x) = true → st.has (entryVerName x) = true

theorem Kept.refl (st : State σ) : Kept st st := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem Kept.trans {a b c : State σ} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.roots.trans h1.roots, h2.joins.trans h1.joins, h2.known.trans h1.known, h2.names.trans h1.names,
    fun x h => h1.entry x (h2.entry x h)⟩

theorem Kept.formal? {st st' : State σ} (h : Kept st st') (r : String) : st'.formal? r = st.formal? r := by
  unfold State.formal?
  rw [h.known, h.names]

theorem addFact_kept (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : Kept st (st.addFact id c s src route) := by
  unfold State.addFact
  split
  · exact Kept.refl st
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem alias_kept (st : State σ) (name x : String) : Kept st (st.alias name x) := by
  unfold State.alias
  split
  · exact Kept.refl st
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem foldl_kept {α : Type} {g : State σ → α → State σ} (hg : ∀ s x, Kept s (g s x)) :
    ∀ (l : List α) (s : State σ), Kept s (l.foldl g s)
  | [], s => Kept.refl s
  | x :: l, s => by
    rw [List.foldl_cons]
    exact (hg s x).trans (foldl_kept hg l (g s x))

theorem addTypeFacts_kept (st : State σ) (site x : String) (ty : σ.Ty) :
    Kept st (st.addTypeFacts site x ty) := by
  unfold State.addTypeFacts
  apply foldl_kept
  intro s y
  obtain ⟨t, i⟩ := y
  exact addFact_kept _ _ _ _ _ _

theorem addTypeFacts_aliases (st : State σ) (site x : String) (ty : σ.Ty) :
    (st.addTypeFacts site x ty).aliases = st.aliases := by
  unfold State.addTypeFacts
  rw [foldl_preserves State.aliases]
  intro s y
  obtain ⟨t, i⟩ := y
  exact addFact_aliases _ _ _ _ _

theorem canon_of_aliases {st st' : State σ} (h : st'.aliases = st.aliases) (y : String) :
    st'.canon y = st.canon y := by
  unfold State.canon
  rw [h]

theorem addValue_kept (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty)
    (hne : ∀ x, name ≠ entryVerName x) : Kept st (st.addValue name sv ty) := by
  refine ⟨addValue_roots st name sv ty, addValue_joins st name sv ty, addValue_known st name sv ty,
    addValue_names st name sv ty, fun x h => ?_⟩
  rcases addValue_has h with h1 | h1
  · exact absurd h1.symm (hne x)
  · exact h1

/-- The value a state's name stands for, where the name is a node, is
itself. -/
theorem wf_canon {st : State σ} (hw : st.WellFormed = true) :
    ∀ n ∈ st.nodes, st.canon n.name = n.name := by
  intro n hn
  have ha := by
    unfold State.WellFormed at hw
    simp only [Bool.and_eq_true] at hw
    exact hw.2.2.2.1
  unfold State.canon
  cases h : st.aliases.lookup n.name with
  | none => rfl
  | some b =>
    have h1 := List.all_eq_true.1 ha _ (mem_of_lookup _ h)
    simp only [has_of_mem hn, Bool.not_true] at h1
    cases h1

/-- The operand of a `.value` version is a value node. -/
theorem wf_value {st : State σ} (hw : st.WellFormed = true) {nm y : String} {t : σ.Ty}
    (hn : (⟨nm, .ver (.value y), t⟩ : SNode σ) ∈ st.nodes) :
    ∃ n ∈ st.nodes, n.name = y ∧ ∃ sv, n.kind = .val sv := by
  have hk : st.nodeKinds = true := by
    unfold State.WellFormed at hw
    simp only [Bool.and_eq_true] at hw
    exact hw.2.1.1.1
  unfold State.nodeKinds at hk
  simp only [Bool.and_eq_true] at hk
  have h1 : (st.isVal y && (st.tyOf y).any (σ.sameTy t)) = true := List.all_eq_true.1 hk.2 _ hn
  simp only [Bool.and_eq_true] at h1
  exact isVal_mem h1.1

theorem fresh_ne_entry {st : State σ} {x : String} (h : st.fresh x = true) (y : String) :
    x ≠ entryVerName y := ne_entry_of_made (fresh_parts h).2.2.1 y

theorem lookup_none_of_isNone {o : Option String} (h : o.isNone = true) : o = none := by
  cases o with
  | none => rfl
  | some _ => cases h

/-! ### Names `State.unused` gives -/

theorem go_prefix (U : List String) : ∀ (n : Nat) (x : String),
    ∃ s, (freshName.go U n x).toList = x.toList ++ s
  | 0, x => ⟨[], by rw [List.append_nil]; first | rfl | simp [freshName.go]⟩
  | n + 1, x => by
    rw [RelSubst.go_succ]
    split
    · obtain ⟨s, hs⟩ := go_prefix U n (x ++ "'")
      exact ⟨"'".toList ++ s, by rw [hs, String.toList_append, List.append_assoc]⟩
    · exact ⟨[], (List.append_nil _).symm⟩

theorem unused_apart (st : State σ) (base : String) (extra : List String) :
    st.unused base extra ∉ extra ∧ st.has (st.unused base extra) = false ∧
      st.aliases.lookup (st.unused base extra) = none := by
  have h := RelSubst.freshName_not_mem (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) base
  have hu : freshName (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) base = st.unused base extra := rfl
  rw [hu] at h
  simp only [List.mem_append, not_or] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · cases hh : st.has (st.unused base extra) with
    | false => rfl
    | true =>
      obtain ⟨n, hn, he⟩ := node_of_has hh
      exact absurd (List.mem_map.2 ⟨n, hn, he⟩) h2
  · cases hh : st.aliases.lookup (st.unused base extra) with
    | none => rfl
    | some b => exact absurd (List.mem_map.2 ⟨_, mem_of_lookup _ hh, rfl⟩) h3

/-- A name chosen from a base that does not begin as an entry version does
is no entry version. -/
theorem unused_ne_entry (st : State σ) {base : String} (extra : List String) {c : Char} {cs : List Char}
    (hb : base.toList = c :: cs) (hc : c ≠ 'e') (y : String) : st.unused base extra ≠ entryVerName y := by
  intro he
  obtain ⟨s, hs⟩ := go_prefix (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) ((extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)).length + 1) base
  have h1 : (st.unused base extra).toList = base.toList ++ s := hs
  have h2 : "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] := by decide
  rw [he, hb, entryVerName, String.toList_append, h2] at h1
  exact hc (List.cons.inj h1).1.symm

theorem target_ne_entry (st : State σ) (name y : String) : st.formationTarget name ≠ entryVerName y := by
  have h : "target ".toList = 't' :: ['a', 'r', 'g', 'e', 't', ' '] := by decide
  exact unused_ne_entry st [name] (c := 't') (cs := ['a', 'r', 'g', 'e', 't', ' '] ++ name.toList)
    (by rw [String.toList_append, h]; rfl) (by decide) y

theorem length_ne_entry (st : State σ) (name y : String) : st.unused ("length " ++ name) ≠ entryVerName y := by
  have h : "length ".toList = 'l' :: ['e', 'n', 'g', 't', 'h', ' '] := by decide
  exact unused_ne_entry st [] (c := 'l') (cs := ['e', 'n', 'g', 't', 'h', ' '] ++ name.toList)
    (by rw [String.toList_append, h]; rfl) (by decide) y

/-! ### New facts that hold -/

theorem kept_covers {st st' : State σ} {a : ArrivalAt σ} {v : SValuation} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) (hk : Kept st st')
    (hnew : ∀ fact ∈ st'.facts, fact ∈ st.facts ∨ FactTrue st' a v fact) (hc : CoversUnder σ st a v) :
    CoversUnder σ st' a v :=
  coversUnder_grow hw hw' hsub hk.joins
    (roots_grow hw hw' hsub hk.roots hk.known hk.names hk.entry hc) hnew hc

/-- A fact of the type of a value that has a content holds. -/
theorem typeFact_true (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) (a : ArrivalAt σ)
    {v : SValuation} {n : SNode σ} (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv)
    (hc : (contentIn (evalAll σ v st) n.name).isSome = true) {fact : Fact}
    (hs : fact.stated ∈ typeFacts σ n.name n.ty) : FactTrue st a v fact := by
  intro _
  refine ⟨fun _ => typeFacts_hold hl hw v a.entry a.store a.history hn hk fact.stated hs, fun _ x hx _ => ?_⟩
  rw [typeFacts_names n.name n.ty fact.stated hs x hx]
  exact hc

theorem relFact_true {st : State σ} {a : ArrivalAt σ} {v : SValuation} {fact : Fact} {r : Rel}
    (hs : fact.stated = .rel r) (hsrc : fact.source ≠ .type)
    (h : evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) r = some true) :
    FactTrue st a v fact := by
  intro _
  refine ⟨fun _ => ?_, fun he => absurd he hsrc⟩
  rw [hs]
  exact h

/-! ### Contents and values of nodes -/

theorem filter_some_eq {α : Type} {p : α → Bool} {o : Option α} {a : α} (h : o.filter p = some a) :
    o = some a := by
  cases o with
  | none => simp [Option.filter] at h
  | some b =>
    cases hp : p b with
    | false => simp [Option.filter, hp] at h
    | true =>
      have hb : b = a := by simpa [Option.filter, hp] using h
      rw [hb]

theorem filter_some_of {α : Type} {p : α → Bool} {a : α} (h : p a = true) :
    (some a : Option α).filter p = some a := by
  simp [Option.filter, h]

theorem node_content {st : State σ} (hw : st.WellFormed = true) (v : SValuation) {n : SNode σ}
    (hn : n ∈ st.nodes) :
    contentIn (evalAll σ v st) n.name = evalNode σ v (evalAll σ v st) st.tyOf n :=
  fold_content v st.tyOf st.nodes (wf_parts hw).1 (wf_parts hw).2.1 n hn

theorem val_content {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {h : Held}
    (hc : contentIn (evalAll σ v st) n.name = some h) :
    nodeContent σ v (evalAll σ v st) st.tyOf n = some h := by
  rw [node_content hw v hn, evalNode_val hk] at hc
  exact filter_some_eq hc

theorem contentValue_some {memo : List (String × Option Held)} {x : String} {w : Owned}
    (h : contentValue memo x = some w) : contentIn memo x = some (.owned w) := by
  unfold contentValue at h
  split at h
  · next w' he => rw [he, Option.some.inj h]
  · cases h

theorem contentValue_of {memo : List (String × Option Held)} {x : String} {w : Owned}
    (h : contentIn memo x = some (.owned w)) : contentValue memo x = some w := by
  unfold contentValue
  rw [h]

theorem evalVal_node {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : contentIn (evalAll σ v st) n.name = some (.owned w)) (entry now : Store) (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.name n.name) =
      some (Val.ofOwned w) := by
  have hfh : frameHeld σ (evalAll σ v st) n = some (.owned w) := by
    unfold frameHeld
    rw [hc]
  have he : (frameOf σ st (evalAll σ v st) entry now history).lookup n.name =
      some { name := n.name, root := .binding ([], 0) n.name, held := .owned w, ty := n.ty } := by
    have hlook : (frameOf σ st (evalAll σ v st) entry now history).lookup n.name =
        frameEntry σ (evalAll σ v st) n := by
      rw [frame_lookup _ _ _ _ (wf_parts hw).1, node?_of_mem (wf_parts hw).1 hn]
      rfl
    rw [hlook]
    obtain ⟨nm, kind, ty⟩ := n
    cases hk
    unfold frameEntry
    rw [hfh]
    rfl
  have hb : List.lookup n.name (frameOf σ st (evalAll σ v st) entry now history).bound = none := rfl
  simp [evalVal, hb, he]

theorem evalVal_termOf {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : contentIn (evalAll σ v st) n.name = some (.owned w)) (entry now : Store) (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf n.name) =
      some (Val.ofOwned w) := by
  have hname := evalVal_node hw hn hk hc entry now history
  have hcontent := val_content hw hn hk hc
  unfold State.termOf
  rw [wf_canon hw n hn, node?_of_mem (wf_parts hw).1 hn]
  split
  · next b s z t heq =>
    have hn' := Option.some.inj heq
    rw [hn'] at hcontent
    have hw' : Held.owned (.int b s z) = .owned w := Option.some.inj hcontent
    cases hw'
    simp [evalVal, Val.ofOwned]
  · exact hname

theorem termOf_of_nodes {st st' : State σ} (hn : st'.nodes = st.nodes) (ha : st'.aliases = st.aliases) :
    st'.termOf = st.termOf := by
  funext x
  unfold State.termOf State.canon State.node?
  rw [hn, ha]

/-! ### Relations added by a fold -/

/-- A fold that adds a relation at each step, all from one source. -/
structure RelsAdded (st : State σ) (l : List (Rel × Nat)) (src : FactSource) (T : State σ) : Prop where
  kept : Kept st T
  nodes : T.nodes = st.nodes
  aliases : T.aliases = st.aliases
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨ ∃ r i, (r, i) ∈ l ∧ f.stated = .rel r ∧ f.source = src

theorem foldl_relsAdded {g : State σ → Rel × Nat → State σ} {src : FactSource}
    (hg : ∀ s r i, ∃ id, g s (r, i) = s.addFact id [] (.rel r) src) :
    ∀ (l : List (Rel × Nat)) (st : State σ), RelsAdded st l src (l.foldl g st)
  | [], st => ⟨Kept.refl st, rfl, rfl, fun _ h => Or.inl h⟩
  | (r, i) :: l, st => by
    obtain ⟨id, hid⟩ := hg st r i
    have ih := foldl_relsAdded hg l (g st (r, i))
    rw [hid] at ih
    rw [List.foldl_cons, hid]
    refine ⟨(addFact_kept st id [] (.rel r) src none).trans ih.kept, ih.nodes.trans (addFact_nodes _ _ _ _ _),
      ih.aliases.trans (addFact_aliases _ _ _ _ _), fun f hf => ?_⟩
    rcases ih.facts f hf with h | ⟨r', i', hm, h1, h2⟩
    · rcases addFact_mem st id [] (.rel r) src none h with h | h
      · exact Or.inl h
      · subst h
        exact Or.inr ⟨r, i, List.mem_cons_self, rfl, rfl⟩
    · exact Or.inr ⟨r', i', List.mem_cons_of_mem _ hm, h1, h2⟩

/-! ### A row's application -/

/-- What `State.applyRow` adds: the row's node with its type's facts and the
row's facts, or a name for an older application. -/
structure RowSpec (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) (T : State σ) : Prop where
  kept : Kept st T
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨
    ((⟨name, .val (.row r (args.map st.canon)), ty⟩ : SNode σ) ∈ T.nodes ∧
      (f.stated ∈ typeFacts σ name ty ∨
        ∃ rel ∈ σ.rowFacts r ((args.map st.canon).map T.termOf) (.name name),
          f.stated = .rel rel ∧ f.source = .row))

theorem rowSpec_of_rels {st : State σ} {name r : String} {args : List String} {ty : σ.Ty} {T : State σ}
    (hhas : st.has name = false) (hne : ∀ x, name ≠ entryVerName x)
    (h : RelsAdded (st.addValue name (.row r (args.map st.canon)) ty)
      (σ.rowFacts r ((args.map st.canon).map (st.addValue name (.row r (args.map st.canon)) ty).termOf)
        (.name name)).zipIdx .row T) : RowSpec st name r args ty T := by
  refine ⟨(addValue_kept st name _ ty hne).trans h.kept, fun f hf => ?_⟩
  have hm : (⟨name, .val (.row r (args.map st.canon)), ty⟩ : SNode σ) ∈ T.nodes := by
    rw [h.nodes, addValue_new_nodes st name _ ty hhas]
    exact List.mem_cons_self
  rcases h.facts f hf with h1 | ⟨rel, i, hi, h1, h2⟩
  · rcases addValue_facts_mem st name _ ty h1 with h1 | ⟨_, _, _, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hm, Or.inl h1⟩
  · refine Or.inr ⟨hm, Or.inr ⟨rel, ?_, h1, h2⟩⟩
    rw [termOf_of_nodes h.nodes h.aliases]
    exact mem_of_mem_zipIdx hi

theorem applyRow_spec (st : State σ) (name r : String) (args : List String) (ty : σ.Ty)
    (hhas : st.has name = false) (hne : ∀ x, name ≠ entryVerName x) :
    RowSpec st name r args ty (st.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · refine ⟨alias_kept st name _, fun f hf => Or.inl ?_⟩
    rw [alias_facts] at hf
    exact hf
  · exact rowSpec_of_rels hhas hne (foldl_relsAdded (src := .row) (fun s r i => ⟨_, rfl⟩) _ _)

/-- The operands' terms have the values the row reads. -/
theorem mapM_termOf {st : State σ} {f : RelFrame σ.toRelSetting} {memo : List (String × Option Held)} :
    ∀ (xs : List String) (ws : List Owned),
      (∀ y ∈ xs, ∀ w, contentValue memo y = some w →
        evalVal σ.toRelSetting f (st.termOf y) = some (Val.ofOwned w)) →
      xs.mapM (contentValue memo) = some ws →
      (xs.map st.termOf).mapM (fun t => evalVal σ.toRelSetting f t) = some (ws.map Val.ofOwned)
  | [], ws, _, h => by
    have hw : [] = ws := by simpa using h
    subst hw
    simp
  | x :: xs, ws, hx, h => by
    rw [List.mapM_cons] at h
    cases h1 : contentValue memo x with
    | none => simp [h1] at h
    | some w =>
      cases h2 : xs.mapM (contentValue memo) with
      | none => simp [h1, h2] at h
      | some ws' =>
        have hw : w :: ws' = ws := by simpa [h1, h2] using h
        subst hw
        have ih := mapM_termOf xs ws' (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2
        have h3 := hx x List.mem_cons_self w h1
        rw [List.map_cons, List.mapM_cons]
        simp only [h3, ih]
        rfl

theorem row_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name r : String} {args : List String} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.row name r args ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.row name r args ty)) :
    ∃ u, CoversUnder σ (st.perform (.row name r args ty)) a' u ∧ ActOutput st (.row name r args ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.row name r args ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hf' : (st.fresh name && args.all st.readsVal) = true := hf
  rw [Bool.and_eq_true] at hf'
  obtain ⟨hfr, hargs⟩ := hf'
  have hx := perform_wf hT hl hw hf
  have hspec : RowSpec st name r args ty (st.perform (.row name r args ty)) :=
    applyRow_spec st name r args ty (fresh_parts hfr).1 (fresh_ne_entry hfr)
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hw' := hx.2
  have hsub := hx.1.1.1
  unfold NewNodesTaken at hn
  generalize st.perform (.row name r args ty) = T at hn hw' hsub hspec ⊢
  refine kept_covers hw hw' hsub hspec.kept (fun f hf => ?_) hc
  rcases hspec.facts f hf with h | ⟨hm, h⟩
  · exact Or.inl h
  have hcs := (hn _ hm (fresh_parts hfr).1).1
  rcases h with h | ⟨rel, hrel, h1, h2⟩
  · exact Or.inr (typeFact_true hl hw' a' hm rfl hcs h)
  · refine Or.inr (relFact_true h1 (by rw [h2]; decide) ?_)
    obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 hcs
    have hcont : ((((args.map st.canon).mapM (contentValue (evalAll σ v T))).bind (σ.apply r)).map Held.owned) =
        some h0 := val_content hw' hm rfl hh0
    cases hws : (args.map st.canon).mapM (contentValue (evalAll σ v T)) with
    | none => rw [hws] at hcont; cases hcont
    | some ws =>
      rw [hws] at hcont
      have hcont' : (σ.apply r ws).map Held.owned = some h0 := hcont
      cases hz : σ.apply r ws with
      | none => rw [hz] at hcont'; cases hcont'
      | some z =>
        rw [hz] at hcont'
        have hh : Held.owned z = h0 := Option.some.inj hcont'
        subst hh
        refine hl.row_facts r _ (.name name) ws z _ hz (mapM_termOf _ ws ?_ hws)
          (evalVal_node hw' hm rfl hh0 a'.entry a'.store a'.history) rel hrel
        intro y hy w hyw
        obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hy
        obtain ⟨n, hnm, hname, sv, hk⟩ := isVal_mem (List.all_eq_true.1 hargs x hxm)
        rw [← hname] at hyw ⊢
        exact evalVal_termOf hw' (hsub n hnm) hk (contentValue_some hyw) a'.entry a'.store a'.history

/-! ### A measure's read -/

/-- What `State.measureRead` adds of a value whose type the state has. -/
structure MeasureSpec (st : State σ) (name x m : String) (T : State σ) : Prop where
  kept : Kept st T
  canon : ∀ y, T.canon y = st.canon y
  sub : ∀ n ∈ st.nodes, n ∈ T.nodes
  made : ∀ ty, st.tyOf (st.canon x) = some ty →
    (⟨name, .val (.measure (st.canon x) m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨ ∃ ty, st.tyOf (st.canon x) = some ty ∧
    (f.stated ∈ typeFacts σ name (σ.int 64 false) ∨
      ∃ rel ∈ σ.measureFacts ty m (T.termOf (st.canon x)) (.name name), f.stated = .rel rel ∧ f.source = .measure)

theorem measureSpec_of_rels {st : State σ} {name x m : String} {ty : σ.Ty} {T : State σ}
    (hhas : st.has name = false) (hne : ∀ y, name ≠ entryVerName y) (hty : st.tyOf (st.canon x) = some ty)
    (h : RelsAdded (st.addValue name (.measure (st.canon x) m) (σ.int 64 false))
      (σ.measureFacts ty m ((st.addValue name (.measure (st.canon x) m) (σ.int 64 false)).termOf (st.canon x))
        (.name name)).zipIdx .measure T) : MeasureSpec st name x m T := by
  have hnodes := addValue_new_nodes st name (.measure (st.canon x) m) (σ.int 64 false) hhas
  refine ⟨(addValue_kept st name _ _ hne).trans h.kept, fun y => ?_, fun n hn => ?_, fun _ _ => ?_, fun f hf => ?_⟩
  · rw [canon_of_aliases h.aliases, addValue_canon]
  · rw [h.nodes, hnodes]
    exact List.mem_cons_of_mem _ hn
  · rw [h.nodes, hnodes]
    exact List.mem_cons_self
  · rcases h.facts f hf with h1 | ⟨rel, i, hi, h1, h2⟩
    · rcases addValue_facts_mem st name _ _ h1 with h1 | ⟨_, _, _, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨ty, hty, Or.inl h1⟩
    · refine Or.inr ⟨ty, hty, Or.inr ⟨rel, ?_, h1, h2⟩⟩
      rw [termOf_of_nodes h.nodes h.aliases]
      exact mem_of_mem_zipIdx hi

theorem measureRead_spec (st : State σ) (name x m : String) (hhas : st.has name = false)
    (hne : ∀ y, name ≠ entryVerName y) : MeasureSpec st name x m (st.measureRead name x m) := by
  unfold State.measureRead
  dsimp only
  split
  · next ty hty =>
    exact measureSpec_of_rels hhas hne hty (foldl_relsAdded (src := .measure) (fun s r i => ⟨_, rfl⟩) _ _)
  · next hty =>
    refine ⟨Kept.refl st, fun _ => rfl, fun _ h => h, fun ty h => ?_, fun _ h => Or.inl h⟩
    rw [hty] at h
    cases h

/-- What the content of a measure's node says of the value it measures. -/
theorem measure_content {T : State σ} (hw : T.WellFormed = true) {v : SValuation} {name x m : String}
    (hm : (⟨name, .val (.measure x m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes)
    (hc : (contentIn (evalAll σ v T) name).isSome = true) :
    ∃ w ty z, contentIn (evalAll σ v T) x = some (.owned w) ∧ T.tyOf x = some ty ∧ σ.measure ty m w = some z ∧
      contentIn (evalAll σ v T) name = some (.owned (.int 64 false z)) := by
  obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 hc
  have hcont := val_content hw hm rfl hh0
  unfold nodeContent at hcont
  dsimp only at hcont
  split at hcont
  · next w ty hw1 hty =>
    cases hz : σ.measure ty m w with
    | none => rw [hz] at hcont; cases hcont
    | some z =>
      rw [hz] at hcont
      have hh : Held.owned (.int 64 false z) = h0 := Option.some.inj hcont
      subst hh
      exact ⟨w, ty, z, contentValue_some hw1, hty, hz, hh0⟩
  · cases hcont

/-- The facts a measure's read adds hold where the measure has a content. -/
theorem measure_facts_true (hl : StateLaws σ) {T : State σ} (hw : T.WellFormed = true) (a : ArrivalAt σ)
    {v : SValuation} {name m : String} {ty : σ.Ty} {n : SNode σ}
    (hn : n ∈ T.nodes) {sv : SVal} (hk : n.kind = .val sv) (hty : T.tyOf n.name = some ty)
    (hm : (⟨name, .val (.measure n.name m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes)
    (hc : (contentIn (evalAll σ v T) name).isSome = true) {f : Fact}
    (h : f.stated ∈ typeFacts σ name (σ.int 64 false) ∨
      ∃ rel ∈ σ.measureFacts ty m (T.termOf n.name) (.name name), f.stated = .rel rel ∧ f.source = .measure) :
    FactTrue T a v f := by
  rcases h with h | ⟨rel, hrel, h1, h2⟩
  · exact typeFact_true hl hw a hm rfl hc h
  · obtain ⟨w, ty', z, hx, hty', hz, hh⟩ := measure_content hw hm hc
    rw [hty] at hty'
    cases hty'
    exact relFact_true h1 (by rw [h2]; decide)
      (hl.measures ty m _ (.name name) _ w z (evalVal_termOf hw hn hk hx a.entry a.store a.history) hz
        (evalVal_node hw hm rfl hh a.entry a.store a.history) rel hrel)

theorem measure_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name x m : String} (hw : st.WellFormed = true)
    (hf : (Act.measure name x m : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.measure name x m)) :
    ∃ u, CoversUnder σ (st.perform (.measure name x m)) a' u ∧ ActOutput st (.measure name x m) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.measure name x m) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hf' : (st.fresh name && st.readsVal x) = true := hf
  rw [Bool.and_eq_true] at hf'
  obtain ⟨hfr, hx⟩ := hf'
  have hp := perform_wf hT hl hw hf
  have hspec : MeasureSpec st name x m (st.perform (.measure name x m)) :=
    measureRead_spec st name x m (fresh_parts hfr).1 (fresh_ne_entry hfr)
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hw' := hp.2
  have hsub := hp.1.1.1
  unfold NewNodesTaken at hn
  generalize st.perform (.measure name x m) = T at hn hw' hsub hspec ⊢
  refine kept_covers hw hw' hsub hspec.kept (fun f hf => ?_) hc
  rcases hspec.facts f hf with h | ⟨ty, hty, h⟩
  · exact Or.inl h
  obtain ⟨n, hnm, hname, sv, hk⟩ := isVal_mem hx
  have hm := hspec.made ty hty
  rw [← hname] at hm hty h
  have hty' : T.tyOf n.name = some ty := by
    rw [tyOf_of_mem (wf_parts hw).1 hnm] at hty
    rw [tyOf_of_mem (wf_parts hw').1 (hsub n hnm)]
    exact hty
  exact Or.inr (measure_facts_true hl hw' a' (hsub n hnm) hk hty' hm
    (hn _ hm (fresh_parts hfr).1).1 h)

/-! ### Reads -/

/-- What a read of a place named `name` adds: a value of its own or a name
for an older value, with the facts of the value's type. -/
structure ReadSpec (st : State σ) (name : String) (T : State σ) : Prop where
  kept : Kept st T
  sub : ∀ n ∈ st.nodes, n ∈ T.nodes
  canon : ∀ y, y ≠ name → T.canon y = st.canon y
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨ ∃ n ∈ T.nodes, (∃ sv, n.kind = .val sv) ∧
    n.name = T.canon name ∧ f.stated ∈ typeFacts σ n.name n.ty

theorem readSpec_refl (st : State σ) (name : String) : ReadSpec st name st :=
  ⟨Kept.refl st, fun _ h => h, fun _ _ => rfl, fun _ h => Or.inl h⟩

theorem addValue_canon_self {st : State σ} {name : String} (hal : st.aliases.lookup name = none) (sv : SVal)
    (ty : σ.Ty) : (st.addValue name sv ty).canon name = name := by
  rw [addValue_canon]
  unfold State.canon
  rw [hal]
  rfl

theorem addValue_readSpec {st : State σ} {name : String} (hhas : st.has name = false)
    (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x) (sv : SVal) (ty : σ.Ty) :
    ReadSpec st name (st.addValue name sv ty) := by
  refine ⟨addValue_kept st name sv ty hne, (addValue_keeps st name sv ty).1, fun y _ => addValue_canon _ _ _ _ y,
    fun f hf => ?_⟩
  rcases addValue_facts_mem st name sv ty hf with h | ⟨_, _, _, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨name, .val sv, ty⟩, ?_, ⟨sv, rfl⟩, (addValue_canon_self hal sv ty).symm, h⟩
    rw [addValue_new_nodes st name sv ty hhas]
    exact List.mem_cons_self

theorem alias_canon_self {st : State σ} {name x : String} (hhas : st.has name = false) (hne : name ≠ x)
    (hx : st.canon x = x) : (st.alias name x).canon name = x := by
  have hc : (name == x || st.has name) = false := by simp [hhas, hne]
  have he : st.alias name x = { st with aliases := (name, st.canon x) :: st.aliases } := by
    unfold State.alias
    rw [hc]
    rfl
  rw [he]
  show (List.lookup name ((name, st.canon x) :: st.aliases)).getD name = x
  simp [hx]

theorem aliased_canon {st : State σ} {name : String} {n : SNode σ} (hhas : st.has name = false)
    (hca : ∀ n ∈ st.nodes, st.canon n.name = n.name) (hn : n ∈ st.nodes) (ty : σ.Ty) :
    ((st.alias name n.name).addTypeFacts name n.name ty).canon name = n.name := by
  have hne : name ≠ n.name := by
    intro he
    rw [he, has_of_mem hn] at hhas
    cases hhas
  rw [canon_of_aliases (addTypeFacts_aliases _ _ _ _)]
  exact alias_canon_self hhas hne (hca n hn)

theorem aliased_nodes (st : State σ) (name x : String) (ty : σ.Ty) :
    ((st.alias name x).addTypeFacts name x ty).nodes = st.nodes := by
  rw [addTypeFacts_nodes, alias_nodes]

theorem alias_readSpec {st : State σ} {name : String} {n : SNode σ} (hhas : st.has name = false)
    (hca : ∀ n ∈ st.nodes, st.canon n.name = n.name) (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv)
    {ty : σ.Ty} (hty : ty = n.ty) :
    ReadSpec st name ((st.alias name n.name).addTypeFacts name n.name ty) := by
  subst hty
  have hnodes := aliased_nodes st name n.name n.ty
  refine ⟨(alias_kept st name n.name).trans (addTypeFacts_kept _ _ _ _), fun m hm => by rw [hnodes]; exact hm,
    fun y hy => ?_, fun f hf => ?_⟩
  · rw [canon_of_aliases (addTypeFacts_aliases _ _ _ _), alias_canon_ne st name n.name hy]
  · rcases addTypeFacts_mem _ _ _ _ hf with h | ⟨_, _, _, h⟩
    · rw [alias_facts] at h
      exact Or.inl h
    · exact Or.inr ⟨n, by rw [hnodes]; exact hn, ⟨sv, hk⟩, (aliased_canon hhas hca hn n.ty).symm, h⟩

/-- The older value a read of a version names again, where one has the
type the read selects: the whole version's written value, or a read of the
same version along the same path. -/
def olderRead (st : State σ) (ver : String) (path : SPath) (ty : σ.Ty) : Option String :=
  (match path, st.node? ver with
    | [], some ⟨_, .ver (.value x), _⟩ => if (st.tyOf x).any (σ.sameTy ty) then some x else none
    | _, _ => none) <|> (st.nodes.find? fun m =>
      match m.kind with
      | .val (.read u q) => u == ver && q == path && σ.sameTy ty m.ty
      | _ => false).map (·.name)

theorem readVer_eq (st : State σ) (name ver : String) (path : SPath) :
    st.readVer name ver path =
      match (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
      | none => st
      | some ty =>
        match olderRead st ver (path.canonical st.canon) ty with
        | some x => (st.alias name x).addTypeFacts name x ty
        | none => st.addValue name (.read ver (path.canonical st.canon)) ty := rfl

/-- A node that holds the read of a version along a path. -/
def HoldsRead (T : State σ) (ver : String) (p : SPath) (n : SNode σ) : Prop :=
  n.kind = .val (.read ver p) ∨
    p = [] ∧ ∃ m ∈ T.nodes, m.name = ver ∧ m.kind = .ver (.value n.name)

/-- What the lemmas on reads ask of the state the read is made in. -/
structure Readable (st : State σ) : Prop where
  canon : ∀ n ∈ st.nodes, st.canon n.name = n.name
  value : ∀ ver nm y t, st.node? ver = some ⟨nm, .ver (.value y), t⟩ →
    ∃ n ∈ st.nodes, n.name = y ∧ ∃ sv, n.kind = .val sv
  distinct : noRepeat (st.nodes.map (·.name)) = true

theorem readable_of_wf {st : State σ} (hw : st.WellFormed = true) : Readable st :=
  ⟨wf_canon hw, fun _ _ _ _ h => wf_value hw (List.mem_of_find?_eq_some h), (wf_parts hw).1⟩

theorem orElse_cases {α : Type} {o p : Option α} {x : α} (h : (o <|> p) = some x) : o = some x ∨ p = some x := by
  cases o with
  | none => exact Or.inr (by simpa using h)
  | some y => exact Or.inl (by simpa using h)

theorem olderRead_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {ver : String} {p : SPath} {ty : σ.Ty}
    {x : String} (h : olderRead st ver p ty = some x) :
    ∃ n ∈ st.nodes, n.name = x ∧ ty = n.ty ∧ (∃ sv, n.kind = .val sv) ∧ HoldsRead st ver p n := by
  unfold olderRead at h
  replace h := orElse_cases h
  rcases h with h | h
  · split at h
    · next nm y t hnode =>
      split at h
      · next hsame =>
        have hyx : y = x := Option.some.inj h
        subst hyx
        obtain ⟨n, hn, hname, sv, hk⟩ := hr.value _ _ _ _ hnode
        refine ⟨n, hn, hname, ?_, ⟨sv, hk⟩, Or.inr ⟨rfl, _, List.mem_of_find?_eq_some hnode,
          name_of_node? hnode, by rw [hname]⟩⟩
        rw [← hname, tyOf_of_mem hr.distinct hn] at hsame
        exact hl.same_ty _ _ hsame
      · cases h
    · cases h
  · cases hfind : st.nodes.find? (fun m =>
      match m.kind with
      | .val (.read u q) => u == ver && q == p && σ.sameTy ty m.ty
      | _ => false) with
    | none => rw [hfind] at h; cases h
    | some n =>
      rw [hfind] at h
      have hname : n.name = x := Option.some.inj h
      have hprop := List.find?_some hfind
      split at hprop
      · next u q hk =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hprop
        obtain ⟨⟨h1, h2⟩, h3⟩ := hprop
        subst h1
        subst h2
        exact ⟨n, List.mem_of_find?_eq_some hfind, hname, hl.same_ty _ _ h3, ⟨_, hk⟩, Or.inl hk⟩
      · cases hprop

theorem holdsRead_sub {st T : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {ver : String} {p : SPath}
    {n : SNode σ} (h : HoldsRead st ver p n) : HoldsRead T ver p n := by
  rcases h with h | ⟨h1, m, hm, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, m, hsub m hm, h2, h3⟩

theorem readVer_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (ver : String) (path : SPath) : ReadSpec st name (st.readVer name ver path) := by
  rw [readVer_eq]
  cases h1 : (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
  | none => exact readSpec_refl st name
  | some ty =>
    dsimp only
    cases h2 : olderRead st ver (path.canonical st.canon) ty with
    | none => exact addValue_readSpec hhas hal hne _ _
    | some x =>
      obtain ⟨n, hn, rfl, hty, ⟨sv, hk⟩, _⟩ := olderRead_spec hl hr h2
      exact alias_readSpec hhas hr.canon hn hk hty

/-- The value a read of a version names, where the version has the path. -/
theorem readVer_found (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) {ver : String} {path : SPath} {ty : σ.Ty}
    (h1 : (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) = some ty) :
    ∃ n ∈ (st.readVer name ver path).nodes, n.name = (st.readVer name ver path).canon name ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧ HoldsRead (st.readVer name ver path) ver (path.canonical st.canon) n := by
  rw [readVer_eq, h1]
  dsimp only
  cases h2 : olderRead st ver (path.canonical st.canon) ty with
  | none =>
    refine ⟨⟨name, .val (.read ver (path.canonical st.canon)), ty⟩, ?_, (addValue_canon_self hal _ _).symm, rfl,
      ⟨_, rfl⟩, Or.inl rfl⟩
    dsimp only
    rw [addValue_new_nodes st name _ ty hhas]
    exact List.mem_cons_self
  | some x =>
    obtain ⟨n, hn, rfl, hty, hk, hread⟩ := olderRead_spec hl hr h2
    have hnodes := aliased_nodes st name n.name ty
    exact ⟨n, by dsimp only; rw [hnodes]; exact hn, (aliased_canon hhas hr.canon hn ty).symm, hty.symm, hk,
      holdsRead_sub (fun m hm => by dsimp only; rw [hnodes]; exact hm) hread⟩

theorem pathTy_canonical (f : String → String) : ∀ (p : SPath) (ty : σ.Ty),
    pathTy σ ty (p.canonical f) = pathTy σ ty p
  | [], _ => rfl
  | .field x :: rest, ty => by
    show ((σ.field ty x).bind fun (_, t) => pathTy σ t (SPath.canonical rest f)) =
      (σ.field ty x).bind fun (_, t) => pathTy σ t rest
    cases σ.field ty x with
    | none => rfl
    | some q => exact pathTy_canonical f rest q.2
  | .payload u x :: rest, ty => by
    show ((σ.payloadField ty u x).bind fun (_, t) => pathTy σ t (SPath.canonical rest f)) =
      (σ.payloadField ty u x).bind fun (_, t) => pathTy σ t rest
    cases σ.payloadField ty u x with
    | none => rfl
    | some q => exact pathTy_canonical f rest q.2
  | .index x :: rest, ty => by
    show ((σ.element ty).bind fun t => pathTy σ t (SPath.canonical rest f)) =
      (σ.element ty).bind fun t => pathTy σ t rest
    cases σ.element ty with
    | none => rfl
    | some t => exact pathTy_canonical f rest t

theorem readInto_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) : ReadSpec st name (st.readInto name root path) := by
  unfold State.readInto
  cases st.rootVer root with
  | none => exact readSpec_refl st name
  | some ver =>
    dsimp only
    cases st.projectionOf root with
    | none => exact readVer_spec hl hr hhas hal hne ver path
    | some ref =>
      dsimp only
      cases (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => exact readSpec_refl st name
      | some ty => exact addValue_readSpec hhas hal hne _ _

theorem readPlace_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) : ReadSpec st name (st.readPlace name root path) := by
  unfold State.readPlace
  cases st.versionRead root path with
  | true => exact readInto_spec hl hr hhas hal hne root path
  | false =>
    show ReadSpec st name (match ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
      | some ty => st.addValue name .own ty
      | none => st)
    cases ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
    | none => exact readSpec_refl st name
    | some ty => exact addValue_readSpec hhas hal hne _ _

theorem addValue_found {st : State σ} {name : String} (hhas : st.has name = false)
    (hal : st.aliases.lookup name = none) (sv : SVal) (ty : σ.Ty) :
    ∃ n ∈ (st.addValue name sv ty).nodes, n.name = (st.addValue name sv ty).canon name ∧ n.ty = ty ∧
      ∃ sv', n.kind = .val sv' :=
  ⟨⟨name, .val sv, ty⟩, by rw [addValue_new_nodes st name sv ty hhas]; exact List.mem_cons_self,
    (addValue_canon_self hal sv ty).symm, rfl, ⟨sv, rfl⟩⟩

/-- The value a read of a place names, where the root's version has the
path; for a root that is no formal it is the version's read. -/
theorem readPlace_found (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) {root ver : String} {path : SPath} {ty : σ.Ty}
    (hv : st.rootVer root = some ver) (hty : (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty) :
    ∃ n ∈ (st.readPlace name root path).nodes, n.name = (st.readPlace name root path).canon name ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧
      (st.formal? root = none → HoldsRead (st.readPlace name root path) ver (path.canonical st.canon) n) := by
  cases hf : st.formal? root with
  | none =>
    have hvr : st.versionRead root path = true := by
      unfold State.versionRead
      rw [hf]
    have hpr : st.projectionOf root = none := by
      unfold State.projectionOf
      rw [hf]
      rfl
    have he : st.readPlace name root path = st.readVer name ver path := by
      unfold State.readPlace State.readInto
      rw [hvr, hv, hpr]
      rfl
    have hty' : (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) = some ty := by
      rw [← hty]
      congr 1
      funext t
      exact pathTy_canonical _ path t
    rw [he]
    obtain ⟨n, hn, h1, h2, h3, h4⟩ := readVer_found hl hr hhas hal hty'
    exact ⟨n, hn, h1, h2, h3, fun _ => h4⟩
  | some d =>
    have hcase : (∃ sv, st.readPlace name root path = st.addValue name sv ty) ∨
        st.readPlace name root path = st.readVer name ver path := by
      unfold State.readPlace
      cases st.versionRead root path with
      | true =>
        show (∃ sv, st.readInto name root path = _) ∨ st.readInto name root path = _
        unfold State.readInto
        rw [hv]
        dsimp only
        cases st.projectionOf root with
        | none => exact Or.inr rfl
        | some ref =>
          dsimp only
          rw [hty]
          exact Or.inl ⟨_, rfl⟩
      | false =>
        refine Or.inl ⟨.own, ?_⟩
        show (match ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
          | some ty => st.addValue name .own ty
          | none => st) = _
        rw [hv]
        show (match (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
          | some ty => st.addValue name .own ty
          | none => st) = _
        rw [hty]
    rcases hcase with ⟨sv, he⟩ | he
    · rw [he]
      obtain ⟨n, hn, h1, h2, h3⟩ := addValue_found hhas hal sv ty
      exact ⟨n, hn, h1, h2, h3, fun h => by cases h⟩
    · have hty' : (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) = some ty := by
        rw [← hty]
        congr 1
        funext t
        exact pathTy_canonical _ path t
      rw [he]
      obtain ⟨n, hn, h1, h2, h3, _⟩ := readVer_found hl hr hhas hal hty'
      exact ⟨n, hn, h1, h2, h3, fun h => by cases h⟩

/-- A read keeps a covered arrival covered where the value it names has a
content. -/
theorem readSpec_covers (hl : StateLaws σ) {st T : State σ} {a : ArrivalAt σ} {v : SValuation} {name : String}
    (hw : st.WellFormed = true) (hw' : T.WellFormed = true) (hs : ReadSpec st name T)
    (hc : (contentIn (evalAll σ v T) (T.canon name)).isSome = true) (h : CoversUnder σ st a v) :
    CoversUnder σ T a v := by
  refine kept_covers hw hw' hs.sub hs.kept (fun f hf => ?_) h
  rcases hs.facts f hf with h1 | ⟨n, hn, ⟨sv, hk⟩, hname, h1⟩
  · exact Or.inl h1
  · rw [← hname] at hc
    exact Or.inr (typeFact_true hl hw' a hn hk hc h1)

theorem fresh_alias {st : State σ} {x : String} (h : st.fresh x = true) : st.aliases.lookup x = none :=
  lookup_none_of_isNone (fresh_parts h).2.1

theorem read_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} (hw : st.WellFormed = true)
    (hf : (Act.read name root path : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.read name root path)) :
    ∃ u, CoversUnder σ (st.perform (.read name root path)) a' u ∧ ActOutput st (.read name root path) v u := by
  obtain ⟨rfl, _, _, _, hcont⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1
  exact ⟨v, readSpec_covers hl hw (perform_wf hT hl hw hf).2
    (readPlace_spec hl (readable_of_wf hw) (fresh_parts hfr).1 (fresh_alias hfr) (fresh_ne_entry hfr) root path)
    hcont hc, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem alias_find_readSpec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) {p : SNode σ → Bool} {older : SNode σ} {ty : σ.Ty}
    (h : st.nodes.find? p = some older)
    (hp : ∀ m, p m = true → (∃ sv, m.kind = .val sv) ∧ σ.sameTy ty m.ty = true) :
    ReadSpec st name ((st.alias name older.name).addTypeFacts name older.name ty) := by
  obtain ⟨⟨sv, hk⟩, hs⟩ := hp older (List.find?_some h)
  exact alias_readSpec hhas hr.canon (List.mem_of_find?_eq_some h) hk (hl.same_ty _ _ hs)

theorem readThrough_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (ref : String) (path : SPath) : ReadSpec st name (st.readThrough name ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact readSpec_refl st name
    | exact readVer_spec hl hr hhas hal hne _ _
    | exact addValue_readSpec hhas hal hne _ _
    | (refine alias_find_readSpec hl hr hhas (by assumption) ?_
       intro m hm
       split at hm
       · next rs sel hk =>
         simp only [Bool.and_eq_true] at hm
         exact ⟨⟨_, hk⟩, hm.2⟩
       · cases hm)

theorem readThrough_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath} (hw : st.WellFormed = true)
    (hf : (Act.readThrough name ref path : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.readThrough name ref path)) :
    ∃ u, CoversUnder σ (st.perform (.readThrough name ref path)) a' u ∧
      ActOutput st (.readThrough name ref path) v u := by
  obtain ⟨rfl, _, _, t, p, h, _, _, _, hcont⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1
  have hsome : (contentIn (evalAll σ v (st.readThrough name ref path))
      ((st.readThrough name ref path).canon name)).isSome = true := by
    rw [hcont]
    rfl
  exact ⟨v, readSpec_covers hl hw (perform_wf hT hl hw hf).2
    (readThrough_spec hl (readable_of_wf hw) (fresh_parts hfr).1 (fresh_alias hfr) (fresh_ne_entry hfr) ref path)
    hsome hc, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-! ### The content of a version's read -/

theorem holdsRead_content {T : State σ} (hw : T.WellFormed = true) {v : SValuation} {ver : String} {p : SPath}
    {n : SNode σ} (hn : n ∈ T.nodes) (h : HoldsRead T ver p n) {x : Held}
    (hc : contentIn (evalAll σ v T) n.name = some x) :
    readContent σ (evalAll σ v T) T.tyOf ver p = some x := by
  rcases h with h | ⟨hp, m, hm, hname, hk⟩
  · obtain ⟨nm, kind, ty⟩ := n
    cases h
    exact val_content hw hn rfl hc
  · subst hp
    show contentIn (evalAll σ v T) ver = some x
    rw [← hname, node_content hw v hm]
    obtain ⟨nm, kind, ty⟩ := m
    cases hk
    exact hc

theorem readContent_sub (v : SValuation) {st T : State σ} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {ver : String} {p : SPath} (hver : st.has ver = true)
    (hp : ∀ x ∈ p.subscripts, st.has x = true) :
    readContent σ (evalAll σ v T) T.tyOf ver p = readContent σ (evalAll σ v st) st.tyOf ver p := by
  refine readContent_congr ver p (fun x hx => ?_) (tyOf_cases hw hw' hsub (Or.inl hver))
  rcases List.mem_cons.1 hx with rfl | hx
  · exact content_cases v hw hw' hsub (Or.inl hver)
  · exact content_cases v hw hw' hsub (Or.inl (hp x hx))

theorem intIn_eq (memo : List (String × Option Held)) : intIn memo = contentIndex memo := by
  funext x
  unfold intIn contentIndex contentValue
  cases contentIn memo x with
  | none => rfl
  | some h =>
    cases h with
    | owned w => cases w <;> rfl
    | _ => rfl

theorem placeUnder_eq (st : State σ) (v : SValuation) (root : String) (path : SPath) :
    placeUnder σ st v root path =
      match v.place root, st.rootVer root with
      | some p, some ver =>
        if let some ref := st.projectionOf root then
          (rangeAddress σ st v (st.rangeSource root ref) (path.canonical st.canon)).map Prod.fst
        else if (path.canonical st.canon).isEmpty then some p
        else
          match contentIn (evalAll σ v st) ver, st.tyOf ver with
          | some (.owned w), some ty =>
            (walkPath σ (intIn (evalAll σ v st)) w ty (path.canonical st.canon)).map fun (q, _) =>
              ⟨p.root, p.path ++ q⟩
          | _, _ => none
      | _, _ => none := rfl

/-- What the store holds at the place a path of an ordinary root names is
the read of the root's version along the path. -/
theorem ordinary_read {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    {root ver : String} {path : SPath} {q : Place} {w : Owned} (hv : st.rootVer root = some ver)
    (hf : st.formal? root = none) (hp : placeUnder σ st v root path = some q)
    (hg : a.store.get? q = some (.owned w)) :
    readContent σ (evalAll σ v st) st.tyOf ver (path.canonical st.canon) = some (.owned w) := by
  obtain ⟨_, hpl, _, hroots, _⟩ := hc
  obtain ⟨p0, hp0, hag⟩ := hroots (root, ver) (mem_of_lookup _ hv)
  dsimp only at hp0 hag
  unfold RootAgreement at hag
  rw [hf] at hag
  obtain ⟨hget, _, _⟩ := hag
  have hpr : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [hf]
    rfl
  have hpv : v.place root = some p0 := by
    rw [hpl]
    exact hp0
  rw [placeUnder_eq, hpv, hv] at hp
  dsimp only at hp
  rw [hpr] at hp
  dsimp only at hp
  unfold readContent
  by_cases he : (path.canonical st.canon).isEmpty = true
  · rw [ite_eq_left he] at hp ⊢
    cases hp
    rw [← hget]
    exact hg
  · rw [ite_eq_right he] at hp ⊢
    split at hp
    · next w' ty h1 h2 =>
      cases hwalk : walkPath σ (intIn (evalAll σ v st)) w' ty (path.canonical st.canon) with
      | none => rw [hwalk] at hp; cases hp
      | some r =>
        obtain ⟨q1, t1⟩ := r
        rw [hwalk] at hp
        have hq : (⟨p0.root, p0.path ++ q1⟩ : Place) = q := Option.some.inj hp
        subst hq
        have h3 : ownedAt a.store ⟨p0.root, p0.path ++ q1⟩ = some w := by
          unfold ownedAt
          rw [hg]
        have h4 : ownedAt a.store p0 = some w' := by
          unfold ownedAt
          rw [hget, h1]
        rw [ownedAt_suffix, h4] at h3
        have h5 : w'.at? q1 = some w := h3
        rw [intIn_eq] at hwalk
        rw [contentValue_of h1, h2]
        show ((walkPath σ (contentIndex (evalAll σ v st)) w' ty (path.canonical st.canon)).bind fun r =>
          (w'.at? r.1).map Held.owned) = some (.owned w)
        rw [hwalk]
        show (w'.at? q1).map Held.owned = some (.owned w)
        rw [h5]
        rfl
    · cases hp

theorem subscripts_canonical (f : String → String) : ∀ p : SPath,
    SPath.subscripts (p.canonical f) = p.subscripts.map f
  | [] => rfl
  | .field _ :: rest => subscripts_canonical f rest
  | .payload _ _ :: rest => subscripts_canonical f rest
  | .index i :: rest => by
    show f i :: SPath.subscripts (SPath.canonical rest f) = f i :: (SPath.subscripts rest).map f
    rw [subscripts_canonical f rest]

/-! ### An extent's value in a larger state -/

/-- A term over a state's values has its integer in a larger state. -/
theorem evalVal_sub (v : SValuation) {st T : State σ} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {e : Term} (ht : st.termReadsValues e = true) {k : Int}
    (entry now : Store) (history : σ.History)
    (h : evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) e = some k) :
    evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) entry now history) e = some (.int k) := by
  have hv : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) e = some (.int k) := by
    unfold evalInt at h
    cases hx : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) e with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      cases x with
      | int z =>
        have hz : z = k := Option.some.inj h
        rw [hz]
      | other _ => cases h
  have hs : Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
      (.rel (.cmp .eq (.lit 128 true k) e)) := by
    show evalRel _ _ _ = some true
    simp [evalRel, evalVal, hv, Cmp.eval]
  unfold State.termReadsValues at ht
  rw [Bool.and_eq_true] at ht
  have hr : st.readsValues (.rel (.cmp .eq (.lit 128 true k) e)) = true := by
    unfold State.readsValues
    rw [List.all_eq_true]
    intro x hx
    have hx' : x ∈ e.names := by
      have h1 : x ∈ (((Term.lit 128 true k).reads ++ e.reads).filterMap Term.root?).eraseDups := hx
      rw [List.mem_eraseDups, List.filterMap_append, List.mem_append, reads_lit] at h1
      rcases h1 with h1 | h1
      · simp at h1
      · exact List.mem_eraseDups.2 h1
    rw [List.all_eq_true.1 ht.2 x hx']
    rfl
  have h1 := (holds_sub v hw hw' hsub entry now history _ hr rfl).1 hs
  have h2 : evalRel σ.toRelSetting (frameOf σ T (evalAll σ v T) entry now history)
    (.cmp .eq (.lit 128 true k) e) = some true := h1
  cases hx : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) entry now history) e with
  | none => simp [evalRel, evalVal, hx] at h2
  | some x =>
    cases x with
    | other w => simp [evalRel, evalVal, hx] at h2
    | int z =>
      have hz : k = z := by simpa [evalRel, evalVal, hx, Cmp.eval] using h2
      rw [hz]

theorem evalRel_eq {f : RelFrame σ.toRelSetting} {s t : Term} {z : Int}
    (hs : evalVal σ.toRelSetting f s = some (.int z)) (ht : evalVal σ.toRelSetting f t = some (.int z)) :
    evalRel σ.toRelSetting f (.cmp .eq s t) = some true := by
  simp [evalRel, hs, ht, Cmp.eval]

/-! ### A reference's formation -/

theorem extentAt_spec {st : State σ} {v : SValuation} {a : ArrivalAt σ} {root : String} {path : SPath} {ty : σ.Ty}
    {e : Term} (h : extentAt σ st v a root path ty (some e) = true) :
    ∃ target q w k, σ.referent ty = some target ∧ placeUnder σ st v root path = some q ∧
      ((st.formal? root).isSome = true → formalPlace σ st v a root path = some q) ∧
      a.store.get? q = some (.owned w) ∧ σ.measure target "len" w = some k ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) e = some k := by
  unfold extentAt at h
  dsimp only at h
  generalize hA : (if (st.formal? root).isSome then formalPlace σ st v a root path
    else placeUnder σ st v root path) = actual at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, h2⟩ := h
  have hform : (st.formal? root).isSome = true → formalPlace σ st v a root path = actual := by
    intro hs
    rw [← hA, ite_eq_left hs]
  split at h2
  · next target w hr hg =>
    split at h2
    · next k hm =>
      have h3 := beq_iff_eq.1 h2
      cases actual with
      | none => cases hg
      | some q => exact ⟨target, q, w, k, hr, hp, hform, hg, hm, h3⟩
    · cases h2
  · cases h2

theorem referencePath_spec {st : State σ} {root : String} {path : SPath} {ty : σ.Ty}
    (h : st.referencePath root path ty = true) :
    path.subscripts.all st.readsVal = true ∧ ∃ ver nm k t s target, st.rootVer root = some ver ∧
      st.node? ver = some ⟨nm, .ver k, t⟩ ∧ pathTy σ t path = some s ∧ σ.referent ty = some target ∧
      σ.sameTy s target = true := by
  unfold State.referencePath State.versionType at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases hv : st.rootVer root with
  | none => rw [hv] at h2; cases h2
  | some ver =>
    rw [hv] at h2
    have h3 : (match st.node? ver with
      | some ⟨_, .ver _, t⟩ => pathTy σ t path
      | _ => none).any (fun s => (σ.referent ty).any (σ.sameTy s)) = true := h2
    cases hn : st.node? ver with
    | none => rw [hn] at h3; cases h3
    | some n =>
      obtain ⟨nm, kind, t⟩ := n
      rw [hn] at h3
      cases kind with
      | val _ => cases h3
      | ver k =>
        dsimp only at h3
        cases hs : pathTy σ t path with
        | none => rw [hs] at h3; cases h3
        | some s =>
          rw [hs] at h3
          cases hr : σ.referent ty with
          | none => rw [hr] at h3; cases h3
          | some target =>
            rw [hr] at h3
            exact ⟨ver, nm, k, t, s, target, rfl, hn, hs, rfl, h3⟩

/-- The state with the reference a formation makes. -/
def withRef (st : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (ver : String) : State σ :=
  st.addValue name
    (.ref [{ cond := [], root, ver, path := path.canonical st.canon, projection := st.projectionOf root }]) ty

theorem form_none_eq {st : State σ} {name root : String} {path : SPath} {ty : σ.Ty} {ver : String}
    (hv : st.rootVer root = some ver) :
    st.perform (.form name root path ty none) = withRef st name root path ty ver := by
  show st.formRef name root path ty none = _
  unfold State.formRef
  rw [hv]
  rfl

theorem form_some_eq {st : State σ} {name root : String} {path : SPath} {ty : σ.Ty} {ver : String} {e : Term}
    (hv : st.rootVer root = some ver) :
    st.perform (.form name root path ty (some e)) =
      (((withRef st name root path ty ver).readPlace (st.formationTarget name) root path).measureRead
        (((withRef st name root path ty ver).readPlace (st.formationTarget name) root path).unused
          ("length " ++ name)) (st.formationTarget name) "len").addFact s!"{name}:formation" []
        (.rel (.cmp .eq (.name (((withRef st name root path ty ver).readPlace (st.formationTarget name)
          root path).unused ("length " ++ name))) e)) .formation := by
  show st.formRef name root path ty (some e) = _
  unfold State.formRef
  rw [hv]
  rfl

theorem form_none_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.form name root path ty none).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.form name root path ty none)) :
    ∃ u, CoversUnder σ (st.perform (.form name root path ty none)) a' u ∧
      ActOutput st (.form name root path ty none) v u := by
  obtain ⟨rfl, hn, _⟩ := htk
  have hf' : ((st.fresh name && st.referencePath root path ty) && true) = true := hf
  simp only [Bool.and_eq_true] at hf'
  obtain ⟨⟨hfr, hrp⟩, _⟩ := hf'
  obtain ⟨_, ver, _, _, _, _, _, hv, _⟩ := referencePath_spec hrp
  have hp := form_none_eq (name := name) (path := path) (ty := ty) hv
  have hw' := (perform_wf hT hl hw hf).2
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp] at hw' ⊢
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

/-- A node of a state is the node its name finds, where a state whose names
are distinct has every node of the first. -/
theorem node?_of_sub {S T : State σ} (hsub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (hT : noRepeat (T.nodes.map (·.name)) = true) {n : SNode σ} (hn : n ∈ S.nodes) : S.node? n.name = some n := by
  cases h : S.node? n.name with
  | none =>
    have h1 := has_of_mem hn
    unfold State.has at h1
    rw [h] at h1
    cases h1
  | some m =>
    have hm : m ∈ S.nodes := List.mem_of_find?_eq_some h
    have hname : m.name = n.name := name_of_node? h
    have h1 := node?_of_mem hT (hsub m hm)
    have h2 := node?_of_mem hT (hsub n hn)
    rw [hname, h2] at h1
    exact h1.symm

/-- A formation with an extent, by its steps: the reference (`w1`), the
read of its target (`s1`), the target's measured length (`M`) and the fact
that the length is the extent (`T`). -/
theorem formed_covers (hl : StateLaws σ) {st w1 s1 M T : State σ} {a : ArrivalAt σ} {v : SValuation}
    {name sel len id : String} {ty : σ.Ty} {svr : SVal} {e : Term} (hw : st.WellFormed = true)
    (hw' : T.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) (h1 : Kept st w1)
    (h1f : ∀ f ∈ w1.facts, f ∈ st.facts ∨ f.stated ∈ typeFacts σ name ty)
    (hr : (⟨name, .val svr, ty⟩ : SNode σ) ∈ w1.nodes) (h2 : ReadSpec w1 sel s1)
    (h3 : MeasureSpec s1 len sel "len" M)
    (h4 : T = M.addFact id [] (.rel (.cmp .eq (.name len) e)) .formation)
    {nx : SNode σ} (hnx : nx ∈ s1.nodes) (hname : nx.name = s1.canon sel) {svx : SVal} (hkx : nx.kind = .val svx)
    (hrc : (contentIn (evalAll σ v T) name).isSome = true)
    (hlc : (contentIn (evalAll σ v T) len).isSome = true)
    (he : ∀ wx z, contentIn (evalAll σ v T) nx.name = some (.owned wx) → σ.measure nx.ty "len" wx = some z →
      evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a.entry a.store a.history) e = some (.int z))
    (hc : CoversUnder σ st a v) : CoversUnder σ T a v := by
  have hTn : T.nodes = M.nodes := by rw [h4, addFact_nodes]
  have hTa : T.aliases = M.aliases := by rw [h4, addFact_aliases]
  have hMT : ∀ n ∈ M.nodes, n ∈ T.nodes := fun n hn => by rw [hTn]; exact hn
  have hsT : ∀ n ∈ s1.nodes, n ∈ T.nodes := fun n hn => hMT n (h3.sub n hn)
  have hdist := (wf_parts hw').1
  have hxT := hsT nx hnx
  have htyx : s1.tyOf (s1.canon sel) = some nx.ty := by
    rw [← hname]
    unfold State.tyOf
    rw [node?_of_sub hsT hdist hnx]
    rfl
  have hm : (⟨len, .val (.measure nx.name "len"), σ.int 64 false⟩ : SNode σ) ∈ T.nodes := by
    rw [hname]
    exact hMT _ (h3.made _ htyx)
  have htyT : T.tyOf nx.name = some nx.ty := tyOf_of_mem hdist hxT
  obtain ⟨wx, ty', z, hx, hty', hz, hh⟩ := measure_content hw' hm hlc
  rw [htyT] at hty'
  cases hty'
  have hxs : (contentIn (evalAll σ v T) nx.name).isSome = true := by rw [hx]; rfl
  have hk : Kept st T := by
    rw [h4]
    exact ((h1.trans h2.kept).trans h3.kept).trans (addFact_kept _ _ _ _ _ _)
  refine kept_covers hw hw' hsub hk (fun f hf => ?_) hc
  rw [h4] at hf
  rcases addFact_mem M id [] _ _ none hf with hf | hf
  · rcases h3.facts f hf with hf | ⟨ty2, hty2, hf⟩
    · rcases h2.facts f hf with hf | ⟨n, hn, ⟨sv, hkn⟩, hnn, hf⟩
      · rcases h1f f hf with hf | hf
        · exact Or.inl hf
        · exact Or.inr (typeFact_true hl hw' a (hsT _ (h2.sub _ hr)) rfl hrc hf)
      · refine Or.inr (typeFact_true hl hw' a (hsT n hn) hkn ?_ hf)
        rw [hnn, ← hname]
        exact hxs
    · rw [htyx] at hty2
      cases hty2
      rw [← hname, ← termOf_of_nodes hTn hTa] at hf
      exact Or.inr (measure_facts_true hl hw' a hxT hkx htyT hm hlc hf)
  · subst hf
    refine Or.inr (relFact_true rfl (by simp) (evalRel_eq (z := z) ?_ (he wx z hx hz)))
    exact evalVal_node hw' hm rfl hh a.entry a.store a.history

theorem has_of_node? {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) : st.has x = true := by
  unfold State.has
  rw [h]
  rfl

theorem form_some_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} {ty : σ.Ty} {e : Term} (hw : st.WellFormed = true)
    (hf : (Act.form name root path ty (some e)).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.form name root path ty (some e))) :
    ∃ u, CoversUnder σ (st.perform (.form name root path ty (some e))) a' u ∧
      ActOutput st (.form name root path ty (some e)) v u := by
  obtain ⟨rfl, hn, _, hext, _, hread⟩ := htk
  have hf' : ((st.fresh name && st.referencePath root path ty) && st.termReadsValues e) = true := hf
  simp only [Bool.and_eq_true] at hf'
  obtain ⟨⟨hfr, hrp⟩, hev⟩ := hf'
  obtain ⟨hidx, ver, nm, kver, t, s, target, hv, hnode, hpt, href, hsame⟩ := referencePath_spec hrp
  have hst : s = target := hl.same_ty _ _ hsame
  subst hst
  have hhas := (fresh_parts hfr).1
  have hverH : st.has ver = true := has_of_node? hnode
  have hwT := perform_wf hT hl hw hf
  have hf0 : (Act.form name root path ty none).formedIn st = true := by
    show ((st.fresh name && st.referencePath root path ty) && true) = true
    rw [hfr, hrp]
    rfl
  have hw1 := (perform_wf hT hl hw hf0).2
  rw [form_none_eq hv] at hw1
  have hsub1 : ∀ n ∈ st.nodes, n ∈ (withRef st name root path ty ver).nodes := (addValue_keeps st name _ ty).1
  have hk1 : Kept st (withRef st name root path ty ver) := addValue_kept st name _ ty (fresh_ne_entry hfr)
  obtain ⟨hs1, hs2, hs3⟩ : st.formationTarget name ∉ [name] ∧ st.has (st.formationTarget name) = false ∧
      st.aliases.lookup (st.formationTarget name) = none := unused_apart st ("target " ++ name) [name]
  have hsel : (withRef st name root path ty ver).has (st.formationTarget name) = false := by
    cases h : (withRef st name root path ty ver).has (st.formationTarget name) with
    | false => rfl
    | true =>
      rcases addValue_has h with h | h
      · exact absurd (List.mem_singleton.2 h) hs1
      · rw [hs2] at h
        cases h
  have hsal : (withRef st name root path ty ver).aliases.lookup (st.formationTarget name) = none := by
    unfold withRef
    rw [addValue_aliases]
    exact hs3
  have hr1 := readable_of_wf hw1
  have hv1 : (withRef st name root path ty ver).rootVer root = some ver := by
    unfold withRef
    rw [addValue_rootVer]
    exact hv
  have hty1 : ((withRef st name root path ty ver).tyOf ver).bind (fun t => pathTy σ t path) = some s := by
    rw [tyOf_cases hw hw1 hsub1 (Or.inl hverH)]
    unfold State.tyOf
    rw [hnode]
    exact hpt
  have hcan : (withRef st name root path ty ver).canon = st.canon := by
    funext y
    exact addValue_canon st name _ ty y
  have hspec1 := readPlace_spec hl hr1 hsel hsal (target_ne_entry st name) root path
  obtain ⟨nx, hnx, hxname, hxty, ⟨svx, hkx⟩, hxread⟩ := readPlace_found hl hr1 hsel hsal hv1 hty1
  obtain ⟨svr, hrT⟩ : ∃ svr, (⟨name, .val svr, ty⟩ : SNode σ) ∈ (withRef st name root path ty ver).nodes := by
    unfold withRef
    rw [addValue_new_nodes st name _ ty hhas]
    exact ⟨_, List.mem_cons_self⟩
  have hf1 : ∀ f ∈ (withRef st name root path ty ver).facts, f ∈ st.facts ∨ f.stated ∈ typeFacts σ name ty := by
    intro f hm
    rcases addValue_facts_mem st name _ ty hm with h | ⟨_, _, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hperf := form_some_eq (name := name) (path := path) (ty := ty) (e := e) hv
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hw' := hwT.2
  have hsub := hwT.1.1.1
  unfold NewNodesTaken at hn
  have hread' : (false || (st.formal? root).isNone ||
      sameHeld (contentIn (evalAll σ v (st.perform (.form name root path ty (some e))))
        ((st.perform (.form name root path ty (some e))).canon (st.formationTarget name)))
        ((formalPlace σ st v a' root path).bind a'.store.get?)) = true := hread
  generalize st.perform (.form name root path ty (some e)) = T at hn hw' hsub hread' hperf ⊢
  generalize withRef st name root path ty ver = w1 at *
  generalize w1.readPlace (st.formationTarget name) root path = s1 at *
  obtain ⟨_, hl2, _⟩ := unused_apart s1 ("length " ++ name) []
  have hspec2 := measureRead_spec s1 (s1.unused ("length " ++ name)) (st.formationTarget name) "len" hl2
    (length_ne_entry s1 name)
  generalize s1.unused ("length " ++ name) = len at *
  generalize s1.measureRead len (st.formationTarget name) "len" = M at *
  have hTn : T.nodes = M.nodes := by rw [hperf, addFact_nodes]
  have hTa : T.aliases = M.aliases := by rw [hperf, addFact_aliases]
  have hsT : ∀ n ∈ s1.nodes, n ∈ T.nodes := fun n hm => by rw [hTn]; exact hspec2.sub n hm
  have hdist := (wf_parts hw').1
  have htyx : s1.tyOf (s1.canon (st.formationTarget name)) = some nx.ty := by
    rw [← hxname]
    unfold State.tyOf
    rw [node?_of_sub hsT hdist hnx]
    rfl
  have hlenT : (⟨len, .val (.measure (s1.canon (st.formationTarget name)) "len"), σ.int 64 false⟩ : SNode σ) ∈
      T.nodes := by
    rw [hTn]
    exact hspec2.made _ htyx
  have hlenH : st.has len = false := by
    cases h : st.has len with
    | false => rfl
    | true =>
      rw [has_of_sub (fun n hm => hspec1.sub n (hsub1 n hm)) h] at hl2
      cases hl2
  refine formed_covers hl hw hw' hsub hk1 hf1 hrT hspec1 hspec2 hperf hnx hxname hkx
    (hn _ (hsT _ (hspec1.sub _ hrT)) hhas).1 (hn _ hlenT hlenH).1 (fun wx z hx hz => ?_) hc
  obtain ⟨target, q, w, k, htarget, hplace, hformal, hget, hmeasure, heval⟩ := extentAt_spec hext
  rw [href] at htarget
  cases htarget
  have hwx : wx = w := by
    cases hfm : st.formal? root with
    | some d =>
      rw [hfm] at hread'
      have h1 := sameHeld_eq (show sameHeld _ _ = true from hread')
      have hcT : T.canon (st.formationTarget name) = nx.name := by
        rw [canon_of_aliases hTa, hspec2.canon, hxname]
      rw [hcT, hx, hformal (by rw [hfm]; rfl)] at h1
      have h2 : some (Held.owned wx) = a'.store.get? q := h1
      rw [hget] at h2
      cases h2
      rfl
    | none =>
      have h1 := hxread (by rw [hk1.formal? root]; exact hfm)
      rw [hcan] at h1
      have h2 := holdsRead_content hw' (hsT nx hnx) (holdsRead_sub hsT h1) hx
      have hsubs : ∀ x ∈ SPath.subscripts (path.canonical st.canon), st.has x = true := by
        intro x hxm
        rw [subscripts_canonical] at hxm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxm
        exact has_of_isVal (List.all_eq_true.1 hidx y hy)
      rw [readContent_sub v hw hw' hsub hverH hsubs, ordinary_read hc hv hfm hplace hget] at h2
      cases h2
      rfl
  subst hwx
  rw [hxty, hmeasure] at hz
  cases hz
  exact evalVal_sub v hw hw' hsub hev a'.entry a'.store a'.history heval

/-! ### A range reference's formation -/

theorem rangeAt_spec {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name length root : String} {path : SPath}
    {ty : σ.Ty} {selector : Capture} {extent : Term}
    (h : rangeAt σ st v a name length root path ty selector extent = true) :
    ∃ n : Nat, v.own length = some (.owned (.int 64 false (Int.ofNat n))) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) extent =
        some (Int.ofNat n) := by
  unfold rangeAt at h
  dsimp only [Id.run, pure, bind] at h
  repeat' first
    | (cases h; done)
    | split at h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, sameHeld_eq h.1.2, h.2⟩

theorem formRange_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (hw : st.WellFormed = true) (hf : (Act.formRange name len root path ty sel e).formedIn st = true)
    (hc : CoversUnder σ st a v) (htk : ActTaken σ st v a a' (.formRange name len root path ty sel e)) :
    ∃ u, CoversUnder σ (st.perform (.formRange name len root path ty sel e)) a' u ∧
      ActOutput st (.formRange name len root path ty sel e) v u := by
  obtain ⟨rfl, hn, _, hrange⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1.1.1.1.1
  have hfl : st.fresh len = true := hf'.1.1.1.1.1.2
  have hne : name ≠ len := bne_iff_ne.1 hf'.1.1.1.1.2
  have hev : st.termReadsValues e = true := hf'.1.2
  have hwT := perform_wf hT hl hw hf
  have hw' := hwT.2
  have hsub := hwT.1.1.1
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  unfold NewNodesTaken at hn
  cases hv : st.rootVer root with
  | none =>
    have hp : st.perform (.formRange name len root path ty sel e) = st := by
      show st.formRange name len root path ty sel e = st
      unfold State.formRange
      rw [hv]
    rw [hp]
    exact hc
  | some ver =>
    obtain ⟨svr, hp⟩ : ∃ svr, st.perform (.formRange name len root path ty sel e) =
        ((st.addValue name svr ty).addValue len .own (σ.int 64 false)).addFact s!"{name}:formation" []
          (.rel (.cmp .eq (.name len) e)) .formation := by
      show ∃ svr, st.formRange name len root path ty sel e = _
      unfold State.formRange
      rw [hv]
      exact ⟨_, rfl⟩
    generalize st.perform (.formRange name len root path ty sel e) = T at hn hw' hsub hp ⊢
    have hlen1 : (st.addValue name svr ty).has len = false := by
      cases h : (st.addValue name svr ty).has len with
      | false => rfl
      | true =>
        rcases addValue_has h with h | h
        · exact absurd h.symm hne
        · rw [(fresh_parts hfl).1] at h
          cases h
    have hTn : T.nodes = ⟨len, .val .own, σ.int 64 false⟩ :: ⟨name, .val svr, ty⟩ :: st.nodes := by
      rw [hp, addFact_nodes, addValue_new_nodes _ _ _ _ hlen1, addValue_new_nodes _ _ _ _ (fresh_parts hfr).1]
    have hnT : (⟨name, .val svr, ty⟩ : SNode σ) ∈ T.nodes := by
      rw [hTn]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have hlT : (⟨len, .val .own, σ.int 64 false⟩ : SNode σ) ∈ T.nodes := by
      rw [hTn]
      exact List.mem_cons_self
    have hnc := (hn _ hnT (fresh_parts hfr).1).1
    have hlc := (hn _ hlT (fresh_parts hfl).1).1
    have hk : Kept st T := by
      rw [hp]
      exact ((addValue_kept st name svr ty (fresh_ne_entry hfr)).trans
        (addValue_kept _ len .own (σ.int 64 false) (fresh_ne_entry hfl))).trans (addFact_kept _ _ _ _ _ _)
    refine kept_covers hw hw' hsub hk (fun f hm => ?_) hc
    rw [hp] at hm
    rcases addFact_mem _ _ [] _ _ none hm with hm | hm
    · rcases addValue_facts_mem _ _ _ _ hm with hm | ⟨_, _, _, hm⟩
      · rcases addValue_facts_mem _ _ _ _ hm with hm | ⟨_, _, _, hm⟩
        · exact Or.inl hm
        · exact Or.inr (typeFact_true hl hw' a' hnT rfl hnc hm)
      · exact Or.inr (typeFact_true hl hw' a' hlT rfl hlc hm)
    · subst hm
      obtain ⟨n, hown, heval⟩ := rangeAt_spec hrange
      obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 hlc
      have hcont : v.own len = some h0 := val_content hw' hlT rfl hh0
      rw [hown] at hcont
      cases hcont
      refine Or.inr (relFact_true rfl (by simp) (evalRel_eq (z := Int.ofNat n) ?_
        (evalVal_sub v hw hw' hsub hev a'.entry a'.store a'.history heval)))
      exact evalVal_node hw' hlT rfl hh0 a'.entry a'.store a'.history

/-! ### A payload binder's referent -/

theorem payloadRef_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name s vn f : String} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.payloadRef name s vn f ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.payloadRef name s vn f ty)) :
    ∃ u, CoversUnder σ (st.perform (.payloadRef name s vn f ty)) a' u ∧
      ActOutput st (.payloadRef name s vn f ty) v u := by
  obtain ⟨rfl, hn, _⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1.1
  obtain ⟨sv, hp⟩ : ∃ sv, st.perform (.payloadRef name s vn f ty) = st.addValue name sv ty := ⟨_, rfl⟩
  have hw' := (perform_wf hT hl hw hf).2
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp] at hw' ⊢
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

/-! ### A constant's read -/

theorem constVersion_made (k : String) : State.madeByTransfer (State.constVersion k) = true := by
  have h : (State.constVersion k).startsWith "K " = true := by
    rw [State.constVersion, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  unfold State.madeByTransfer
  simp [h]

theorem constVersion_ne_entry (k y : String) : State.constVersion k ≠ entryVerName y := by
  intro he
  have h1 : (State.constVersion k).toList = (entryVerName y).toList := congrArg String.toList he
  have h2 : "K ".toList = ['K', ' '] := by decide
  have h3 : "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] := by decide
  rw [State.constVersion, entryVerName, String.toList_append, String.toList_append, h2, h3] at h1
  exact absurd (List.cons.inj h1).1 (by decide)

theorem constantFormed_spec {st : State σ} {k : String} (h : st.constantFormed k = true) :
    ∃ ty folded, σ.constant k = some (ty, folded) ∧ st.aliases.lookup (State.constVersion k) = none ∧
      st.has (entryVerName (State.constRootName k)) = false ∧
      (∀ ver, st.rootVer (State.constRootName k) = some ver → ver = State.constVersion k) ∧
      ((st.node? (State.constVersion k) = none ∧ st.rootVer (State.constRootName k) = none) ∨
        ∃ nm t, st.node? (State.constVersion k) = some ⟨nm, .ver .base, t⟩ ∧ σ.sameTy t ty = true) := by
  unfold State.constantFormed at h
  dsimp only at h
  cases hk : σ.constant k with
  | none => rw [hk] at h; cases h
  | some p =>
    obtain ⟨ty, folded⟩ := p
    rw [hk] at h
    have h' : (((st.aliases.lookup (State.constVersion k)).isNone &&
        !st.has (entryVerName (State.constRootName k))) &&
        (st.rootVer (State.constRootName k)).all (· == State.constVersion k) &&
        (match st.node? (State.constVersion k) with
        | none => (st.rootVer (State.constRootName k)).isNone
        | some ⟨_, .ver .base, actual⟩ => σ.sameTy actual ty
        | _ => false)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    refine ⟨ty, folded, rfl, lookup_none_of_isNone h1, by simpa using h2, fun ver hv => ?_, ?_⟩
    · rw [hv] at h3
      exact beq_iff_eq.1 h3
    · cases hn : st.node? (State.constVersion k) with
      | none =>
        rw [hn] at h4
        exact Or.inl ⟨rfl, lookup_none_of_isNone h4⟩
      | some n =>
        obtain ⟨nm, kind, t⟩ := n
        rw [hn] at h4
        cases kind with
        | val _ => cases h4
        | ver u =>
          cases u with
          | base => exact Or.inr ⟨nm, t, rfl, h4⟩
          | _ => cases h4

/-- The state in which a constant's root is placed. -/
structure ConstSpec (st : State σ) (k : String) (ty : σ.Ty) (S : State σ) : Prop where
  node : (⟨State.constVersion k, .ver .base, ty⟩ : SNode σ) ∈ S.nodes
  sub : ∀ n ∈ st.nodes, n ∈ S.nodes
  nodes : ∀ n ∈ S.nodes, n ∈ st.nodes ∨ n = ⟨State.constVersion k, .ver .base, ty⟩
  distinct : noRepeat (S.nodes.map (·.name)) = true
  root : S.rootVer (State.constRootName k) = some (State.constVersion k)
  roots : ∀ q ∈ S.roots, q ∈ st.roots ∨ q = (State.constRootName k, State.constVersion k)
  aliases : S.aliases = st.aliases
  known : S.known = st.known
  names : S.names = st.names
  joins : S.joins = st.joins
  facts : S.facts = st.facts

theorem constRoot_spec (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {k : String} {ty : σ.Ty}
    {folded : Option Int} (hk : σ.constant k = some (ty, folded))
    (hroot : ∀ ver, st.rootVer (State.constRootName k) = some ver → ver = State.constVersion k)
    (hnode : (st.node? (State.constVersion k) = none ∧ st.rootVer (State.constRootName k) = none) ∨
      ∃ nm t, st.node? (State.constVersion k) = some ⟨nm, .ver .base, t⟩ ∧ σ.sameTy t ty = true) :
    ConstSpec st k ty (st.constRoot k) := by
  have hold : ∀ nm t, st.node? (State.constVersion k) = some ⟨nm, .ver .base, t⟩ → σ.sameTy t ty = true →
      (⟨State.constVersion k, .ver .base, ty⟩ : SNode σ) ∈ st.nodes := by
    intro nm t h1 h2
    have h3 : nm = State.constVersion k := name_of_node? h1
    have h4 := List.mem_of_find?_eq_some h1
    rw [h3, hl.same_ty _ _ h2] at h4
    exact h4
  cases hv : st.rootVer (State.constRootName k) with
  | some ver =>
    have he : st.constRoot k = st := by
      unfold State.constRoot
      dsimp only
      rw [hv, hk]
    rw [he]
    have h1 := hroot ver hv
    subst h1
    rcases hnode with ⟨_, h⟩ | ⟨nm, t, h1, h2⟩
    · rw [hv] at h
      cases h
    · exact ⟨hold nm t h1 h2, fun _ hn => hn, fun n hn => Or.inl hn, (wf_parts hw).1, hv,
        fun q hq => Or.inl hq, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    have he : st.constRoot k =
        (st.addNode (State.constVersion k) (.ver .base) ty).setRoot (State.constRootName k) (State.constVersion k) := by
      unfold State.constRoot
      dsimp only
      rw [hv, hk]
    rw [he]
    have hroots : ∀ q ∈ ((st.addNode (State.constVersion k) (.ver .base) ty).setRoot (State.constRootName k)
        (State.constVersion k)).roots, q ∈ st.roots ∨ q = (State.constRootName k, State.constVersion k) := by
      intro q hq
      have hq' : q ∈ (State.constRootName k, State.constVersion k) ::
        (st.addNode (State.constVersion k) (.ver .base) ty).roots.filter (·.1 != State.constRootName k) := hq
      rcases List.mem_cons.1 hq' with h | h
      · exact Or.inr h
      · have h1 := (List.mem_filter.1 h).1
        rw [addNode_roots] at h1
        exact Or.inl h1
    have hknown : (st.addNode (State.constVersion k) (.ver .base) ty).known = st.known ∧
        (st.addNode (State.constVersion k) (.ver .base) ty).names = st.names := by
      unfold State.addNode
      split <;> exact ⟨rfl, rfl⟩
    rcases hnode with ⟨h, _⟩ | ⟨nm, t, h1, h2⟩
    · have hhas : st.has (State.constVersion k) = false := by
        unfold State.has
        rw [h]
        rfl
      have hnodes := addNode_nodes st (State.constVersion k) (.ver .base) ty hhas
      refine ⟨?_, addNode_keeps _ _ _ _, fun n hn => ?_, ?_, setRoot_rootVer_self _ _ _, hroots,
        addNode_aliases _ _ _ _, hknown.1, hknown.2, addNode_joins _ _ _ _, addNode_facts _ _ _ _⟩
      · rw [setRoot_nodes, hnodes]
        exact List.mem_cons_self
      · rw [setRoot_nodes, hnodes] at hn
        rcases List.mem_cons.1 hn with hn | hn
        · exact Or.inr hn
        · exact Or.inl hn
      · rw [setRoot_nodes, hnodes]
        show (!(st.nodes.map (·.name)).contains (State.constVersion k) && noRepeat (st.nodes.map (·.name))) = true
        rw [(wf_parts hw).1]
        cases hcon : (st.nodes.map (·.name)).contains (State.constVersion k) with
        | false => rfl
        | true =>
          obtain ⟨n, hn, hname⟩ := List.mem_map.1 (List.contains_iff_mem.1 hcon)
          have h1 := has_of_mem hn
          rw [show n.name = State.constVersion k from hname, hhas] at h1
          cases h1
    · have hnodes : (st.addNode (State.constVersion k) (.ver .base) ty).nodes = st.nodes := by
        rw [addNode_of_has _ _ _ _ (has_of_node? h1)]
      refine ⟨?_, addNode_keeps _ _ _ _, fun n hn => ?_, ?_, setRoot_rootVer_self _ _ _, hroots,
        addNode_aliases _ _ _ _, hknown.1, hknown.2, addNode_joins _ _ _ _, addNode_facts _ _ _ _⟩
      · rw [setRoot_nodes, hnodes]
        exact hold nm t h1 h2
      · rw [setRoot_nodes, hnodes] at hn
        exact Or.inl hn
      · rw [setRoot_nodes, hnodes]
        exact (wf_parts hw).1

/-- What the bounds of a constant add to the state of its read. -/
structure BoundSpec (k name : String) (S T : State σ) : Prop where
  nodes : T.nodes = S.nodes
  aliases : T.aliases = S.aliases
  kept : Kept S T
  facts : ∀ f ∈ T.facts, f ∈ S.facts ∨ ∃ lo hi, σ.constBounds k = some (lo, hi) ∧ f.source = .constant ∧
    (f.stated = .rel (.cmp .le (.lit 128 true lo) (.name (S.canon name))) ∨
      f.stated = .rel (.cmp .le (.name (S.canon name)) (.lit 128 true hi)))

theorem constRead_spec (st : State σ) (name k : String) :
    BoundSpec k name ((st.constRoot k).readInto name (State.constRootName k) []) (st.constRead name k) := by
  unfold State.constRead
  dsimp only
  split
  · next lo hi hb =>
    refine ⟨by rw [addFact_nodes, addFact_nodes], by rw [addFact_aliases, addFact_aliases],
      (addFact_kept _ _ _ _ _ _).trans (addFact_kept _ _ _ _ _ _), fun f hf => ?_⟩
    rcases addFact_mem _ _ [] _ _ none hf with hf | hf
    · rcases addFact_mem _ _ [] _ _ none hf with hf | hf
      · exact Or.inl hf
      · subst hf
        exact Or.inr ⟨lo, hi, hb, rfl, Or.inl rfl⟩
    · subst hf
      exact Or.inr ⟨lo, hi, hb, rfl, Or.inr rfl⟩
  · exact ⟨rfl, rfl, Kept.refl _, fun _ h => Or.inl h⟩

theorem constant_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name k : String} (hw : st.WellFormed = true)
    (hf : (Act.constant name k : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.constant name k)) :
    ∃ u, CoversUnder σ (st.perform (.constant name k)) a' u ∧ ActOutput st (.constant name k) v u := by
  obtain ⟨rfl, _, p, w, tyk, folded, hplace, hget, hbase, hk, htyped, hfold⟩ := htk
  have hf' : (st.fresh name && st.constantFormed k) = true := hf
  rw [Bool.and_eq_true] at hf'
  obtain ⟨hfr, hcf⟩ := hf'
  obtain ⟨ty, folded', hk', hal, hentry, hroot, hnode⟩ := constantFormed_spec hcf
  rw [hk] at hk'
  cases hk'
  have hS := constRoot_spec hl hw hk hroot hnode
  have hwT := perform_wf hT hl hw hf
  have hw' := hwT.2
  have hsub := hwT.1.1.1
  have hB : BoundSpec k name ((st.constRoot k).readInto name (State.constRootName k) [])
    (st.perform (.constant name k)) := constRead_spec st name k
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  generalize st.perform (.constant name k) = T at hw' hsub hB ⊢
  generalize st.constRoot k = S at hS hB
  have hformal : S.formal? (State.constRootName k) = none := by
    unfold State.formal?
    rw [hS.known, hS.names]
    split
    · rfl
    · cases hd : st.known.lookup (State.constRootName k) with
      | none => rfl
      | some d =>
        have h1 := (wf_known hw _ (mem_of_lookup _ hd)).1
        have h2 : st.has (entryVerName (State.constRootName k)) = true := by
          unfold State.isVer at h1
          unfold State.has
          cases hn : st.node? (entryVerName (State.constRootName k)) with
          | none =>
            rw [show st.node? (entryVerName (State.constRootName k, d).1) = none from hn] at h1
            cases h1
          | some _ => rfl
        rw [hentry] at h2
        cases h2
  have hread : S.readInto name (State.constRootName k) [] = S.readVer name (State.constVersion k) [] := by
    have hpr : S.projectionOf (State.constRootName k) = none := by
      unfold State.projectionOf
      rw [hformal]
      rfl
    unfold State.readInto
    rw [hS.root]
    dsimp only
    rw [hpr]
  rw [hread] at hB
  have hnameV : name ≠ State.constVersion k := by
    intro he
    have h1 := (fresh_parts hfr).2.2.1
    rw [he, constVersion_made] at h1
    cases h1
  have hShas : S.has name = false := by
    cases h : S.has name with
    | false => rfl
    | true =>
      obtain ⟨n, hn, hname⟩ := node_of_has h
      rcases hS.nodes n hn with h1 | h1
      · have h2 := has_of_mem h1
        rw [hname, (fresh_parts hfr).1] at h2
        cases h2
      · rw [h1] at hname
        exact absurd hname.symm hnameV
  have hSal : S.aliases.lookup name = none := by
    rw [hS.aliases]
    exact fresh_alias hfr
  have hSr : Readable S := by
    refine ⟨fun n hn => ?_, fun ver nm y t h => ?_, hS.distinct⟩
    · rw [canon_of_aliases hS.aliases]
      rcases hS.nodes n hn with h1 | h1
      · exact wf_canon hw n h1
      · subst h1
        unfold State.canon
        rw [hal]
        rfl
    · rcases hS.nodes _ (List.mem_of_find?_eq_some h) with h1 | h1
      · obtain ⟨n, hn, h2, h3⟩ := wf_value hw h1
        exact ⟨n, hS.sub n hn, h2, h3⟩
      · cases h1
  have hne := fresh_ne_entry hfr
  have hR := readVer_spec hl hSr hShas hSal hne (State.constVersion k) []
  have hty : (S.tyOf (State.constVersion k)).bind
      (fun t => pathTy σ t (SPath.canonical [] S.canon)) = some tyk := by
    rw [tyOf_of_mem hS.distinct hS.node]
    rfl
  obtain ⟨nx, hnx, hxname, hxty, ⟨svx, hkx⟩, hxread⟩ := readVer_found hl hSr hShas hSal hty
  generalize S.readVer name (State.constVersion k) [] = R at *
  have hRT : ∀ n ∈ R.nodes, n ∈ T.nodes := fun n hn => by rw [hB.nodes]; exact hn
  have hvT := hRT _ (hR.sub _ hS.node)
  have hver : contentIn (evalAll σ v T) (State.constVersion k) = some (.owned w) := by
    have h1 := node_content hw' v hvT
    have h2 : evalNode σ v (evalAll σ v T) T.tyOf ⟨State.constVersion k, .ver .base, tyk⟩ =
      (v.base (State.constVersion k)).map Held.owned := rfl
    rw [h2, hbase] at h1
    exact h1
  have hx : contentIn (evalAll σ v T) nx.name = some (.owned w) := by
    rcases hxread with h | ⟨_, m, hm, hmn, hmk⟩
    · rw [node_content hw' v (hRT nx hnx), evalNode_val h]
      have h1 : nodeContent σ v (evalAll σ v T) T.tyOf nx = some (.owned w) := by
        obtain ⟨nm, kind, t⟩ := nx
        cases h
        exact hver
      rw [h1]
      refine filter_some_of ?_
      rw [hxty]
      exact inTypeRange_of_typedHeld htyped
    · have h1 := node?_of_mem (wf_parts hw').1 (hRT m hm)
      have h2 := node?_of_mem (wf_parts hw').1 hvT
      rw [hmn] at h1
      have h3 : some m = some (⟨State.constVersion k, .ver .base, tyk⟩ : SNode σ) := h1.symm.trans h2
      cases h3
      cases hmk
  have hentryT : ∀ x, T.has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x h
    obtain ⟨n, hn, hname⟩ := node_of_has (hR.kept.entry x (hB.kept.entry x h))
    rcases hS.nodes n hn with h1 | h1
    · rw [← hname]
      exact has_of_mem h1
    · rw [h1] at hname
      exact absurd hname (constVersion_ne_entry k x)
  have hknown : T.known = st.known := (hB.kept.known.trans hR.kept.known).trans hS.known
  have hnames : T.names = st.names := (hB.kept.names.trans hR.kept.names).trans hS.names
  refine coversUnder_grow hw hw' hsub ((hB.kept.joins.trans hR.kept.joins).trans hS.joins) (fun q hq => ?_)
    (fun f hf => ?_) hc
  · rw [hB.kept.roots, hR.kept.roots] at hq
    rcases hS.roots q hq with h | h
    · obtain ⟨p', hp', hag⟩ := hc.2.2.2.1 q h
      exact ⟨p', hp', rootAgreement_grow v hw hw' hsub hknown hnames hentryT h hag⟩
    · subst h
      refine ⟨p, hplace, ?_⟩
      have hformalT : T.formal? (State.constRootName k) = none := by
        rw [hB.kept.formal?, hR.kept.formal?]
        exact hformal
      unfold RootAgreement
      dsimp only
      rw [hformalT]
      refine ⟨by rw [hget, hver], fun h ty' h1 h2 => ?_, fun h => ?_⟩
      · rw [hget] at h1
        cases h1
        rw [tyOf_of_mem (wf_parts hw').1 hvT] at h2
        cases h2
        exact htyped
      · rw [hentryT _ h] at hentry
        cases hentry
  · have hxs : (contentIn (evalAll σ v T) nx.name).isSome = true := by rw [hx]; rfl
    rcases hB.facts f hf with h | ⟨lo, hi, hb, hsrc, h⟩
    · rcases hR.facts f h with h | ⟨n, hn, ⟨sv, hkn⟩, hnn, h⟩
      · rw [hS.facts] at h
        exact Or.inl h
      · refine Or.inr (typeFact_true hl hw' a' (hRT n hn) hkn ?_ h)
        rw [hnn, ← hxname]
        exact hxs
    · obtain ⟨ty', z, hk2, hlo, hhi⟩ := hl.const_bounds k lo hi hb
      rw [hk] at hk2
      cases hk2
      obtain ⟨b, sg, hwz⟩ := hfold z rfl
      subst hwz
      have hval := evalVal_node hw' (hRT nx hnx) hkx hx a'.entry a'.store a'.history
      have hval' : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a'.entry a'.store a'.history)
        (.name nx.name) = some (.int z) := hval
      rw [← hxname] at h
      rcases h with h | h
      · refine Or.inr (relFact_true h (by rw [hsrc]; decide) ?_)
        have hlit : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a'.entry a'.store a'.history)
          (.lit 128 true lo) = some (.int lo) := by simp [evalVal]
        simp [evalRel, hlit, hval', Cmp.eval, hlo]
      · refine Or.inr (relFact_true h (by rw [hsrc]; decide) ?_)
        have hlit : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a'.entry a'.store a'.history)
          (.lit 128 true hi) = some (.int hi) := by simp [evalVal]
        simp [evalRel, hlit, hval', Cmp.eval, hhi]

/-- The acts that make values keep a covered arrival covered, from the
statement that every transfer extends the state it is applied to. -/
theorem valueActsCovered (hT : TransfersExtend) : ValueActsCovered := by
  intro σ st a a' v act hl hw hf hc hact htk
  rcases hact with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, e, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact lit_covered hT hl hw hf hc htk
  · exact read_covered hT hl hw hf hc htk
  · exact readThrough_covered hT hl hw hf hc htk
  · exact row_covered hT hl hw hf hc htk
  · exact measure_covered hT hl hw hf hc htk
  · exact constant_covered hT hl hw hf hc htk
  · exact own_covered hT hl hw hf hc htk
  · cases e with
    | none => exact form_none_covered hT hl hw hf hc htk
    | some e => exact form_some_covered hT hl hw hf hc htk
  · exact formRange_covered hT hl hw hf hc htk
  · exact payloadRef_covered hT hl hw hf hc htk

end ValueActs
end StateProof
end Kernel
