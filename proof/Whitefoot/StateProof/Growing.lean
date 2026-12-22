import Whitefoot.StateProof.Basics

/-!
# Growing a state by values and their types' facts (shared by pieces of part L8's proofs)

A step that makes a value adds nodes newest first and facts at the end, and
keeps the roots, joins, formals, names and the arrival. These lemmas carry a
covering to the larger state (`kept_covers`), say what a read of a version
adds (`readVer_spec`) and what it holds (`holdsRead_content`), and give the
names `State.unused` makes. No lemma names a transfer's caller.
-/

namespace Kernel
namespace StateProof
namespace Growing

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

theorem Kept.projectionOf {st st' : State σ} (h : Kept st st') (r : String) :
    st'.projectionOf r = st.projectionOf r := by
  unfold State.projectionOf
  rw [h.formal? r]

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

/-! ### New facts that hold -/

/-- What a fact needs to hold in a state under a valuation (`FactsHold`). -/
def FactTrue (st : State σ) (a : ArrivalAt σ) (v : SValuation) (fact : Fact) : Prop :=
  v.holds fact.cond = true →
    (fact.Selected (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st.isVal x = true →
      (contentIn (evalAll σ v st) x).isSome = true)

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
  rcases orElse_cases h with h | h
  · split at h
    · next nm y t hnode =>
      split at h
      · next hsame =>
        have hyx : y = x := Option.some.inj h
        subst hyx
        obtain ⟨n, hn, hname, sv, hk⟩ := hr.value _ _ _ _ hnode
        refine ⟨n, hn, hname, ?_, ⟨sv, hk⟩, Or.inr ⟨rfl, ⟨nm, .ver (.value y), t⟩, List.mem_of_find?_eq_some hnode,
          ?_, by rw [hname]⟩⟩
        · rw [← hname, tyOf_of_mem hr.distinct hn] at hsame
          exact hl.same_ty _ _ hsame
        · have h1 := List.find?_some hnode
          exact beq_iff_eq.1 h1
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
      dsimp only at hprop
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

end Growing
end StateProof
end Kernel
