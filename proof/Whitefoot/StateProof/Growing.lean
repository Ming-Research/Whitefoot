module

public import Whitefoot.StateProof.Beside

/-!
# Growing a state by values and their types' facts (shared by pieces of part L8's proofs)

A step that makes a value adds nodes newest first and facts at the end, and
keeps the roots, joins, formals, names and the arrival. These lemmas carry a
covering to the larger state (`kept_covers`), say what a read of a version
adds (`readVer_spec`) and what it holds (`holdsRead_link`), and give the
names `State.unused` makes. No lemma names a transfer's caller.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Growing

variable {σ : StateSetting}

/-- Only a checked occurrence without a frame default can use another base. -/
theorem scalarBase_cases (st : State σ) (y m : String) :
    st.scalarBase y m = y ∨ ∃ x ty,
      (⟨y, .val (.checkedMeasure x (st.scalarBase y m) m), ty⟩ : SNode σ) ∈ st.nodes ∧
      defaultHeld σ ty = none ∧ st.isVal (st.scalarBase y m) = true := by
  unfold State.scalarBase
  split
  · next nm x selected label ty hnode =>
    split
    · next checks =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checks
      obtain ⟨⟨⟨rfl, hd⟩, hv⟩, _⟩ := checks
      obtain ⟨mem, eq⟩ := node?_mem hnode
      change nm = y at eq
      subst nm
      exact .inr ⟨x, ty, mem, hd, hv⟩
    · exact .inl rfl
  · exact .inl rfl

/-- The version a check reads has the observation's type. -/
theorem scalarBase_type {st : State σ} {y m : String} (ne : st.scalarBase y m ≠ y) :
    ∃ ty, st.tyOf y = some ty ∧ (st.tyOf (st.scalarBase y m)).any (σ.sameTy ty) = true := by
  unfold State.scalarBase at ne ⊢
  split at ne
  · next nm x selected label ty hnode =>
    split at ne
    · next checks =>
      refine ⟨ty, by unfold State.tyOf; rw [hnode]; rfl, ?_⟩
      rw [ite_eq_left checks]
      exact (Bool.and_eq_true_iff.1 checks).2
    · exact absurd rfl ne
  · exact absurd rfl ne

theorem has_of_node? {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) : st.has x = true := by
  unfold State.has
  rw [h]
  rfl

theorem has_of_sub {st st' : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String}
    (h : st.has y = true) : st'.has y = true := by
  obtain ⟨n, hn, rfl⟩ := node_of_has h
  exact has_of_mem (hsub n hn)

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
  exact ⟨h.1.1.2, h.1.2⟩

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

/-- A root is the same formal referent, or none, in states with the same
known referents and names. -/
theorem formal?_of_eq {st st' : State σ} (hknown : st'.known = st.known) (hnames : st'.names = st.names)
    (r : String) : st'.formal? r = st.formal? r := by
  unfold State.formal?
  rw [hknown, hnames]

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

/-- An old root keeps its agreement in a larger state where it is the same
formal referent or none in both, and where every entry version of the larger
state is one of the smaller. -/
theorem rootAgreement_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hentry : ∀ x, st'.has (entryVerName x) = true → st.has (entryVerName x) = true)
    {entry now : Store} {root ver : String} {p : Place} (hformal : st'.formal? root = st.formal? root)
    (hmem : (root, ver) ∈ st.roots)
    (h : RootAgreement st (evalAll σ v st) entry now root ver p) :
    RootAgreement st' (evalAll σ v st') entry now root ver p := by
  have hverV : st.isVer ver = true := wf_rootVer hw (root, ver) hmem
  have hver : st.has ver = true := by
    unfold State.isVer at hverV
    unfold State.has
    cases hn : st.node? ver with
    | none => rw [hn] at hverV; cases hverV
    | some _ => rfl
  exact rootAgreement_moved v hw hw' hsub hformal hentry
    (by rw [isVer_cases hw hw' hsub (Or.inl hver)]; exact hverV)
    (content_cases v hw hw' hsub (Or.inl hver)) (tyOf_cases hw hw' hsub (Or.inl hver)) h

/-- What a fact of a state needs to hold there under a valuation:
`NewFactHolds` of the complete fact, including its exit read. -/
def FactTrue (st : State σ) (a : ArrivalAt σ) (v : SValuation) (fact : Fact) : Prop :=
  NewFactHolds σ st a v fact

/-- A fact of the smaller state whose condition holds is true in the larger
one: it reads the same contents there. -/
theorem fact_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    {a : ArrivalAt σ} (hf : FactsHold σ st v a.entry a.store a.history) {fact : Fact} (hold : fact ∈ st.facts)
    (hc : v.holds fact.cond = true) :
    (fact.Selected (frameOf σ st' (evalAll σ v st') a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') a.entry a.store a.history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
      (contentIn (evalAll σ v st') x).isSome = true) ∧
    fact.exitDefined σ st' (evalAll σ v st') = true := by
  obtain ⟨h1, h2, exitOk⟩ := hf fact hold hc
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
  · refine ⟨?_, (exitDefined_of_agreement hw (wf_parts hw').1 hsub
      (content_sub v hw hw' hsub) hold).trans exitOk⟩
    intro hty x hxn hval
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
  exact ⟨p, hp, rootAgreement_grow v hw hw' hsub hentry (formal?_of_eq hknown hnames r.1) hr hag⟩

/-! ### Facts of a value's type -/

theorem addTypeFacts_mem (st : State σ) (site x : String) (ty : σ.Ty) {f : Fact}
    (h : f ∈ (st.addTypeFacts site x ty).facts) :
    f ∈ st.facts ∨ (f.cond = [] ∧ f.source = .type ∧ f.route = none ∧ f.stated ∈ typeFacts σ x ty) := by
  unfold State.addTypeFacts at h
  refine (foldl_facts_mem (fun (f : Fact) (_ : Stated × Nat) => f.cond = [] ∧ f.source = .type ∧
    f.route = none ∧ f.stated ∈ typeFacts σ x ty) _ _ ?_ st f h).imp id fun ⟨_, _, hq⟩ => hq
  intro st' p hp f' hf'
  obtain ⟨s, i⟩ := p
  rcases addFact_mem st' _ _ _ _ none hf' with h1 | h1
  · exact Or.inl h1
  · subst h1
    exact Or.inr ⟨rfl, rfl, rfl, mem_of_mem_zipIdx hp⟩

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

theorem reads_name (x : String) : (Term.name x).reads = [.name x] := by
  first
    | rfl
    | simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]

theorem reads_lit (b : Nat) (s : Bool) (z : Int) : (Term.lit b s z).reads = [] := by
  first
    | rfl
    | simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]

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

theorem Kept.formal? {st st' : State σ} (h : Kept st st') (r : String) : st'.formal? r = st.formal? r :=
  formal?_of_eq h.known h.names r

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

/-- A name a well-formed state has stands for itself. -/
theorem canon_of_has {st : State σ} (hw : st.WellFormed = true) {x : String} (h : st.has x = true) :
    st.canon x = x := by
  obtain ⟨n, hn, rfl⟩ := node_of_has h
  exact wf_canon hw n hn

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

theorem lookup_none_of_isNone {o : Option String} (h : o.isNone = true) : o = none := by
  cases o with
  | none => rfl
  | some _ => cases h

/-! ### Names `State.unused` gives -/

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
  refine ⟨fun _ => typeFacts_hold hl hw v a.entry a.store a.history hn hk fact.stated hs, fun _ x hx _ => ?_,
    Fact.exitDefined_of_none (typeFacts_noExit hs)⟩
  rw [typeFacts_names hs x hx]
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

/-- Supplying two matching reads at the call preserves the actual
observation, even if the version has different unobserved parts. -/
theorem checkedMeasure_keeps {st : State σ} (hw : st.WellFormed = true) (v : SValuation)
    {k x y m : String} {ty t : σ.Ty} {w u : Owned} {z : Int}
    (hn : ⟨k, .val (.checkedMeasure x y m), ty⟩ ∈ st.nodes)
    (hx : contentValue (evalAll σ v st) x = some w)
    (hy : contentValue (evalAll σ v st) y = some u) (ht : st.tyOf y = some t)
    (ha : σ.measure ty m w = some z) (hb : σ.measure t m u = some z)
    (hr : inTypeRange σ (.owned w) ty = true) :
    contentIn (evalAll σ v st) k = some (.owned w) := by
  have h := node_content hw v hn
  rw [evalNode_val rfl] at h
  simp [nodeContent, checkedObservation, hx, hy, ht, ha, hb, Option.filter, hr] at h
  exact h

/-- At any later valuation, defined content recovers both observations
and their common number. No hypothesis about the original batch is needed. -/
theorem checkedMeasure_agrees {st : State σ} (hw : st.WellFormed = true) {v : SValuation}
    {k x y m : String} {ty : σ.Ty} {h : Held}
    (hn : ⟨k, .val (.checkedMeasure x y m), ty⟩ ∈ st.nodes)
    (hc : contentIn (evalAll σ v st) k = some h) :
    ∃ w u t z, h = .owned w ∧ contentValue (evalAll σ v st) x = some w ∧
      contentValue (evalAll σ v st) y = some u ∧ st.tyOf y = some t ∧
      σ.measure ty m w = some z ∧ σ.measure t m u = some z := by
  have e := val_content hw (v := v) hn rfl hc
  simp only [nodeContent, checkedObservation] at e
  obtain ⟨w, hx, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, hy, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, ha, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · rename_i eq
    subst b
    exact ⟨w, u, t, z, (Option.some.inj e).symm, hx, hy, ht, ha, hb⟩
  · contradiction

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
type the read selects (`State.olderRead`). -/
abbrev olderRead (st : State σ) (ver : String) (path : SPath) (ty : σ.Ty) : Option String :=
  st.olderRead ty st.nodes.length ver path

theorem readVer_eq (st : State σ) (name ver : String) (path : SPath) :
    st.readVer name ver path =
      match (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
      | none => st
      | some ty =>
        match olderRead st ver (path.canonical st.canon) ty with
        | some x => (st.alias name x).addTypeFacts name x ty
        | none => st.addValue name (.read ver (path.canonical st.canon)) ty := rfl

/-- A read of a whole version looks at that version alone. -/
theorem olderRead_whole (st : State σ) (ver : String) (ty : σ.Ty) : olderRead st ver [] ty = st.olderAt ver [] ty := by
  show st.olderRead ty st.nodes.length ver [] = _
  cases st.nodes.length with
  | zero => rfl
  | succ n =>
    show (st.olderAt ver [] ty <|> none) = _
    cases st.olderAt ver [] ty <;> rfl

/-- A read of a version no write made looks at that version alone. -/
theorem olderRead_stop {st : State σ} {ver : String} {k : Ver} {nm : String} {t : σ.Ty}
    (h : st.node? ver = some ⟨nm, .ver k, t⟩) (hw : ∀ old place w, k ≠ .write old place w)
    (hc : ∀ c ch a b, k ≠ .cond c ch a b) (path : SPath) (ty : σ.Ty) :
    olderRead st ver path ty = st.olderAt ver path ty := by
  have h1 : st.unwritten ver path = none := by
    unfold State.unwritten State.beforeWrite
    rw [h]
    cases k <;> first | rfl | exact absurd rfl (hw _ _ _) | exact absurd rfl (hc _ _ _ _)
  have h2 : st.writtenAt ver path = none := by
    unfold State.writtenAt
    rw [h]
    cases k <;> first | rfl | exact absurd rfl (hw _ _ _)
  show st.olderRead ty st.nodes.length ver path = _
  cases st.nodes.length with
  | zero => rfl
  | succ n =>
    show (st.olderAt ver path ty <|> if State.joinReads σ ty path then none else
      match st.unwritten ver path with
      | some old => st.olderRead ty n old path
      | none => match st.writtenAt ver path with
        | none => none
        | some (x, rest) => match st.node? x with
          | some ⟨_, .val sv, t⟩ =>
            if rest.isEmpty then (if σ.sameTy ty t then some x else none)
            else match sv with
              | .read u q => st.olderRead ty n u (q ++ rest)
              | _ => none
          | _ => none) = _
    rw [h1, h2]
    cases State.joinReads σ ty path <;> cases st.olderAt ver path ty <;> rfl

/-! ### The value a read of a version is

`HoldsRead T ver p n` says that the value node `n` holds what the version
`ver` holds along `p`, by the steps `State.olderRead` takes: it reads that
version there, or the value a write of a version on the way gave. Each step
names the nodes it rests on, so it holds in every larger state. -/

/-- `lit` gives only the integers of nodes of the state that are literals,
each a value of its type. -/
def LitIn (T : State σ) (lit : String → Option Int) : Prop :=
  ∀ x z, lit x = some z → ∃ n ∈ T.nodes, n.name = x ∧ ∃ b s, n.kind = .val (.lit (.int b s z)) ∧
    inTypeRange σ (.owned (.int b s z)) n.ty = true

/-- `ver` is the version a write of `place` of `old` gave, of one type. -/
def WriteNode (T : State σ) (ver old : String) (place : SPath) (w : WriteKind) (ty : σ.Ty) : Prop :=
  (⟨ver, .ver (.write old place w), ty⟩ : SNode σ) ∈ T.nodes ∧ ∃ mo ∈ T.nodes, mo.name = old ∧ mo.ty = ty

inductive HoldsRead (T : State σ) : String → SPath → SNode σ → Prop
  | read {ver : String} {p : SPath} {n : SNode σ} : n.kind = .val (.read ver p) → HoldsRead T ver p n
  | whole {ver : String} {n m : SNode σ} : m ∈ T.nodes → m.name = ver → m.kind = .ver (.value n.name) →
      HoldsRead T ver [] n
  | kept {ver old : String} {p place : SPath} {w : WriteKind} {ty : σ.Ty} {lit : String → Option Int} {n : SNode σ} :
      p ≠ [] → WriteNode T ver old place w ty → LitIn T lit → SPath.apart lit p place = true →
      HoldsRead T old p n → HoldsRead T ver p n
  | chosen {ver a b : String} {p : SPath} {ty : σ.Ty} {n : SNode σ} :
      p ≠ [] → (⟨ver, .ver (.cond [] none a b), ty⟩ : SNode σ) ∈ T.nodes → (∃ ma ∈ T.nodes, ma.name = a ∧ ma.ty = ty) →
      HoldsRead T a p n → HoldsRead T ver p n
  | unmet {ver a b : String} {c : Cond} {ch : Option TargetChoice} {p place : SPath} {w : WriteKind} {ty : σ.Ty}
      {lit : String → Option Int} {n : SNode σ} :
      p ≠ [] → (⟨ver, .ver (.cond c ch a b), ty⟩ : SNode σ) ∈ T.nodes → WriteNode T a b place w ty → LitIn T lit →
      SPath.apart lit p place = true → HoldsRead T b p n → HoldsRead T ver p n
  | written {ver old : String} {p place : SPath} {ty : σ.Ty} {lit : String → Option Int} {n : SNode σ} :
      p ≠ [] → WriteNode T ver old place (.value n.name) ty → LitIn T lit → SPath.below lit p place = some [] →
      pathTy σ ty place = some n.ty → HoldsRead T ver p n
  | part {ver old x u : String} {p place rest q : SPath} {ty tx : σ.Ty} {lit : String → Option Int} {n : SNode σ} :
      p ≠ [] → WriteNode T ver old place (.value x) ty → LitIn T lit → SPath.below lit p place = some rest →
      rest ≠ [] → (⟨x, .val (.read u q), tx⟩ : SNode σ) ∈ T.nodes → pathTy σ ty place = some tx →
      HoldsRead T u (q ++ rest) n → HoldsRead T ver p n

/-- What holds the read of a whole version: a read of it, or the value it
holds. -/
theorem HoldsRead.whole_cases {T : State σ} {ver : String} {p : SPath} {n : SNode σ} (h : HoldsRead T ver p n)
    (hp : p = []) : n.kind = .val (.read ver []) ∨ ∃ m ∈ T.nodes, m.name = ver ∧ m.kind = .ver (.value n.name) := by
  cases h with
  | read h => exact Or.inl (hp ▸ h)
  | whole h1 h2 h3 => exact Or.inr ⟨_, h1, h2, h3⟩
  | kept h => exact absurd hp h
  | chosen h => exact absurd hp h
  | unmet h => exact absurd hp h
  | written h => exact absurd hp h
  | part h => exact absurd hp h

/-- What holds the read of a version no write made: a read of it, or, of the
whole version, the value it holds. -/
theorem HoldsRead.stop {T : State σ} (hd : noRepeat (T.nodes.map (·.name)) = true) {ver : String} {p : SPath}
    {n m : SNode σ} (h : HoldsRead T ver p n) (hm : m ∈ T.nodes) (hname : m.name = ver) {k : Ver} (hk : m.kind = .ver k)
    (hw : ∀ old place w, k ≠ .write old place w) (hc : ∀ c ch a b, k ≠ .cond c ch a b) (hv : ∀ x, k ≠ .value x) :
    n.kind = .val (.read ver p) := by
  have one : ∀ {m' : SNode σ} {k' : Ver}, m' ∈ T.nodes → m'.name = ver → m'.kind = .ver k' → k = k' := by
    intro m' k' h1 h2 h3
    have h4 := node?_of_mem hd hm
    rw [hname, ← h2, node?_of_mem hd h1] at h4
    rw [← Option.some.inj h4, h3] at hk
    exact (NodeKind.ver.inj hk).symm
  cases h with
  | read h => exact h
  | whole h1 h2 h3 => exact absurd (one h1 h2 h3) (hv _)
  | kept _ h => exact absurd (one h.1 rfl rfl) (hw _ _ _)
  | chosen _ h => exact absurd (one h rfl rfl) (hc _ _ _ _)
  | unmet _ h => exact absurd (one h rfl rfl) (hc _ _ _ _)
  | written _ h => exact absurd (one h.1 rfl rfl) (hw _ _ _)
  | part _ h => exact absurd (one h.1 rfl rfl) (hw _ _ _)

/-- What the lemmas on reads ask of the state the read is made in. -/
structure Readable (st : State σ) : Prop where
  canon : ∀ n ∈ st.nodes, st.canon n.name = n.name
  value : ∀ ver nm y t, st.node? ver = some ⟨nm, .ver (.value y), t⟩ →
    ∃ n ∈ st.nodes, n.name = y ∧ ∃ sv, n.kind = .val sv
  distinct : noRepeat (st.nodes.map (·.name)) = true

theorem orElse_cases {α : Type} {o p : Option α} {x : α} (h : (o <|> p) = some x) : o = some x ∨ p = some x := by
  cases o with
  | none => exact Or.inr (by simpa using h)
  | some y => exact Or.inl (by simpa using h)

theorem olderAt_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {ver : String} {p : SPath} {ty : σ.Ty}
    {x : String} (h : st.olderAt ver p ty = some x) :
    ∃ n ∈ st.nodes, n.name = x ∧ ty = n.ty ∧ (∃ sv, n.kind = .val sv) ∧ HoldsRead st ver p n := by
  unfold State.olderAt at h
  rcases orElse_cases h with h | h
  · split at h
    · next nm y t hnode _ =>
      split at h
      · next hsame =>
        have hyx : y = x := Option.some.inj h
        subst hyx
        obtain ⟨n, hn, hname, sv, hk⟩ := hr.value _ _ _ _ hnode
        refine ⟨n, hn, hname, ?_, ⟨sv, hk⟩, .whole (List.mem_of_find?_eq_some hnode) ?_
          (by rw [hname])⟩
        · rw [← hname, tyOf_of_mem hr.distinct hn] at hsame
          exact hl.same_ty _ _ hsame
        · have h1 := List.find?_some hnode
          exact beq_iff_eq.1 h1
      · cases h
    · cases h
  · obtain ⟨n, hfind, hname⟩ := Option.map_eq_some_iff.1 h
    have hprop := List.find?_some hfind
    try dsimp only at hprop
    split at hprop
    · next u q hk =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hprop
      obtain ⟨⟨h1, h2⟩, h3⟩ := hprop
      subst h1
      subst h2
      exact ⟨n, List.mem_of_find?_eq_some hfind, hname, hl.same_ty _ _ h3, ⟨_, hk⟩, .read hk⟩
    · cases hprop

theorem node_of_node? {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) :
    n ∈ st.nodes ∧ n.name = x := by
  have h1 := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 h1⟩

theorem node_of_type (hl : StateLaws σ) {st : State σ} {x : String} {ty : σ.Ty}
    (h : (st.tyOf x).any (σ.sameTy ty) = true) : ∃ m ∈ st.nodes, m.name = x ∧ m.ty = ty := by
  unfold State.tyOf at h
  cases hn : st.node? x with
  | none => rw [hn] at h; cases h
  | some m =>
    rw [hn] at h
    obtain ⟨h1, h2⟩ := node_of_node? hn
    exact ⟨m, h1, h2, (hl.same_ty _ _ h).symm⟩

theorem litIndex_in (st : State σ) : LitIn st st.litIndex := by
  intro x z h
  unfold State.litIndex at h
  split at h
  · next nm b s z' ty hn =>
    split at h
    · next hr =>
      cases h
      obtain ⟨h1, h2⟩ := node_of_node? hn
      exact ⟨_, h1, h2, b, s, rfl, hr⟩
    · cases h
  · cases h

theorem beforeWrite_spec (hl : StateLaws σ) {st : State σ} {ver old : String} {p : SPath}
    (h : st.beforeWrite ver p = some old) :
    ∃ place w ty, WriteNode st ver old place w ty ∧ SPath.apart st.litIndex p place = true := by
  unfold State.beforeWrite at h
  split at h
  · next nm old' place w ty hn =>
    split at h
    · next hc =>
      cases h
      obtain ⟨h1, h2⟩ := node_of_node? hn
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 hc
      change nm = ver at h2
      subst h2
      exact ⟨place, w, ty, ⟨h1, node_of_type hl h4⟩, h3⟩
    · cases h
  · cases h

theorem unwritten_spec (hl : StateLaws σ) {st : State σ} (hd : noRepeat (st.nodes.map (·.name)) = true) {ver old : String} {p : SPath} {n : SNode σ} (hp : p ≠ [])
    (h : st.unwritten ver p = some old) (hh : HoldsRead st old p n) : HoldsRead st ver p n := by
  unfold State.unwritten at h
  split at h
  · next nm c choice a b ty hn =>
    obtain ⟨h1, h2⟩ := node_of_node? hn
    change nm = ver at h2
    subst h2
    split at h
    · cases h
    · next ht =>
      have ht' : (st.tyOf a).any (σ.sameTy ty) = true := by simpa using ht
      split at h
      · next hc =>
        cases h
        obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 hc
        have h3' : c = [] := List.isEmpty_iff.1 h3
        have h4' : choice = none := Option.isNone_iff_eq_none.1 h4
        subst h3'
        subst h4'
        exact .chosen hp h1 (node_of_type hl ht') hh
      · split at h
        · next hb =>
          cases h
          obtain ⟨place, w, ty', hwn, ha⟩ := beforeWrite_spec hl (beq_iff_eq.1 hb)
          obtain ⟨ma, hma, hman, hmat⟩ := node_of_type hl ht'
          have hty : ty' = ty := by
            have h5 := node?_of_mem hd hma
            rw [hman, node?_of_mem hd hwn.1] at h5
            cases h5
            exact hmat
          subst hty
          exact .unmet hp h1 hwn (litIndex_in st) ha hh
        · cases h
  · obtain ⟨place, w, ty, hwn, ha⟩ := beforeWrite_spec hl h
    exact .kept hp hwn (litIndex_in st) ha hh

theorem LitIn.sub {st T : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {lit : String → Option Int}
    (h : LitIn st lit) : LitIn T lit := by
  intro x z hx
  obtain ⟨n, hn, h1⟩ := h x z hx
  exact ⟨n, hsub n hn, h1⟩

theorem WriteNode.sub {st T : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {ver old : String} {place : SPath}
    {w : WriteKind} {ty : σ.Ty} (h : WriteNode st ver old place w ty) : WriteNode T ver old place w ty := by
  obtain ⟨h1, m, hm, h2⟩ := h
  exact ⟨hsub _ h1, m, hsub m hm, h2⟩

theorem holdsRead_sub {st T : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {ver : String} {p : SPath}
    {n : SNode σ} (h : HoldsRead st ver p n) : HoldsRead T ver p n := by
  induction h with
  | read h => exact .read h
  | whole h1 h2 h3 => exact .whole (hsub _ h1) h2 h3
  | kept h1 h2 h3 h4 _ ih => exact .kept h1 (h2.sub hsub) (h3.sub hsub) h4 ih
  | chosen h1 h2 h3 _ ih =>
    obtain ⟨m, hm, h3⟩ := h3
    exact .chosen h1 (hsub _ h2) ⟨m, hsub m hm, h3⟩ ih
  | unmet h1 h2 h3 h4 h5 _ ih => exact .unmet h1 (hsub _ h2) (h3.sub hsub) (h4.sub hsub) h5 ih
  | written h1 h2 h3 h4 h5 => exact .written h1 (h2.sub hsub) (h3.sub hsub) h4 h5
  | part h1 h2 h3 h4 h5 h6 h7 _ ih => exact .part h1 (h2.sub hsub) (h3.sub hsub) h4 h5 (hsub _ h6) h7 ih

theorem writtenAt_spec (hl : StateLaws σ) {st : State σ} {ver x : String} {p rest : SPath}
    (h : st.writtenAt ver p = some (x, rest)) :
    ∃ old place ty tx, WriteNode st ver old place (.value x) ty ∧ SPath.below st.litIndex p place = some rest ∧
      pathTy σ ty place = some tx ∧ st.tyOf x = some tx := by
  unfold State.writtenAt at h
  split at h
  · next nm old place y ty hn =>
    split at h
    · next hc =>
      obtain ⟨h1, h2⟩ := node_of_node? hn
      change nm = ver at h2
      subst h2
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨r, hb, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      obtain ⟨tx, h5, h6⟩ := Option.bind_eq_some_iff.1 (beq_iff_eq.1 h4)
      obtain ⟨t', h7, h8⟩ := Option.map_eq_some_iff.1 h6
      have h9 := hl.same_ty _ _ h8
      subst h9
      exact ⟨old, place, ty, tx, ⟨h1, node_of_type hl h3⟩, hb, h5, h7⟩
    · cases h
  · cases h

theorem olderRead_steps (hl : StateLaws σ) {st : State σ} (hr : Readable st) {ty : σ.Ty} : ∀ (k : Nat) (ver : String)
    (p : SPath) (x : String), st.olderRead ty k ver p = some x →
    ∃ n ∈ st.nodes, n.name = x ∧ ty = n.ty ∧ (∃ sv, n.kind = .val sv) ∧ HoldsRead st ver p n
  | 0, _, _, _, h => olderAt_spec hl hr h
  | k + 1, ver, p, x, h => by
    unfold State.olderRead at h
    rcases orElse_cases h with h | h
    · exact olderAt_spec hl hr h
    split at h
    · cases h
    next he =>
    have hp : p ≠ [] := fun h1 => he (by rw [h1]; rfl)
    split at h
    · next old hu =>
      obtain ⟨n, hn, h1, h2, h3, h4⟩ := olderRead_steps hl hr k old p x h
      exact ⟨n, hn, h1, h2, h3, unwritten_spec hl hr.distinct hp hu h4⟩
    split at h
    · cases h
    next y rest hy =>
    obtain ⟨old, place, tv, tx, hwn, hb, hpt, htx⟩ := writtenAt_spec hl hy
    split at h
    · next nm sv t hn =>
      obtain ⟨hm, hname⟩ := node_of_node? hn
      change nm = y at hname
      subst hname
      have htt : t = tx := by
        have h1 := tyOf_of_mem hr.distinct hm
        rw [htx] at h1
        exact (Option.some.inj h1).symm
      subst htt
      split at h
      · next hrest =>
        split at h
        · next hs =>
          cases h
          refine ⟨_, hm, rfl, hl.same_ty _ _ hs, ⟨sv, rfl⟩, .written hp hwn (litIndex_in st) ?_ hpt⟩
          rw [hb, List.isEmpty_iff.1 hrest]
        · cases h
      · next hrest =>
        split at h
        · next u q =>
          obtain ⟨n, hn', h1, h2, h3, h4⟩ := olderRead_steps hl hr k u (q ++ rest) x h
          exact ⟨n, hn', h1, h2, h3, .part hp hwn (litIndex_in st) hb
            (fun h5 => hrest (by rw [h5]; rfl)) hm hpt h4⟩
        · cases h
    · cases h

theorem olderRead_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {ver : String} {p : SPath} {ty : σ.Ty}
    {x : String} (h : olderRead st ver p ty = some x) :
    ∃ n ∈ st.nodes, n.name = x ∧ ty = n.ty ∧ (∃ sv, n.kind = .val sv) ∧ HoldsRead st ver p n :=
  olderRead_steps hl hr _ _ _ _ h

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
      ⟨_, rfl⟩, .read rfl⟩
    dsimp only
    rw [addValue_new_nodes st name _ ty hhas]
    exact List.mem_cons_self
  | some x =>
    obtain ⟨n, hn, rfl, hty, hk, hread⟩ := olderRead_spec hl hr h2
    have hnodes := aliased_nodes st name n.name ty
    exact ⟨n, by dsimp only; rw [hnodes]; exact hn, (aliased_canon hhas hr.canon hn ty).symm, hty.symm, hk,
      holdsRead_sub (fun m hm => by dsimp only; rw [hnodes]; exact hm) hread⟩

/-! ### The content of a version's read -/

theorem LitIn.index {s : State σ} (hw : s.WellFormed = true) (v : SValuation) {lit : String → Option Int}
    (h : LitIn s lit) : ∀ x z, lit x = some z → contentIndex (evalAll σ v s) x = some z := by
  intro x z hx
  obtain ⟨n, hn, rfl, b, sg, hk, hr⟩ := h x z hx
  have h1 : contentIn (evalAll σ v s) n.name = some (.owned (.int b sg z)) := by
    rw [node_content hw v hn, evalNode_val hk]
    unfold nodeContent
    rw [hk]
    exact filter_some_of hr
  unfold contentIndex
  rw [contentValue_of h1]

theorem WriteNode.types {s : State σ} (hd : noRepeat (s.nodes.map (·.name)) = true) {ver old : String}
    {place : SPath} {w : WriteKind} {ty : σ.Ty} (h : WriteNode s ver old place w ty) :
    s.tyOf ver = some ty ∧ s.tyOf old = some ty := by
  obtain ⟨h1, m, hm, hname, hty⟩ := h
  exact ⟨tyOf_of_mem hd h1, by rw [← hname, tyOf_of_mem hd hm, hty]⟩

/-- What a version holds along a path of one or more steps. -/
theorem readContent_look {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {ver : String}
    {p : SPath} {ty : σ.Ty} (hp : p ≠ []) (hty : tyOf ver = some ty) :
    readContent σ memo tyOf ver p =
      ((contentValue memo ver).bind fun w => Writes.look σ (contentIndex memo) w ty p).map Held.owned := by
  obtain ⟨t, rest, rfl⟩ := List.exists_cons_of_ne_nil hp
  unfold readContent Writes.look
  cases hV : contentValue memo ver with
  | none => simp
  | some V =>
    cases hr : walkPath σ (contentIndex memo) V ty (t :: rest) with
    | none => simp [hty, hr]
    | some r => simp [hty, hr]

/-- A version whose write puts a value in a place holds the older version
with that value there. -/
theorem write_parts {s : State σ} (hw : s.WellFormed = true) (v : SValuation) {ver old : String} {place : SPath}
    {w : WriteKind} {ty : σ.Ty} (h : WriteNode s ver old place w ty) (hp : place ≠ []) {V : Owned}
    (hV : contentValue (evalAll σ v s) ver = some V) :
    ∃ o q tq y, contentValue (evalAll σ v s) old = some o ∧
      walkPath σ (contentIndex (evalAll σ v s)) o ty place = some (q, tq) ∧ o.setAt q y = some V ∧
      ∀ x, w = .value x → y = contentValue (evalAll σ v s) x ∧ y.isSome = true := by
  have hto := (h.types (wf_parts hw).1).2
  have h1 : nodeContent σ v (evalAll σ v s) s.tyOf ⟨ver, .ver (.write old place w), ty⟩ = some (.owned V) :=
    (node_content hw v h.1).symm.trans (contentValue_some hV)
  unfold nodeContent at h1
  dsimp only at h1
  rw [ite_eq_right (by simpa using hp)] at h1
  cases ho : contentValue (evalAll σ v s) old with
  | none => rw [ho] at h1; simp at h1
  | some o =>
    rw [ho, hto] at h1
    dsimp only at h1
    cases hwk : walkPath σ (contentIndex (evalAll σ v s)) o ty place with
    | none => rw [hwk] at h1; simp at h1
    | some e =>
      obtain ⟨q, tq⟩ := e
      rw [hwk] at h1
      have done : ∀ {y : Option Owned}, (o.writeAt q y).map Held.owned = some (.owned V) → o.setAt q y = some V := by
        intro y h2
        obtain ⟨b, h3, h4⟩ := Option.map_eq_some_iff.1 h2
        cases h4
        exact (writeAt_some h3).2
      cases w with
      | value x =>
        dsimp only at h1
        cases hx : contentIn (evalAll σ v s) x with
        | none => rw [hx] at h1; simp at h1
        | some z =>
          rw [hx] at h1
          cases z with
          | owned y =>
            refine ⟨o, q, tq, some y, rfl, hwk, done h1, fun x' he => ?_⟩
            cases he
            exact ⟨(contentValue_of hx).symm, rfl⟩
          | _ => simp at h1
      | effect =>
        dsimp only at h1
        cases hx : v.own ver with
        | none =>
          rw [hx] at h1
          exact ⟨o, q, tq, none, rfl, hwk, done h1, fun _ he => by cases he⟩
        | some z =>
          rw [hx] at h1
          cases z with
          | owned y => exact ⟨o, q, tq, some y, rfl, hwk, done h1, fun _ he => by cases he⟩
          | _ => simp at h1
      | consumed => exact ⟨o, q, tq, none, rfl, hwk, done h1, fun _ he => by cases he⟩

theorem apart_place {lit : String → Option Int} {p place : SPath} (h : SPath.apart lit p place = true) :
    place ≠ [] := by
  intro he
  rw [he] at h
  cases p <;> simp [SPath.apart] at h

/-- Along a path its steps separate from a written place, the new version
holds what the old one held. -/
theorem kept_content (laws : StateLaws σ) {s : State σ} (hw : s.WellFormed = true) (v : SValuation)
    {ver old : String} {p place : SPath} {w : WriteKind} {ty : σ.Ty} {lit : String → Option Int}
    (hp : p ≠ []) (h : WriteNode s ver old place w ty) (hlit : LitIn s lit) (ha : SPath.apart lit p place = true)
    (hV : (contentValue (evalAll σ v s) ver).isSome = true) :
    readContent σ (evalAll σ v s) s.tyOf ver p = readContent σ (evalAll σ v s) s.tyOf old p ∧
      (contentValue (evalAll σ v s) old).isSome = true := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hV
  obtain ⟨o, q, tq, y, ho, hwk, hset, _⟩ := write_parts hw v h (apart_place ha) hV
  obtain ⟨h1, h2⟩ := h.types (wf_parts hw).1
  refine ⟨?_, by rw [ho]; rfl⟩
  rw [readContent_look hp h1, readContent_look hp h2, hV, ho]
  simp only [Option.bind_some]
  rw [Writes.look_beside laws (hlit.index hw v) p place o V ty tq q y ha hwk hset]

/-- At or below a written place, the new version holds the written value's
part. -/
theorem below_content (laws : StateLaws σ) {s : State σ} (hw : s.WellFormed = true) (v : SValuation)
    {ver old x : String} {p place rest : SPath} {ty tx : σ.Ty} {lit : String → Option Int} (hp : p ≠ [])
    (h : WriteNode s ver old place (.value x) ty) (hlit : LitIn s lit) (hb : SPath.below lit p place = some rest)
    (ht : pathTy σ ty place = some tx) (hV : (contentValue (evalAll σ v s) ver).isSome = true) :
    (contentValue (evalAll σ v s) x).isSome = true ∧ readContent σ (evalAll σ v s) s.tyOf ver p =
      ((contentValue (evalAll σ v s) x).bind fun w =>
        Writes.look σ (contentIndex (evalAll σ v s)) w tx rest).map Held.owned := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hV
  have h1 := (h.types (wf_parts hw).1).1
  rw [readContent_look hp h1, hV]
  simp only [Option.bind_some]
  by_cases hpl : place = []
  · subst hpl
    have hrest : p = rest := by
      cases p <;> exact Option.some.inj hb
    cases ht
    have h2 : contentIn (evalAll σ v s) x = some (.owned V) :=
      (node_content hw v h.1).symm.trans (contentValue_some hV)
    rw [contentValue_of h2, hrest]
    exact ⟨rfl, rfl⟩
  · obtain ⟨o, q, tq, y, _, hwk, hset, hy⟩ := write_parts hw v h hpl hV
    obtain ⟨h2, h3⟩ := hy x rfl
    have h4 : tq = tx := by
      have h5 := Writes.walk_type hwk
      rw [ht] at h5
      exact (Option.some.inj h5).symm
    subst h4
    rw [← h2]
    exact ⟨h3, by rw [Writes.look_below laws (hlit.index hw v) p place rest o V ty tq q y hpl hb hwk hset]⟩

theorem cond_content {s : State σ} (hw : s.WellFormed = true) (v : SValuation) {ver a b : String} {c : Cond}
    {ch : Option TargetChoice} {ty : σ.Ty} (h : (⟨ver, .ver (.cond c ch a b), ty⟩ : SNode σ) ∈ s.nodes) :
    contentValue (evalAll σ v s) ver =
      if v.holds c && choiceHolds (evalAll σ v s) ch then contentValue (evalAll σ v s) a
      else contentValue (evalAll σ v s) b := by
  have h1 : contentIn (evalAll σ v s) ver =
      if v.holds c && choiceHolds (evalAll σ v s) ch then contentIn (evalAll σ v s) a
      else contentIn (evalAll σ v s) b := node_content hw v h
  unfold contentValue
  rw [h1]
  by_cases hc : (v.holds c && choiceHolds (evalAll σ v s) ch) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem readContent_same {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {ver old : String}
    {p : SPath} {ty : σ.Ty} (hp : p ≠ []) (h : contentValue memo ver = contentValue memo old)
    (h1 : tyOf ver = some ty) (h2 : tyOf old = some ty) :
    readContent σ memo tyOf ver p = readContent σ memo tyOf old p := by
  rw [readContent_look hp h1, readContent_look hp h2, h]

/-- What a value read along a path of a version holds has the path's parts. -/
theorem read_parts {s : State σ} (hw : s.WellFormed = true) (v : SValuation) {x u : String} {q rest : SPath}
    {tx : σ.Ty} (h : (⟨x, .val (.read u q), tx⟩ : SNode σ) ∈ s.nodes) (hl : StateLaws σ) (hr : rest ≠ [])
    (hx : (contentValue (evalAll σ v s) x).isSome = true) :
    (contentValue (evalAll σ v s) u).isSome = true ∧ readContent σ (evalAll σ v s) s.tyOf u (q ++ rest) =
      ((contentValue (evalAll σ v s) x).bind fun w =>
        Writes.look σ (contentIndex (evalAll σ v s)) w tx rest).map Held.owned := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
  have hkinds : s.nodeKinds = true := by
    have hw' := hw
    unfold State.WellFormed at hw'
    simp only [Bool.and_eq_true] at hw'
    exact hw'.2.1.1.1
  unfold State.nodeKinds at hkinds
  rw [Bool.and_eq_true] at hkinds
  have h1 := List.all_eq_true.1 hkinds.2 _ h
  simp only [Bool.and_eq_true] at h1
  have h2 := h1.2
  cases htu : s.tyOf u with
  | none => rw [htu] at h2; cases h2
  | some tu =>
    rw [htu] at h2
    cases hpt : pathTy σ tu q with
    | none =>
      rw [Option.bind_some, hpt] at h2
      cases h2
    | some t =>
      rw [Option.bind_some, hpt] at h2
      have h3 : t = tx := hl.same_ty _ _ h2
      subst h3
      have h4 : readContent σ (evalAll σ v s) s.tyOf u q = some (.owned y) :=
        val_content hw h rfl (contentValue_some hy)
      have h5 : ∃ V, contentValue (evalAll σ v s) u = some V ∧
          Writes.look σ (contentIndex (evalAll σ v s)) V tu q = some y := by
        by_cases hq : q = []
        · subst hq
          exact ⟨y, contentValue_of h4, Writes.look_nil _ _ _⟩
        · rw [readContent_look hq htu] at h4
          obtain ⟨z, h5, h6⟩ := Option.map_eq_some_iff.1 h4
          cases h6
          exact Option.bind_eq_some_iff.1 h5
      obtain ⟨V, hV, hlook⟩ := h5
      have hne : q ++ rest ≠ [] := fun he => hr (List.append_eq_nil_iff.1 he).2
      rw [readContent_look hne htu, hV, hy]
      refine ⟨rfl, ?_⟩
      simp only [Option.bind_some]
      rw [Writes.look_append _ rest q V tu t hpt, hlook]
      rfl

/-- **A read of a written version has the content of the value it names
again**: along a path of one or more steps, a version with a content holds
what the read an alias goes to holds, or the written value [STATE-3]. -/
theorem holdsRead_link (laws : StateLaws σ) {s : State σ} (hw : s.WellFormed = true) (v : SValuation) {ver : String}
    {p : SPath} {n : SNode σ} (h : HoldsRead s ver p n) : p ≠ [] →
    (contentValue (evalAll σ v s) ver).isSome = true →
    (∃ u q, n.kind = .val (.read u q) ∧
      readContent σ (evalAll σ v s) s.tyOf ver p = readContent σ (evalAll σ v s) s.tyOf u q) ∨
      readContent σ (evalAll σ v s) s.tyOf ver p = (contentValue (evalAll σ v s) n.name).map Held.owned := by
  have hd := (wf_parts hw).1
  induction h with
  | read h => exact fun _ _ => Or.inl ⟨_, _, h, rfl⟩
  | whole => exact fun h _ => absurd rfl h
  | kept _ h2 h3 h4 _ ih =>
    intro hp hV
    obtain ⟨h5, h6⟩ := kept_content laws hw v hp h2 h3 h4 hV
    rw [h5]
    exact ih hp h6
  | chosen _ h2 h3 _ ih =>
    intro hp hV
    obtain ⟨m, hm, hname, hty⟩ := h3
    have h4 := cond_content hw v h2
    rw [ite_eq_left (show (v.holds [] && choiceHolds (evalAll σ v s) none) = true from rfl)] at h4
    rw [readContent_same hp h4 (tyOf_of_mem hd h2) (by rw [← hname, tyOf_of_mem hd hm, hty])]
    exact ih hp (h4 ▸ hV)
  | unmet _ h2 h3 h4 h5 _ ih =>
    intro hp hV
    have h6 := cond_content hw v h2
    obtain ⟨h7, h8⟩ := h3.types hd
    split at h6
    · obtain ⟨h9, h10⟩ := kept_content laws hw v hp h3 h4 h5 (h6 ▸ hV)
      rw [readContent_same hp h6 (tyOf_of_mem hd h2) h7, h9]
      exact ih hp h10
    · rw [readContent_same hp h6 (tyOf_of_mem hd h2) h8]
      exact ih hp (h6 ▸ hV)
  | written _ h2 h3 h4 h5 =>
    intro hp hV
    obtain ⟨h6, h7⟩ := below_content laws hw v hp h2 h3 h4 h5 hV
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h6
    refine Or.inr ?_
    rw [h7, hy]
    simp only [Option.bind_some, Writes.look_nil]
  | part _ h2 h3 h4 h5 h6 h7 _ ih =>
    intro hp hV
    obtain ⟨h8, h9⟩ := below_content laws hw v hp h2 h3 h4 h7 hV
    obtain ⟨h10, h11⟩ := read_parts hw v h6 laws h5 h8
    rw [h9, ← h11]
    exact ih (fun he => h5 (List.append_eq_nil_iff.1 he).2) h10

theorem holdsRead_content (laws : StateLaws σ) {T : State σ} (hw : T.WellFormed = true) {v : SValuation}
    {ver : String} {p : SPath} {n : SNode σ} (hn : n ∈ T.nodes) (h : HoldsRead T ver p n)
    (hV : p ≠ [] → (contentValue (evalAll σ v T) ver).isSome = true) {w : Owned}
    (hc : contentIn (evalAll σ v T) n.name = some (.owned w)) :
    readContent σ (evalAll σ v T) T.tyOf ver p = some (.owned w) := by
  by_cases hp : p = []
  · subst hp
    rcases h.whole_cases rfl with h | ⟨m, hm, hname, hk⟩
    · obtain ⟨nm, kind, ty⟩ := n
      cases h
      exact val_content hw hn rfl hc
    · show contentIn (evalAll σ v T) ver = some (.owned w)
      rw [← hname, node_content hw v hm]
      obtain ⟨nm, kind, ty⟩ := m
      cases hk
      exact hc
  · rcases holdsRead_link laws hw v h hp (hV hp) with ⟨u, q, hk, h1⟩ | h1
    · rw [h1]
      obtain ⟨nm, kind, ty⟩ := n
      cases hk
      exact val_content hw hn rfl hc
    · rw [h1, contentValue_of hc]
      rfl

end Growing
end StateProof
end Kernel
