import Whitefoot.StateStatements

/-!
# What part L8's proof pieces share

The lemmas each piece of part L8's proofs may read directly, and the two
statements proved before the pieces: `ContradictoryHasNoArrival` and
`Call6RejectsContradictoryRoute`. The pieces and what each may take of
another are in `research/investigations/spec-redesign/LEAN-L8.md`, "The
pieces of the proofs".

- The point frame of a covered arrival (`pointFrame`): the names a state
  reads, each holding its root's content, between the arrival's stores; the
  state describes it (`coversUnder_models`), so a state that covers an
  arrival describes a frame.
- What the state's small transfers do to its nodes, roots and facts
  (`setRoot`, `addFact`, `addNode`, `alias`).
-/

namespace Kernel
namespace StateProof

/-! ## Lists -/

/-- A pair a list's lookup gives is in the list. -/
theorem mem_of_lookup {β : Type} {x : String} {b : β} :
    ∀ (l : List (String × β)), l.lookup x = some b → (x, b) ∈ l
  | [], h => by simp at h
  | (k, c) :: l, h => by
    rw [List.lookup_cons] at h
    cases hb : x == k with
    | true =>
      rw [hb] at h
      have hk : x = k := beq_iff_eq.1 hb
      have hc : c = b := by simpa using h
      subst hk
      subst hc
      exact List.mem_cons_self
    | false =>
      rw [hb] at h
      have h' : l.lookup x = some b := h
      exact List.mem_cons_of_mem _ (mem_of_lookup l h')

/-- An element `findSome?` finds a value of is in the list. -/
theorem findSome?_witness {α β : Type} {f : α → Option β} {b : β} :
    ∀ (l : List α), l.findSome? f = some b → ∃ a, a ∈ l ∧ f a = some b
  | [], h => by simp at h
  | a :: l, h => by
    cases ha : f a with
    | none =>
      have h' : l.findSome? f = some b := by simpa [List.findSome?, ha] using h
      obtain ⟨a', hm, h''⟩ := findSome?_witness l h'
      exact ⟨a', List.mem_cons.mpr (Or.inr hm), h''⟩
    | some b' =>
      have hb : b' = b := by simpa [List.findSome?, ha] using h
      subst hb
      exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩

/-! ## Contents -/

variable {σ : StateSetting}

/-- Each name `evalAll` gives a content is a node's. -/
theorem mem_evalFold (v : SValuation) (tyOf : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)) (p : String × Option Held),
      p ∈ ns.foldr (fun n memo => (n.name, evalNode σ v memo tyOf n) :: memo) [] → ∃ n ∈ ns, n.name = p.1
  | [], p, h => by simp at h
  | n :: ns, p, h => by
    rw [List.foldr_cons, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact ⟨n, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := mem_evalFold v tyOf ns p h
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

/-- A name with a content under a valuation is a node of the state. -/
theorem node_of_content {v : SValuation} {st : State σ} {x : String} {h : Held}
    (hc : contentIn (evalAll σ v st) x = some h) : ∃ n ∈ st.nodes, n.name = x := by
  unfold contentIn at hc
  cases hl : (evalAll σ v st).lookup x with
  | none => rw [hl] at hc; simp at hc
  | some o =>
    obtain ⟨n, hn, he⟩ := mem_evalFold v st.tyOf st.nodes (x, o) (mem_of_lookup _ hl)
    exact ⟨n, hn, he⟩

/-- A node's name has a type. -/
theorem tyOf_of_node {st : State σ} {x : String} (h : ∃ n ∈ st.nodes, n.name = x) :
    ∃ ty, st.tyOf x = some ty := by
  obtain ⟨n, hn, he⟩ := h
  unfold State.tyOf State.node?
  cases hf : st.nodes.find? (·.name == x) with
  | none =>
    have hno := List.find?_eq_none.1 hf n hn
    simp [he] at hno
  | some m => exact ⟨m.ty, rfl⟩

/-! ## The point frame -/

/-- The root of the point frame a name in scope gives: where its root's
version has a content, the name holding it, with the version's type. -/
def pointEntry (σ : StateSetting) (st : State σ) (v : SValuation) (x : String) :
    Option (RootEntry σ.toRelSetting) :=
  match (st.names.lookup x).bind st.rootVer with
  | some ver =>
    match contentIn (evalAll σ v st) ver, st.tyOf ver with
    | some h, some ty => some { name := x, root := .binding ([], 0) x, held := h, ty }
    | _, _ => none
  | none => none

/-- The frame of the names a state reads at an arrival, under a valuation:
each name in scope whose root's version has a content, holding it with the
version's type, between the arrival's stores. -/
def pointFrame (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := st.names.filterMap fun p => pointEntry σ st v p.1 }

theorem pointEntry_spec {st : State σ} {v : SValuation} {x : String} {e : RootEntry σ.toRelSetting}
    (h : pointEntry σ st v x = some e) :
    e.name = x ∧ ∃ r ver, st.names.lookup x = some r ∧ st.roots.lookup r = some ver ∧
      contentIn (evalAll σ v st) ver = some e.held ∧ st.tyOf ver = some e.ty := by
  cases hl : st.names.lookup x with
  | none => simp [pointEntry, hl] at h
  | some r =>
    cases hv : st.rootVer r with
    | none => simp [pointEntry, hl, hv] at h
    | some ver =>
      cases hc : contentIn (evalAll σ v st) ver with
      | none => simp [pointEntry, hl, hv, hc] at h
      | some hd =>
        cases ht : st.tyOf ver with
        | none => simp [pointEntry, hl, hv, hc, ht] at h
        | some ty =>
          have h' : some ({ name := x, root := .binding ([], 0) x, held := hd, ty } : RootEntry σ.toRelSetting)
              = some e := by
            rw [← h]
            simp [pointEntry, hl, hv, hc, ht]
          cases h'
          exact ⟨rfl, r, ver, hl, hv, hc, ht⟩

/-- A state describes the point frame of an arrival it covers, under the
valuation that covers it. -/
theorem coversUnder_models {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v) : ModelsUnder σ st (pointFrame σ st v a) v := by
  obtain ⟨_, hplace, hch, hroots, hfacts⟩ := hc
  unfold ModelsUnder
  refine ⟨hch, rfl, ?_, ?_, ?_, hfacts⟩
  · intro e he
    have he' : e ∈ st.names.filterMap (fun p => pointEntry σ st v p.1) := he
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.1 he'
    obtain ⟨hn, r, ver, hl, hr, hco, ht⟩ := pointEntry_spec hp
    exact ⟨r, ver, by rw [hn]; exact hl, hr, hco, ht⟩
  · intro x r ver h hl hr hco
    obtain ⟨ty, ht⟩ := tyOf_of_node (node_of_content hco)
    have hv : st.rootVer r = some ver := hr
    have hp : pointEntry σ st v x = some { name := x, root := .binding ([], 0) x, held := h, ty } := by
      simp [pointEntry, hl, hv, hco, ht]
    refine ⟨{ name := x, root := .binding ([], 0) x, held := h, ty }, ?_, rfl⟩
    show _ ∈ st.names.filterMap (fun p => pointEntry σ st v p.1)
    exact List.mem_filterMap.2 ⟨(x, r), mem_of_lookup _ hl, hp⟩
  · intro r hr p hp
    obtain ⟨p', hp', hstore, _, hentry⟩ := hroots r hr
    rw [hplace] at hp
    rw [hp] at hp'
    cases hp'
    exact ⟨hstore, hentry⟩

/-- A state that covers an arrival describes a frame. -/
theorem covers_models {st : State σ} {a : ArrivalAt σ} (h : Covers σ st a) :
    ∃ f, Models σ st f := by
  obtain ⟨v, hv⟩ := h
  exact ⟨pointFrame σ st v a, v, coversUnder_models hv⟩

/-! ## The small transfers -/

theorem setRoot_nodes (st : State σ) (r ver : String) : (st.setRoot r ver).nodes = st.nodes := rfl

theorem setRoot_facts (st : State σ) (r ver : String) : (st.setRoot r ver).facts = st.facts := rfl

theorem setRoot_joins (st : State σ) (r ver : String) : (st.setRoot r ver).joins = st.joins := rfl

theorem setRoot_rootVer_self (st : State σ) (r ver : String) : (st.setRoot r ver).rootVer r = some ver := by
  show (((r, ver) :: st.roots.filter (·.1 != r)).lookup r) = some ver
  simp [List.lookup_cons]

/-- A lookup at a key a filter keeps is the lookup in the whole list. -/
theorem lookup_filter_ne {β : Type} (r x : String) (hx : x ≠ r) :
    ∀ (l : List (String × β)), (l.filter (·.1 != r)).lookup x = l.lookup x
  | [] => rfl
  | (k, b) :: l => by
    have ih := lookup_filter_ne r x hx l
    by_cases hk : k = r
    · have e : ((k, b) :: l).filter (·.1 != r) = l.filter (·.1 != r) := by
        simp [List.filter_cons, hk]
      rw [e, ih, List.lookup_cons]
      cases hb : x == k
      · rfl
      · exact absurd ((beq_iff_eq.1 hb).trans hk) hx
    · have e : ((k, b) :: l).filter (·.1 != r) = (k, b) :: l.filter (·.1 != r) := by
        simp [List.filter_cons, hk]
      rw [e, List.lookup_cons, List.lookup_cons, ih]

theorem setRoot_rootVer_ne (st : State σ) {r r' : String} (ver : String) (h : r' ≠ r) :
    (st.setRoot r ver).rootVer r' = st.rootVer r' := by
  have hb : (r' == r) = false := by simpa using h
  show (((r, ver) :: st.roots.filter (·.1 != r)).lookup r') = st.roots.lookup r'
  rw [List.lookup_cons, hb]
  exact lookup_filter_ne r r' h st.roots

theorem addFact_nodes (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (l : Bool) :
    (st.addFact id c s src l).nodes = st.nodes := by
  unfold State.addFact
  split <;> rfl

theorem addFact_roots (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (l : Bool) :
    (st.addFact id c s src l).roots = st.roots := by
  unfold State.addFact
  split <;> rfl

theorem addFact_joins (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (l : Bool) :
    (st.addFact id c s src l).joins = st.joins := by
  unfold State.addFact
  split <;> rfl

/-- A fact is kept by adding another. -/
theorem addFact_keeps (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (l : Bool) :
    ∀ f ∈ st.facts, f ∈ (st.addFact id c s src l).facts := by
  intro f hf
  unfold State.addFact
  split
  · exact hf
  · exact List.mem_append_left _ hf

theorem addNode_of_has (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : st.has name = true) :
    st.addNode name k ty = st := by
  simp [State.addNode, h]

theorem addNode_nodes (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : st.has name = false) :
    (st.addNode name k ty).nodes = { name, kind := k, ty } :: st.nodes := by
  simp [State.addNode, h]

theorem addNode_keeps (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    ∀ n ∈ st.nodes, n ∈ (st.addNode name k ty).nodes := by
  intro n hn
  unfold State.addNode
  split
  · exact hn
  · exact List.mem_cons_of_mem _ hn

theorem addNode_facts (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).facts = st.facts := by
  unfold State.addNode
  split <;> rfl

theorem addNode_roots (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).roots = st.roots := by
  unfold State.addNode
  split <;> rfl

theorem addNode_canon (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (x : String) :
    (st.addNode name k ty).canon x = st.canon x := by
  unfold State.addNode
  split <;> rfl

theorem alias_nodes (st : State σ) (name x : String) : (st.alias name x).nodes = st.nodes := by
  unfold State.alias
  split <;> rfl

theorem alias_facts (st : State σ) (name x : String) : (st.alias name x).facts = st.facts := by
  unfold State.alias
  split <;> rfl

/-! ## The two statements proved before the pieces -/

/-- STATE-1, second sentence, over the corrected `Models`: the point frame
of an arrival the state covers is a frame it describes, and a sound
derivation finds no such state contradictory. -/
theorem contradictoryHasNoArrival : ContradictoryHasNoArrival := by
  intro σ derives st hsound hc a hcov
  obtain ⟨f, hm⟩ := covers_models hcov
  have h := hsound st Obligation.falsum f hc hm
  simp [ObligationHolds, Obligation.falsum, Holds, falsumRel, evalRel, evalVal, Cmp.eval] at h

/-- CALL-6's rejection: `call6Rejection` names the first route `findSome?`
finds contradictory, in a contract whose entry state is not. -/
theorem call6RejectsContradictoryRoute : Call6RejectsContradictoryRoute := by
  intro σ derives sig resultTy r h
  unfold call6Rejection at h
  cases hu : Uninhabited derives (stateAtEntry σ sig) with
  | true => rw [hu] at h; simp at h
  | false =>
    rw [hu] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨route, posts⟩, hmem, hf⟩ := findSome?_witness _ h
    refine ⟨rfl, posts, ?_⟩
    simp only at hf
    split at hf
    · rename_i hcon
      cases hf
      exact ⟨hmem, hcon⟩
    · cases hf

end StateProof
end Kernel
