import Whitefoot.StateProof.Basics

/-!
# The places a join bounds (piece 7 of part L8's proofs)

`join_places` says what the proof of the bounds takes of a join: its state is
`joinBounds` of a state whose facts of a join's source are named as facts of
the inputs the basis keeps, whose carried forms the input taken carries, and
over a list of places (`PlaceAt`), of distinct joined values. The joined value
of a place is no node of the input taken, and under a valuation that took that
input it has the content and the type of the place's value at that input's end.

The proof follows the join's two folds (`joined_fold`, `places_fold`). Each
place reads the joined version of its root whole, or is a measure of a read of
it along a path (`PlaceNode`), so two places whose joined values are one node
are one place. The states between are parts of the join's state, whose
formation `TransfersExtend` gives, and need none of their own.
-/

namespace Kernel
namespace StateProof
namespace Bounds

variable {σ : StateSetting}

/-! ## Lists -/

theorem nodup_of_noRepeat : ∀ {l : List String}, noRepeat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    obtain ⟨h1, h2⟩ := noRepeat_cons h
    exact List.nodup_cons.2 ⟨h1, nodup_of_noRepeat h2⟩

theorem filterMap_length_le {α β : Type} (g : α → Option β) : ∀ l : List α, (l.filterMap g).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := filterMap_length_le g l
    cases h : g a with
    | none => simp only [List.filterMap_cons, h, List.length_cons]; omega
    | some b => simp only [List.filterMap_cons, h, List.length_cons]; omega

/-- A list of numbered values, each with the number of what it comes from,
that leaves none out gives each number its value. -/
theorem lookup_ends {α : Type} (g : Nat × α → Option (Nat × String)) (hg : ∀ q p, g q = some p → p.1 = q.1)
    {i : Nat} {s : α} : ∀ l : List (Nat × α), (l.filterMap g).length = l.length → (i, s) ∈ l →
      (∀ s', (i, s') ∈ l → s' = s) → ∃ e, g (i, s) = some (i, e) ∧ (l.filterMap g).lookup i = some e
  | [], _, h, _ => by cases h
  | q :: l, hl, hm, hu => by
    have hle := filterMap_length_le g l
    cases hq : g q with
    | none =>
      simp only [List.filterMap_cons, hq, List.length_cons] at hl
      omega
    | some p =>
      have hp := hg q p hq
      by_cases e : q.1 = i
      · have hqs : q = (i, s) := by
          have h1 : (i, q.2) ∈ q :: l := by
            have : (i, q.2) = q := Prod.ext e.symm rfl
            rw [this]
            exact List.mem_cons_self
          exact Prod.ext e (hu q.2 h1)
        subst hqs
        refine ⟨p.2, by rw [hq]; exact congrArg some (Prod.ext hp rfl), ?_⟩
        simp only [List.filterMap_cons, hq]
        obtain ⟨p1, p2⟩ := p
        have hp' : p1 = i := hp
        subst hp'
        simp [List.lookup_cons]
      · have hm' : (i, s) ∈ l := by
          rcases List.mem_cons.1 hm with h | h
          · exact absurd (by rw [← h]) e
          · exact h
        simp only [List.filterMap_cons, hq, List.length_cons] at hl
        obtain ⟨w, h1, h2⟩ := lookup_ends g hg l (by omega) hm' fun s' h => hu s' (List.mem_cons_of_mem _ h)
        refine ⟨w, h1, ?_⟩
        obtain ⟨p1, p2⟩ := p
        have hne : (i == p1) = false := by
          have hp' : p1 = q.1 := hp
          rw [hp']
          simpa using fun h : i = q.1 => e h.symm
        simp only [List.filterMap_cons, hq, List.lookup_cons, hne]
        exact h2

/-! ## The relations and nodes written identically -/

theorem rel_same_eq : ∀ (a b : Rel), Rel.same a b = true → a = b
  | .truth1 k a, b, h => by
    cases b with
    | truth1 k' a' =>
      simp only [Rel.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, rel_same_eq a a' h.2]
    | _ => simp [Rel.same] at h
  | .truth2 k a c, b, h => by
    cases b with
    | truth2 k' a' c' =>
      simp only [Rel.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, rel_same_eq a a' h.1.2, rel_same_eq c c' h.2]
    | _ => simp [Rel.same] at h
  | .cmp op a c, b, h => by
    cases b with
    | cmp op' a' c' =>
      simp only [Rel.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, rel_term_beq_eq a a' h.1.2, rel_term_beq_eq c c' h.2]
    | _ => simp [Rel.same] at h
  | .defined q a c, b, h => by
    cases b with
    | defined q' a' c' =>
      simp only [Rel.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, rel_term_beq_eq a a' h.1.2, rel_term_beq_eq c c' h.2]
    | _ => simp [Rel.same] at h
  | .isV t n v, b, h => by
    cases b with
    | isV t' n' v' =>
      simp only [Rel.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [rel_term_beq_eq t t' h.1.1, h.1.2, h.2]
    | _ => simp [Rel.same] at h
  | .paired a c, b, h => by
    cases b with
    | paired a' c' =>
      simp only [Rel.same, Bool.and_eq_true] at h
      rw [rel_term_beq_eq a a' h.1, rel_term_beq_eq c c' h.2]
    | _ => simp [Rel.same] at h
  | .unchanged t, b, h => by
    cases b with
    | unchanged t' =>
      simp only [Rel.same] at h
      rw [rel_term_beq_eq t t' h]
    | _ => simp [Rel.same] at h
  | .bare t, b, h => by
    cases b with
    | bare t' =>
      simp only [Rel.same] at h
      rw [rel_term_beq_eq t t' h]
    | _ => simp [Rel.same] at h

theorem node_same_eq (laws : StateLaws σ) {n m : SNode σ} (h : SNode.same n m = true) : n = m := by
  obtain ⟨a, b, c⟩ := n
  obtain ⟨a', b', c'⟩ := m
  simp only [SNode.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
  rw [laws.same_ty c c' h3]

theorem nodes_same_eq (laws : StateLaws σ) : ∀ (a b : List (SNode σ)), State.listSame SNode.same a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [State.listSame] at h
  | _ :: _, [], h => by simp [State.listSame] at h
  | n :: a, m :: b, h => by
    simp only [State.listSame, Bool.and_eq_true] at h
    rw [node_same_eq laws h.1, nodes_same_eq laws a b h.2]

/-! ## What the formation of a join's inputs gives -/

/-- What this piece reads of `joinFormed`. -/
structure Formed (j : String) (fork : State σ) (inputs : List (State σ)) : Prop where
  nonempty : inputs ≠ []
  forkAlias : ∀ a ∈ fork.aliases, fork.has a.1 = false
  forkNodes : ∀ s ∈ inputs, fork.nodes = s.nodes.drop (s.nodes.length - fork.nodes.length)
  roots : ∀ s ∈ inputs, (s.roots.map (·.1)).Nodup
  aliases : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ a ∈ s.aliases, t.has a.1 = false
  carried : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ c ∈ s.carried, ∀ d, t.carried.find? (·.id == c.id) = some d → d.rel = c.rel
  types : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ p ∈ s.roots, ∀ u, t.rootVer p.1 = some u →
    ∃ ty, s.tyOf p.2 = some ty ∧ t.tyOf u = some ty
  fresh : ∀ s ∈ inputs, ∀ n ∈ s.nodes, n.name.startsWith (j ++ " ") = false
  known : ∀ s ∈ inputs, s.sameFormals fork = true
  measures : ∀ s ∈ inputs, ∀ n ∈ s.nodes, ∀ y m, n.kind = .val (.measure y m) → n.ty = σ.int 64 false
  projected : ∀ s ∈ inputs, ∀ p ∈ s.roots, (s.projectionOf p.1).isSome = true →
    s.valueOf p.2 = none ∧ s.measuresOfVer p.2 = []

theorem formed_of (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (h : joinFormed j fork inputs = true) : Formed j fork inputs := by
  simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, hfa⟩, h2⟩, _⟩, h4⟩, h5⟩, h6⟩, _⟩, h8⟩, h9⟩ := h
  refine
    { nonempty := fun e => by subst e; simp at h1
      forkAlias := fun a ha => by simpa using hfa a ha
      forkNodes := fun s hs => (nodes_same_eq laws _ _ (h4 s hs)).symm
      roots := fun s hs => nodup_of_noRepeat (h2 s hs).1.2
      aliases := fun s hs t ht a ha => by
        have h := (h5 s hs t ht).1.1.2 a ha
        simpa using h.1
      carried := fun s hs t ht c hc d hd => by
        have h := (h5 s hs t ht).1.2 c hc
        rw [hd] at h
        exact rel_same_eq _ _ h
      types := fun s hs t ht p hp u hu => by
        have h := (h5 s hs t ht).2 p hp
        rw [hu] at h
        simp only [Option.all_some, Bool.and_eq_true] at h
        have h3 := h.2
        cases h7 : s.tyOf p.2 with
        | none => rw [h7] at h3; simp at h3
        | some a =>
          cases h8 : t.tyOf u with
          | none => rw [h7, h8] at h3; simp at h3
          | some b =>
            rw [h7, h8] at h3
            exact ⟨a, rfl, by rw [laws.same_ty a b h3]⟩
      fresh := fun s hs n hn => by simpa using (h6 s hs).2 n hn
      known := fun s hs => (h2 s hs).1.1
      measures := fun s hs n hn y m hk => by
        have h := h8 s hs n hn
        rw [hk] at h
        exact laws.same_ty _ _ h
      projected := fun s hs p hp hpr => by
        have h := h9 s hs p hp
        rw [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | ⟨h, h'⟩
        · rw [Option.isNone_iff_eq_none.1 h] at hpr
          cases hpr
        · exact ⟨Option.isNone_iff_eq_none.1 h, List.isEmpty_iff.1 h'⟩ }

theorem jv_starts (j r : String) : (j ++ " " ++ r).startsWith (j ++ " ") = true := by
  rw [String.startsWith_string_iff, String.toList_append (s := j ++ " ")]
  exact ⟨r.toList, rfl⟩

theorem jv_inj {j r r' : String} (h : j ++ " " ++ r = j ++ " " ++ r') : r = r' := by
  have h1 := congrArg String.toList h
  rw [String.toList_append, String.toList_append (s := j ++ " ") (t := r')] at h1
  exact String.toList_injective (List.append_cancel_left h1)

/-! ## A state inside a well-formed one -/

/-- What this piece reads of a well-formed state besides `wf_parts`. -/
theorem wf_alias {st : State σ} (h : st.WellFormed = true) : ∀ a ∈ st.aliases, st.has a.1 = false := by
  simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at h
  intro a ha
  simpa using h.2.2.2.1 a ha

theorem wf_kinds {st : State σ} (h : st.WellFormed = true) : st.nodeKinds = true := by
  simp only [State.WellFormed, Bool.and_eq_true] at h
  exact h.2.1.1.1

theorem has_of_mem {st : State σ} {n : SNode σ} (hn : n ∈ st.nodes) : st.has n.name = true := by
  unfold State.has State.node?
  cases hf : st.nodes.find? (·.name == n.name) with
  | none =>
    have hno := List.find?_eq_none.1 hf n hn
    simp at hno
  | some m => rfl

theorem node_unique {st : State σ} (h : st.WellFormed = true) {n m : SNode σ} (hn : n ∈ st.nodes)
    (hm : m ∈ st.nodes) (e : n.name = m.name) : n = m := by
  have h1 := node?_of_mem (wf_parts h).1 hn
  rw [e, node?_of_mem (wf_parts h).1 hm] at h1
  exact (Option.some.inj h1).symm

/-- The nodes and aliases of a state are another's. -/
structure Below (s t : State σ) : Prop where
  nodes : ∀ n ∈ s.nodes, n ∈ t.nodes
  aliases : ∀ a ∈ s.aliases, a ∈ t.aliases

theorem lookup_none_of {β : Type} {x : String} : ∀ (l : List (String × β)), (∀ p ∈ l, p.1 ≠ x) →
    l.lookup x = none
  | [], _ => rfl
  | p :: l, h => by
    have hb : (x == p.1) = false := by simpa using fun e : x = p.1 => h p List.mem_cons_self e.symm
    obtain ⟨p1, p2⟩ := p
    simp only [List.lookup_cons, hb]
    exact lookup_none_of l fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem canon_of_alias {st : State σ} {x : String} (h : ∀ a ∈ st.aliases, a.1 ≠ x) : st.canon x = x := by
  unfold State.canon
  rw [lookup_none_of _ h]
  rfl

theorem canon_below {s t : State σ} (h : Below s t) (ht : t.WellFormed = true) {x : String}
    (hx : t.has x = true) : s.canon x = x := by
  apply canon_of_alias
  intro a ha e
  have := wf_alias ht a (h.aliases a ha)
  rw [e, hx] at this
  cases this

theorem canon_wf {t : State σ} (ht : t.WellFormed = true) {x : String} (hx : t.has x = true) :
    t.canon x = x :=
  canon_below ⟨fun _ h => h, fun _ h => h⟩ ht hx

theorem node?_below {s t : State σ} (h : Below s t) (ht : t.WellFormed = true) {n : SNode σ}
    (hn : n ∈ s.nodes) : s.node? n.name = some n := by
  have hh := has_of_mem hn
  unfold State.has at hh
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hh
  rw [hm]
  have hmm : m ∈ s.nodes := List.mem_of_find?_eq_some hm
  have hmn : m.name = n.name := by simpa using List.find?_some hm
  rw [node_unique ht (h.nodes m hmm) (h.nodes n hn) hmn]

theorem tyOf_below {s t : State σ} (h : Below s t) (ht : t.WellFormed = true) {n : SNode σ}
    (hn : n ∈ s.nodes) : s.tyOf n.name = some n.ty := by
  unfold State.tyOf
  rw [node?_below h ht hn]
  rfl

theorem canonical_id {f : String → String} : ∀ (p : SPath), (∀ x ∈ p.subscripts, f x = x) → p.canonical f = p
  | [], _ => rfl
  | .field a :: p, h => by
    show SStep.field a :: SPath.canonical p f = _
    rw [canonical_id p h]
  | .payload a b :: p, h => by
    show SStep.payload a b :: SPath.canonical p f = _
    rw [canonical_id p h]
  | .index a :: p, h => by
    have h' : ∀ x ∈ a :: SPath.subscripts p, f x = x := h
    show SStep.index (f a) :: SPath.canonical p f = _
    rw [canonical_id p fun x hx => h' x (List.mem_cons_of_mem _ hx), h' a List.mem_cons_self]

/-! ## What the reads of a join add -/

/-- A state as a join's reads leave it: they add nodes, aliases and facts of
other sources than a join. -/
structure Grown (s t : State σ) : Prop where
  nodes : ∀ n ∈ s.nodes, n ∈ t.nodes
  aliases : ∀ a ∈ s.aliases, a ∈ t.aliases
  roots : t.roots = s.roots
  names : t.names = s.names
  known : t.known = s.known
  carried : t.carried = s.carried
  facts : ∀ f ∈ t.facts, f ∈ s.facts ∨ f.source ≠ FactSource.join

theorem Grown.refl (s : State σ) : Grown s s :=
  ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem Grown.trans {a b c : State σ} (h : Grown a b) (h' : Grown b c) : Grown a c :=
  ⟨fun n hn => h'.nodes n (h.nodes n hn), fun n hn => h'.aliases n (h.aliases n hn), h'.roots.trans h.roots,
    h'.names.trans h.names, h'.known.trans h.known, h'.carried.trans h.carried, fun f hf => by
      rcases h'.facts f hf with h1 | h1
      · exact h.facts f h1
      · exact Or.inr h1⟩

theorem Grown.below {s t u : State σ} (h : Grown s t) (h' : Below t u) : Below s u :=
  ⟨fun n hn => h'.nodes n (h.nodes n hn), fun a ha => h'.aliases a (h.aliases a ha)⟩

theorem Grown.rootVer {s t : State σ} (h : Grown s t) (r : String) : t.rootVer r = s.rootVer r := by
  unfold State.rootVer
  rw [h.roots]

theorem Grown.projectionOf {s t : State σ} (h : Grown s t) (r : String) : t.projectionOf r = s.projectionOf r := by
  unfold State.projectionOf State.formal?
  rw [h.known, h.names]

theorem grown_addFact (st : State σ) (id : String) (c : Cond) (s : Stated) {src : FactSource}
    (hs : src ≠ FactSource.join) : Grown st (st.addFact id c s src) := by
  unfold State.addFact
  split
  · exact Grown.refl st
  · refine ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, fun f hf => ?_⟩
    rcases List.mem_append.1 hf with h | h
    · exact Or.inl h
    · right
      rw [List.mem_singleton.1 h]
      exact hs

theorem grown_addNode (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    Grown st (st.addNode name k ty) := by
  unfold State.addNode
  split
  · exact Grown.refl st
  · exact ⟨fun n h => List.mem_cons_of_mem _ h, fun _ h => h, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem grown_alias (st : State σ) (name x : String) : Grown st (st.alias name x) := by
  unfold State.alias
  split
  · exact Grown.refl st
  · exact ⟨fun _ h => h, fun n h => List.mem_cons_of_mem _ h, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem grown_foldl {α : Type} {g : State σ → α → State σ} (hg : ∀ s a, Grown s (g s a)) :
    ∀ (l : List α) (s : State σ), Grown s (l.foldl g s)
  | [], s => Grown.refl s
  | a :: l, s => (hg s a).trans (grown_foldl hg l (g s a))

theorem grown_addTypeFacts (st : State σ) (site value : String) (ty : σ.Ty) :
    Grown st (st.addTypeFacts site value ty) := by
  unfold State.addTypeFacts
  apply grown_foldl
  intro s a
  obtain ⟨x, i⟩ := a
  exact grown_addFact _ _ _ _ (by decide)

theorem grown_addValue (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    Grown st (st.addValue name v ty) := by
  unfold State.addValue
  split
  · exact Grown.refl st
  · exact (grown_addNode _ _ _ _).trans (grown_addTypeFacts _ _ _ _)

theorem grown_readVer (st : State σ) (name ver : String) (path : SPath) : Grown st (st.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  split
  · exact Grown.refl st
  · split
    · exact (grown_alias _ _ _).trans (grown_addTypeFacts _ _ _ _)
    · exact grown_addValue _ _ _ _

theorem grown_readInto (st : State σ) (name root : String) (path : SPath) :
    Grown st (st.readInto name root path) := by
  unfold State.readInto
  repeat' split
  all_goals first
    | exact grown_readVer _ _ _ _
    | exact grown_addValue _ _ _ _
    | exact Grown.refl _

theorem grown_measureRead (st : State σ) (name x m : String) : Grown st (st.measureRead name x m) := by
  unfold State.measureRead
  dsimp only
  split
  · refine (grown_addValue _ _ _ _).trans (grown_foldl ?_ _ _)
    intro s a
    obtain ⟨f, i⟩ := a
    exact grown_addFact _ _ _ _ (by decide)
  · exact Grown.refl _

theorem addTypeFacts_nodes (st : State σ) (site value : String) (ty : σ.Ty) :
    (st.addTypeFacts site value ty).nodes = st.nodes := by
  unfold State.addTypeFacts
  apply foldl_preserves State.nodes
  intro s a
  obtain ⟨x, i⟩ := a
  exact addFact_nodes _ _ _ _ _

theorem addTypeFacts_canon (st : State σ) (site value : String) (ty : σ.Ty) (x : String) :
    (st.addTypeFacts site value ty).canon x = st.canon x := by
  unfold State.addTypeFacts
  apply foldl_preserves (fun s : State σ => s.canon x)
  intro s a
  obtain ⟨y, i⟩ := a
  exact addFact_canon _ _ _ _ _ _

/-- A name neither a node nor an alias has. -/
structure New (st : State σ) (x : String) : Prop where
  node : st.has x = false
  alias : ∀ a ∈ st.aliases, a.1 ≠ x

theorem unused_new (st : State σ) (x : String) : New st (st.unused x) := by
  have h := RelSubst.freshName_not_mem ([] ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) x
  simp only [List.mem_append, not_or] at h
  refine ⟨?_, fun a ha e => h.1.1.2 (List.mem_map.2 ⟨a, ha, e⟩)⟩
  cases hh : st.has (st.unused x)
  · rfl
  · obtain ⟨n, hn, e⟩ := node_of_has hh
    exact absurd (List.mem_map.2 ⟨n, hn, e⟩) h.1.1.1.2

theorem addValue_new {st : State σ} {x : String} (h : New st x) (v : SVal) (ty : σ.Ty) :
    (⟨x, .val v, ty⟩ : SNode σ) ∈ (st.addValue x v ty).nodes ∧ (st.addValue x v ty).canon x = x := by
  refine ⟨?_, ?_⟩
  · rw [addValue_nodes, addNode_nodes st x _ ty h.node]
    exact List.mem_cons_self
  · rw [addValue_canon, canon_of_alias h.alias]

/-- The read a join makes of a joined version: the state then has it as a
node, by the name the new name stands for. -/
theorem readInto_node {cur J : State σ} {name r jv j : String} {ins : List String} {ty ty' : σ.Ty} {p : SPath}
    (hJ : J.WellFormed = true) (hle : Below (cur.readInto name r p) J) (hr : cur.rootVer r = some jv)
    (hpr : cur.projectionOf r = none) (hjv : (⟨jv, .ver (.joined j ins), ty⟩ : SNode σ) ∈ cur.nodes)
    (hty : pathTy σ ty p = some ty') (hsub : ∀ x ∈ p.subscripts, J.has x = true) (hnew : New cur name) :
    ∃ n ∈ (cur.readInto name r p).nodes, n.name = (cur.readInto name r p).canon name ∧
      n.kind = .val (.read jv p) := by
  have hc : Below cur J := (grown_readInto cur name r p).below hle
  have hcan : p.canonical cur.canon = p := canonical_id p fun x hx => canon_below hc hJ (hsub x hx)
  have hnode : cur.node? jv = some ⟨jv, .ver (.joined j ins), ty⟩ := node?_below hc hJ hjv
  have htyv : cur.tyOf jv = some ty := tyOf_below hc hJ hjv
  have hri : cur.readInto name r p = cur.readVer name jv p := by
    unfold State.readInto
    rw [hr]
    dsimp only
    rw [hpr]
  rw [hri]
  have hrv : cur.readVer name jv p =
      match (cur.nodes.find? fun m => match m.kind with
        | .val (.read u q) => u == jv && q == p && σ.sameTy ty' m.ty
        | _ => false).map (·.name) with
      | some x => (cur.alias name x).addTypeFacts name x ty'
      | none => cur.addValue name (.read jv p) ty' := by
    unfold State.readVer
    dsimp only
    rw [hcan, htyv, hnode]
    simp only [Option.bind_some, hty]
    cases p <;> rfl
  rw [hrv]
  cases hf : cur.nodes.find? fun m => match m.kind with
      | .val (.read u q) => u == jv && q == p && σ.sameTy ty' m.ty
      | _ => false with
  | none =>
    simp only [Option.map_none]
    obtain ⟨h1, h2⟩ := addValue_new hnew (.read jv p) ty'
    exact ⟨_, h1, h2.symm, rfl⟩
  | some m =>
    simp only [Option.map_some]
    have hm : m ∈ cur.nodes := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    have hkind : m.kind = .val (.read jv p) := by
      obtain ⟨a, k, t⟩ := m
      dsimp only at hk ⊢
      split at hk
      · simp only [Bool.and_eq_true, beq_iff_eq] at hk
        rw [hk.1.1, hk.1.2]
      · cases hk
    refine ⟨m, by rw [addTypeFacts_nodes, alias_nodes]; exact hm, ?_, hkind⟩
    rw [addTypeFacts_canon]
    have hne : name ≠ m.name := by
      intro e
      have h1 := hnew.node
      rw [e, has_of_mem hm] at h1
      cases h1
    have hcm : cur.canon m.name = m.name := canon_below hc hJ (has_of_mem (hc.nodes m hm))
    have hb : (name == m.name || cur.has name) = false := by
      rw [hnew.node]
      simpa using hne
    unfold State.alias
    rw [hb]
    show m.name = (((name, cur.canon m.name) :: cur.aliases).lookup name).getD name
    simp [List.lookup_cons, hcm]

/-- The measure a join reads of that read. -/
theorem measureRead_node {cur : State σ} {name x m : String} {n : SNode σ} (hn : cur.tyOf (cur.canon x) = some n.ty)
    (hname : n.name = cur.canon x) (hnew : New cur name) :
    (⟨name, .val (.measure n.name m), σ.int 64 false⟩ : SNode σ) ∈ (cur.measureRead name x m).nodes ∧
      (cur.measureRead name x m).canon name = name := by
  obtain ⟨h1, h2⟩ := addValue_new hnew (.measure (cur.canon x) m) (σ.int 64 false)
  unfold State.measureRead
  dsimp only
  rw [hn]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [foldl_preserves State.nodes]
    · rw [hname]
      exact h1
    · intro s a
      obtain ⟨f, i⟩ := a
      exact addFact_nodes _ _ _ _ _
  · refine (foldl_preserves (fun s : State σ => s.canon name) ?_ _ _).trans h2
    intro s a
    obtain ⟨f, i⟩ := a
    exact addFact_canon _ _ _ _ _ _

end Bounds
end StateProof
end Kernel
