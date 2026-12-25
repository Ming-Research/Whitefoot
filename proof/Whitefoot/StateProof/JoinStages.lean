import Whitefoot.StateProof.Values

/-!
# What each stage of a join changes

`join` (`StateJoin.lean`) is made in stages: what it takes from its inputs
(`joinBase`), the joined versions (`joinVersions`), the joined values of the
places whose inputs differ (`joinPlaces`), the bounds and carried forms
(`joinBounds`), and the bounds of the parts of joined values (`verParts`). These lemmas say of each stage which parts of the state it
keeps, adds to or sets, so that a proof about a join reads them instead of
unfolding it:

- `join_stages` gives a join as its last two stages over the versions;
- `VersionsMade` and `joinVersions_roots`, `joinVersions_nodes` say what the
  joined versions change: nodes are added and the roots that take one are
  set;
- `Grows` says that the later stages only add nodes, names of older values,
  facts and carried forms, and keep the roots, names, known referents and
  joins (`joinPlaces_grows`, `joinBounds_grows`), and `NewNamed` that each
  node they add has a name the join gives;
- `joinBounds_facts` says that each fact the last stage adds is a bound of
  this join.

`joinFormed_parts` gives what `joinFormed` checks as propositions, the
checks that two facts, relations or descriptors are written alike giving
that they are equal (`fact_same_eq`, `rel_same_eq`, `formals_same_eq`).
-/

namespace Kernel
namespace StateProof
namespace JoinStages

open Growing ValueActs
open CallReads (Prefixed prefixed_append prefixed_more unused_prefixed)

variable {σ : StateSetting}

/-! ### Tests that two things are one -/

theorem listSame_eq {α : Type} {eq : α → α → Bool} (h : ∀ a b, eq a b = true → a = b) :
    ∀ l l' : List α, State.listSame eq l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h' => by simp [State.listSame] at h'
  | _ :: _, [], h' => by simp [State.listSame] at h'
  | a :: as, b :: bs, h' => by
    simp only [State.listSame, Bool.and_eq_true] at h'
    rw [h a b h'.1, listSame_eq h as bs h'.2]

theorem listSame_left {α : Type} {eq : α → α → Bool} :
    ∀ l l' : List α, State.listSame eq l l' = true → ∀ a ∈ l, ∃ b ∈ l', eq a b = true
  | [], _, _, _, ha => by cases ha
  | _ :: _, [], h', _, _ => by simp [State.listSame] at h'
  | x :: as, b :: bs, h', a, ha => by
    simp only [State.listSame, Bool.and_eq_true] at h'
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h'.1⟩
    · obtain ⟨c, hc, he⟩ := listSame_left as bs h'.2 a ha
      exact ⟨c, List.mem_cons_of_mem _ hc, he⟩

theorem listSame_right {α : Type} {eq : α → α → Bool} :
    ∀ l l' : List α, State.listSame eq l l' = true → ∀ b ∈ l', ∃ a ∈ l, eq a b = true
  | _, [], _, _, hb => by cases hb
  | [], _ :: _, h', _, _ => by simp [State.listSame] at h'
  | a :: as, x :: bs, h', b, hb => by
    simp only [State.listSame, Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h'.1⟩
    · obtain ⟨c, hc, he⟩ := listSame_right as bs h'.2 b hb
      exact ⟨c, List.mem_cons_of_mem _ hc, he⟩

theorem rel_same_eq : ∀ a b : Rel, Rel.same a b = true → a = b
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
  | .unchanged t, b, h => by
    cases b with
    | unchanged t' =>
      simp only [Rel.same] at h
      rw [rel_term_beq_eq t t' h]
    | _ => simp [Rel.same] at h
  | .paired a c, b, h => by
    cases b with
    | paired a' c' =>
      simp only [Rel.same, Bool.and_eq_true] at h
      rw [rel_term_beq_eq a a' h.1, rel_term_beq_eq c c' h.2]
    | _ => simp [Rel.same] at h
  | .bare t, b, h => by
    cases b with
    | bare t' =>
      simp only [Rel.same] at h
      rw [rel_term_beq_eq t t' h]
    | _ => simp [Rel.same] at h

theorem binder_same_eq (a b : Binder) (h : (a.var == b.var && a.lo.beq b.lo && a.hi.beq b.hi) = true) :
    a = b := by
  obtain ⟨x, l, u⟩ := a
  obtain ⟨x', l', u'⟩ := b
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h1, rel_term_beq_eq l l' h2, rel_term_beq_eq u u' h3]

theorem stated_same_eq (a b : Stated) (h : Stated.same a b = true) : a = b := by
  cases a with
  | rel r =>
    cases b with
    | rel r' =>
      simp only [Stated.same] at h
      rw [rel_same_eq r r' h]
    | range c' => simp [Stated.same] at h
  | range c =>
    cases b with
    | rel r' => simp [Stated.same] at h
    | range c' =>
      obtain ⟨n, bs, gs, cs⟩ := c
      obtain ⟨n', bs', gs', cs'⟩ := c'
      simp only [Stated.same, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      rw [h1, listSame_eq binder_same_eq bs bs' h2, listSame_eq rel_same_eq gs gs' h3,
        listSame_eq rel_same_eq cs cs' h4]

theorem fact_same_eq (f g : Fact) (h : Fact.same f g = true) : f = g := by
  obtain ⟨i, c, s, src, rt⟩ := f
  obtain ⟨i', c', s', src', rt'⟩ := g
  simp only [Fact.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [h1, h2, stated_same_eq s s' h3, h4, h5]

theorem readUse_same_eq (a b : ReadUse) (h : ReadUse.same a b = true) : a = b := by
  obtain ⟨sc, r, t, sel⟩ := a
  obtain ⟨sc', r', t', sel'⟩ := b
  simp only [ReadUse.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [h1, h2, rel_term_beq_eq t t' h3, listSame_eq binder_same_eq sc sc' h4]

theorem formals_same_eq (a b : FormalReads) (h : FormalReads.same a b = true) : a = b := by
  obtain ⟨p, c, m, ps, bv, r, rd, wr, rq, po⟩ := a
  obtain ⟨p', c', m', ps', bv', r', rd', wr', rq', po'⟩ := b
  simp only [FormalReads.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  rw [h1, h2, h3, h4, h5, h6, h7, h8, listSame_eq readUse_same_eq rq rq' h9,
    listSame_eq readUse_same_eq po po' h10]

theorem sameFormals_eq {a b : State σ} (h : a.sameFormals b = true) : a.known = b.known := by
  refine listSame_eq (fun x y hxy => ?_) a.known b.known h
  obtain ⟨r, d⟩ := x
  obtain ⟨r', d'⟩ := y
  simp only [Bool.and_eq_true, beq_iff_eq] at hxy
  rw [hxy.1, formals_same_eq d d' hxy.2]

/-! ### Names the join gives -/

theorem prefixed_iff {j x : String} : Prefixed j x ↔ x.startsWith (j ++ " ") = true :=
  String.startsWith_string_iff.symm

theorem joinedVer_prefixed (j r : String) : Prefixed j (joinedVer j r) := prefixed_append j r

theorem joinedVer_inj {j r r' : String} (h : joinedVer j r = joinedVer j r') : r = r' :=
  (String.append_right_inj (j ++ " ")).mp h

/-! ### Growing a state -/

/-- `T` is `S` with nodes, names of older values, facts and carried forms
added, and the same roots, names, known referents and joins. -/
structure Grows (S T : State σ) : Prop where
  nodes : S.nodes <:+ T.nodes
  aliases : S.aliases <:+ T.aliases
  facts : S.facts <+: T.facts
  carried : S.carried <+: T.carried
  roots : T.roots = S.roots
  names : T.names = S.names
  known : T.known = S.known
  joins : T.joins = S.joins

theorem Grows.refl (S : State σ) : Grows S S :=
  ⟨List.suffix_refl _, List.suffix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩

theorem Grows.trans {A B C : State σ} (h : Grows A B) (h' : Grows B C) : Grows A C :=
  ⟨h.nodes.trans h'.nodes, h.aliases.trans h'.aliases, h.facts.trans h'.facts, h.carried.trans h'.carried,
    h'.roots.trans h.roots, h'.names.trans h.names, h'.known.trans h.known, h'.joins.trans h.joins⟩

theorem addFact_grows (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : Grows st (st.addFact id c s src route) := by
  unfold State.addFact
  split
  · exact Grows.refl st
  · exact ⟨List.suffix_refl _, List.suffix_refl _, List.prefix_append _ _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩

theorem carry_grows (st : State σ) (id : String) (r : Rel) : Grows st (st.carry id r) := by
  unfold State.carry
  split
  · exact Grows.refl st
  · exact ⟨List.suffix_refl _, List.suffix_refl _, List.prefix_refl _, List.prefix_append _ _, rfl, rfl, rfl, rfl⟩

theorem addNode_grows (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    Grows st (st.addNode name k ty) := by
  unfold State.addNode
  split
  · exact Grows.refl st
  · exact ⟨List.suffix_cons _ _, List.suffix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩

theorem alias_grows (st : State σ) (name x : String) : Grows st (st.alias name x) := by
  unfold State.alias
  split
  · exact Grows.refl st
  · exact ⟨List.suffix_refl _, List.suffix_cons _ _, List.prefix_refl _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩

theorem foldl_grows {α : Type} {g : State σ → α → State σ} (hg : ∀ s a, Grows s (g s a)) :
    ∀ (l : List α) (s : State σ), Grows s (l.foldl g s)
  | [], s => Grows.refl s
  | a :: l, s => by
    rw [List.foldl_cons]
    exact (hg s a).trans (foldl_grows hg l (g s a))

theorem addTypeFacts_grows (st : State σ) (site x : String) (ty : σ.Ty) :
    Grows st (st.addTypeFacts site x ty) := by
  unfold State.addTypeFacts
  apply foldl_grows
  intro s a
  obtain ⟨t, i⟩ := a
  exact addFact_grows _ _ _ _ _ _

theorem addValue_grows (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    Grows st (st.addValue name sv ty) := by
  unfold State.addValue
  split
  · exact Grows.refl st
  · exact (addNode_grows st name _ ty).trans (addTypeFacts_grows _ _ _ _)

theorem readVer_grows (st : State σ) (name ver : String) (path : SPath) :
    Grows st (st.readVer name ver path) := by
  rw [readVer_eq]
  cases (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
  | none => exact Grows.refl st
  | some ty =>
    dsimp only
    cases olderRead st ver (path.canonical st.canon) ty with
    | none => exact addValue_grows _ _ _ _
    | some x => exact (alias_grows st name x).trans (addTypeFacts_grows _ _ _ _)

theorem readInto_grows (st : State σ) (name root : String) (path : SPath) :
    Grows st (st.readInto name root path) := by
  unfold State.readInto
  repeat' split
  all_goals first
    | exact readVer_grows _ _ _ _
    | exact addValue_grows _ _ _ _
    | exact Grows.refl _

theorem measureRead_grows (st : State σ) (name x m : String) : Grows st (st.measureRead name x m) := by
  unfold State.measureRead
  dsimp only
  split
  · refine (addValue_grows st name _ _).trans (foldl_grows ?_ _ _)
    intro s a
    obtain ⟨f, i⟩ := a
    exact addFact_grows _ _ _ _ _ _
  · exact Grows.refl _

/-- Each node of `T` that `S` lacks has a name the join gives. -/
def NewNamed (j : String) (S T : State σ) : Prop := ∀ n ∈ T.nodes, n ∈ S.nodes ∨ Prefixed j n.name

theorem NewNamed.refl (j : String) (S : State σ) : NewNamed j S S := fun _ h => Or.inl h

theorem NewNamed.trans {j : String} {A B C : State σ} (h : NewNamed j A B) (h' : NewNamed j B C) :
    NewNamed j A C := by
  intro n hn
  rcases h' n hn with hn | hn
  · exact h n hn
  · exact Or.inr hn

theorem newNamed_of_nodes {j : String} {S T : State σ} (h : T.nodes = S.nodes) : NewNamed j S T := by
  intro n hn
  rw [h] at hn
  exact Or.inl hn

theorem addNode_newNamed {j : String} (st : State σ) {name : String} (h : Prefixed j name) (k : NodeKind)
    (ty : σ.Ty) : NewNamed j st (st.addNode name k ty) := by
  intro n hn
  unfold State.addNode at hn
  split at hn
  · exact Or.inl hn
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact Or.inr h
    · exact Or.inl hn

theorem addValue_newNamed {j : String} (st : State σ) {name : String} (h : Prefixed j name) (sv : SVal)
    (ty : σ.Ty) : NewNamed j st (st.addValue name sv ty) := by
  intro n hn
  rw [addValue_nodes] at hn
  exact addNode_newNamed st h _ ty n hn

theorem readVer_newNamed {j : String} (st : State σ) {name : String} (h : Prefixed j name) (ver : String)
    (path : SPath) : NewNamed j st (st.readVer name ver path) := by
  rw [readVer_eq]
  cases (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
  | none => exact NewNamed.refl j st
  | some ty =>
    dsimp only
    cases olderRead st ver (path.canonical st.canon) ty with
    | none => exact addValue_newNamed st h _ _
    | some x => exact newNamed_of_nodes (aliased_nodes st name x ty)

theorem readInto_newNamed {j : String} (st : State σ) {name : String} (h : Prefixed j name) (root : String)
    (path : SPath) : NewNamed j st (st.readInto name root path) := by
  unfold State.readInto
  repeat' split
  all_goals first
    | exact readVer_newNamed _ h _ _
    | exact addValue_newNamed _ h _ _
    | exact NewNamed.refl _ _

theorem measureRead_newNamed {j : String} (st : State σ) {name : String} (h : Prefixed j name) (x m : String) :
    NewNamed j st (st.measureRead name x m) := by
  unfold State.measureRead
  dsimp only
  split
  · refine (addValue_newNamed st h (.measure (st.canon x) m) (σ.int 64 false)).trans (newNamed_of_nodes ?_)
    rw [foldl_preserves State.nodes]
    intro s a
    obtain ⟨f, i⟩ := a
    exact addFact_nodes _ _ _ _ _
  · exact NewNamed.refl _ _

/-! ### The inputs -/

theorem mem_joinInputs {inputs : List (State σ)} {i : Nat} {s : State σ} :
    (i, s) ∈ joinInputs inputs ↔ inputs[i]? = some s := by
  unfold joinInputs
  constructor
  · intro h
    obtain ⟨⟨s', i'⟩, hz, he⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    rw [← h1, ← h2]
    exact List.mk_mem_zipIdx_iff_getElem?.1 hz
  · intro h
    exact List.mem_map.2 ⟨(s, i), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl⟩

theorem mem_joinRemaining {inputs : List (State σ)} {i : Nat} {s : State σ} :
    (i, s) ∈ joinRemaining σ inputs ↔ inputs[i]? = some s ∧ basisContradictory σ s = false := by
  unfold joinRemaining
  rw [List.mem_filter, mem_joinInputs]
  simp

theorem mem_liveInputs {inputs : List (State σ)} {i : Nat} {s : State σ} (h : (i, s) ∈ liveInputs σ inputs) :
    inputs[i]? = some s := by
  unfold liveInputs at h
  split at h
  · exact mem_joinInputs.1 h
  · exact (mem_joinRemaining.1 h).1

theorem liveInputs_ne {inputs : List (State σ)} (hne : inputs ≠ []) : liveInputs σ inputs ≠ [] := by
  unfold liveInputs
  split
  · unfold joinInputs
    cases inputs with
    | nil => exact absurd rfl hne
    | cons x xs => simp [List.zipIdx_cons]
  · next hr =>
    intro h
    rw [h] at hr
    exact hr rfl

/-- Where an input remains, the join is made from the inputs that remain. -/
theorem liveInputs_remaining {inputs : List (State σ)} {p : Nat × State σ} (h : p ∈ joinRemaining σ inputs) :
    liveInputs σ inputs = joinRemaining σ inputs := by
  unfold liveInputs
  split
  · next hr =>
    rw [List.isEmpty_iff.1 hr] at h
    cases h
  · rfl

/-! ### The stages of `join` -/

/-- A join's state once its joined versions are made. -/
def versionsOf (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ) : State σ :=
  joinVersions j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)

/-- What the join has made once its places are done. -/
def placesOf (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ) : JoinPlaced σ :=
  joinPlaces j fork (joinRemaining σ inputs) (declaredOrder first (joinedRoots (liveInputs σ inputs) first))
    (versionsOf j fork inputs first)

/-- Ordering roots by their declarations keeps them. -/
theorem mem_declaredOrder {st : State σ} {rs : List (String × String)} {q : String × String} :
    q ∈ declaredOrder st rs ↔ q ∈ rs :=
  List.mem_mergeSort

theorem declaredOrder_nodup {st : State σ} {rs : List (String × String)} (h : (rs.map (·.1)).Nodup) :
    ((declaredOrder st rs).map (·.1)).Nodup :=
  ((List.mergeSort_perm rs _).map _).nodup_iff.2 h

/-- A join of some inputs, by its stages over the first input it is made
from. -/
theorem join_stages {j : String} {fork : State σ} {inputs : List (State σ)} (hne : inputs ≠ []) :
    ∃ k first, (k, first) ∈ liveInputs σ inputs ∧
      joinWhole σ j fork inputs = if (joinRemaining σ inputs).isEmpty then (placesOf j fork inputs first).1
        else joinBounds σ j fork (joinRemaining σ inputs) (placesOf j fork inputs first).2.1
          (placesOf j fork inputs first).2.2 (placesOf j fork inputs first).1 := by
  cases h : liveInputs σ inputs with
  | nil => exact absurd h (liveInputs_ne hne)
  | cons p rest =>
    obtain ⟨k, first⟩ := p
    refine ⟨k, first, List.mem_cons_self, ?_⟩
    simp only [Kernel.joinWhole, placesOf, versionsOf, h]

/-! ### The nodes of the inputs together -/

private theorem union_grows : ∀ (l : List (State σ)) (acc : List (SNode σ)), ∀ n ∈ acc,
    n ∈ l.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc
  | [], _, _, h => h
  | s :: l, acc, n, h => by
    rw [List.foldl_cons]
    exact union_grows l _ n (List.mem_append_right _ h)

private theorem union_mem : ∀ (l : List (State σ)) (acc : List (SNode σ)) (n : SNode σ),
    n ∈ l.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc →
      n ∈ acc ∨ ∃ s ∈ l, n ∈ s.nodes
  | [], _, _, h => Or.inl h
  | s :: l, acc, n, h => by
    rw [List.foldl_cons] at h
    rcases union_mem l _ n h with h | ⟨t, ht, h⟩
    · rcases List.mem_append.1 h with h | h
      · exact Or.inr ⟨s, List.mem_cons_self, (List.mem_filter.1 h).1⟩
      · exact Or.inl h
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

private theorem union_has : ∀ (l : List (State σ)) (acc : List (SNode σ)), ∀ s ∈ l, ∀ n ∈ s.nodes,
    ∃ m ∈ l.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc,
      m.name = n.name
  | [], _, _, h, _, _ => by cases h
  | t :: l, acc, s, hs, n, hn => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hs with rfl | hs
    · cases ha : acc.any (·.name == n.name) with
      | true =>
        obtain ⟨m, hm, he⟩ := List.any_eq_true.1 ha
        exact ⟨m, union_grows l _ m (List.mem_append_right _ hm), beq_iff_eq.1 he⟩
      | false =>
        exact ⟨n, union_grows l _ n (List.mem_append_left _ (List.mem_filter.2 ⟨hn, by simp [ha]⟩)), rfl⟩
    · exact union_has l _ s hs n hn

/-- Each node of the inputs together is a node of the fork or of an input. -/
theorem mem_unionNodes {fork : State σ} {inputs : List (State σ)} {n : SNode σ}
    (h : n ∈ State.unionNodes fork inputs) : n ∈ fork.nodes ∨ ∃ s ∈ inputs, n ∈ s.nodes :=
  union_mem inputs fork.nodes n h

/-- The inputs together have a node of each name an input has. -/
theorem unionNodes_name {fork s : State σ} {inputs : List (State σ)} (hs : s ∈ inputs) {n : SNode σ}
    (hn : n ∈ s.nodes) : ∃ m ∈ State.unionNodes fork inputs, m.name = n.name :=
  union_has inputs fork.nodes s hs n hn

/-! ### The joined versions -/

/-- `T` is `S` with nodes added and roots set. -/
structure VersionsMade (S T : State σ) : Prop where
  nodes : S.nodes <:+ T.nodes
  aliases : T.aliases = S.aliases
  facts : T.facts = S.facts
  carried : T.carried = S.carried
  names : T.names = S.names
  known : T.known = S.known
  joins : T.joins = S.joins

theorem joinVersion_made (j : String) (inputs : List (State σ)) (st : State σ) (rv : String × String) :
    VersionsMade st (joinVersion j inputs st rv) := by
  unfold joinVersion
  split
  · unfold State.addNode
    split
    · exact ⟨List.suffix_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨List.suffix_cons _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨List.suffix_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem joinVersions_made (j : String) (inputs : List (State σ)) :
    ∀ (l : List (String × String)) (st : State σ), VersionsMade st (joinVersions j inputs l st)
  | [], _ => ⟨List.suffix_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | rv :: l, st => by
    have h := joinVersion_made j inputs st rv
    have h' := joinVersions_made j inputs l (joinVersion j inputs st rv)
    exact ⟨h.nodes.trans h'.nodes, h'.aliases.trans h.aliases, h'.facts.trans h.facts,
      h'.carried.trans h.carried, h'.names.trans h.names, h'.known.trans h.known, h'.joins.trans h.joins⟩

theorem joinVersion_newNamed (j : String) (inputs : List (State σ)) (st : State σ) (rv : String × String) :
    NewNamed j st (joinVersion j inputs st rv) := by
  unfold joinVersion
  split
  · exact addNode_newNamed st (joinedVer_prefixed j rv.1) _ _
  · exact NewNamed.refl j st

theorem joinVersions_newNamed (j : String) (inputs : List (State σ)) :
    ∀ (l : List (String × String)) (st : State σ), NewNamed j st (joinVersions j inputs l st)
  | [], st => NewNamed.refl j st
  | rv :: l, st => (joinVersion_newNamed j inputs st rv).trans (joinVersions_newNamed j inputs l _)

private theorem joinVersion_some {j : String} {inputs : List (State σ)} {st : State σ} {rv : String × String}
    {ty : σ.Ty} (h : st.tyOf rv.2 = some ty) :
    joinVersion j inputs st rv =
      (st.addNode (joinedVer j rv.1) (.ver (.joined j (inputs.map fun s => (s.rootVer rv.1).getD rv.2)))
        ty).setRoot rv.1 (joinedVer j rv.1) := by
  unfold joinVersion
  rw [h]

private theorem has_of_suffix {S T : State σ} (h : S.nodes <:+ T.nodes) {x : String} (hx : S.has x = true) :
    T.has x = true := has_of_sub (fun _ hn => h.subset hn) hx

/-- Each root after the joined versions are made is one that took a joined
version, at it, or one that took none, at the version it had. -/
theorem joinVersions_roots (j : String) (inputs : List (State σ)) :
    ∀ (l : List (String × String)) (st : State σ), (∀ q ∈ l, st.has q.2 = true) →
      ∀ rv ∈ (joinVersions j inputs l st).roots,
        (∃ q ∈ l, rv = (q.1, joinedVer j q.1)) ∨ (rv ∈ st.roots ∧ ∀ q ∈ l, q.1 ≠ rv.1)
  | [], _, _, _, h => Or.inr ⟨h, fun _ hq => by cases hq⟩
  | p :: l, st, hhas, rv, h => by
    have hmade := joinVersion_made j inputs st p
    rcases joinVersions_roots j inputs l (joinVersion j inputs st p)
        (fun q hq => has_of_suffix hmade.nodes (hhas q (List.mem_cons_of_mem _ hq))) rv h with
      ⟨q, hq, he⟩ | ⟨hm, hno⟩
    · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, he⟩
    · obtain ⟨ty, hty⟩ := tyOf_of_has (hhas p List.mem_cons_self)
      rw [joinVersion_some hty] at hm
      unfold State.setRoot at hm
      dsimp only at hm
      rw [addNode_roots] at hm
      rcases List.mem_cons.1 hm with he | hm
      · exact Or.inl ⟨p, List.mem_cons_self, he⟩
      · obtain ⟨hm, hne⟩ := List.mem_filter.1 hm
        refine Or.inr ⟨hm, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · intro he
          simp [he] at hne
        · exact hno q hq

/-- A root of a state is still one once the joined versions are made. -/
theorem joinVersions_keeps (j : String) (inputs : List (State σ)) (r : String) :
    ∀ (l : List (String × String)) (st : State σ), st.rootVer r ≠ none →
      (joinVersions j inputs l st).rootVer r ≠ none
  | [], _, h => h
  | p :: l, st, h => by
    refine joinVersions_keeps j inputs r l (joinVersion j inputs st p) ?_
    cases ht : st.tyOf p.2 with
    | none =>
      unfold joinVersion
      rw [ht]
      exact h
    | some ty =>
      rw [joinVersion_some ht]
      by_cases he : r = p.1
      · rw [he, setRoot_rootVer_self]
        exact fun h' => by cases h'
      · rw [setRoot_rootVer_ne _ _ he, addNode_rootVer]
        exact h

/-- The node of each joined version, at the type the root's version has. -/
theorem joinVersions_nodes (j : String) (inputs : List (State σ)) :
    ∀ (l : List (String × String)) (st : State σ), (∀ q ∈ l, st.has q.2 = true) →
      (∀ q ∈ l, st.has (joinedVer j q.1) = false) → (l.map (·.1)).Nodup →
      ∀ q ∈ l, ∀ ty, st.tyOf q.2 = some ty →
        (⟨joinedVer j q.1, .ver (.joined j (inputs.map fun s => (s.rootVer q.1).getD q.2)), ty⟩ : SNode σ) ∈
          (joinVersions j inputs l st).nodes
  | [], _, _, _, _, _, hq, _, _ => by cases hq
  | p :: l, st, hhas, hnew, hnd, q, hq, ty, hty => by
    have hmade := joinVersion_made j inputs st p
    obtain ⟨hp, hnd'⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hq with he | hq'
    · rw [he] at hty ⊢
      refine (joinVersions_made j inputs l (joinVersion j inputs st p)).nodes.subset ?_
      rw [joinVersion_some hty]
      show _ ∈ (st.addNode _ _ _).nodes
      rw [addNode_nodes st _ _ _ (hnew p List.mem_cons_self)]
      exact List.mem_cons_self
    · obtain ⟨pty, hpty⟩ := tyOf_of_has (hhas p List.mem_cons_self)
      have hne : q.1 ≠ p.1 := fun he => hp (List.mem_map.2 ⟨q, hq', he⟩)
      have hstep := joinVersion_some (j := j) (inputs := inputs) hpty
      refine joinVersions_nodes j inputs l (joinVersion j inputs st p)
        (fun q' hq'' => has_of_suffix hmade.nodes (hhas q' (List.mem_cons_of_mem _ hq'')))
        (fun q' hq'' => ?_) hnd' q hq' ty ?_
      · have hne' : q'.1 ≠ p.1 := fun he => hp (List.mem_map.2 ⟨q', hq'', he⟩)
        have hn : joinedVer j q'.1 ≠ joinedVer j p.1 := fun he => hne' (joinedVer_inj he)
        have hold := hnew q' (List.mem_cons_of_mem _ hq'')
        unfold State.has at hold ⊢
        rw [hstep, setRoot_node?, addNode_node?_ne st _ _ _ hn]
        exact hold
      · have hn : q.2 ≠ joinedVer j p.1 := by
          intro he
          have h1 := hhas q (List.mem_cons_of_mem _ hq')
          rw [he, hnew p List.mem_cons_self] at h1
          cases h1
        rw [hstep, setRoot_tyOf, addNode_tyOf_ne st _ _ _ hn]
        exact hty

/-! ### The bounded places -/

theorem bindingPlace_grows (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (acc : JoinPlaced σ)
    (r : String) (ty : σ.Ty) :
    Grows acc.1 (bindingPlace j fork remaining acc r ty).1 ∧
      NewNamed j acc.1 (bindingPlace j fork remaining acc r ty).1 := by
  unfold bindingPlace
  dsimp only
  split
  · split
    · exact ⟨readInto_grows _ _ _ _,
        readInto_newNamed _ (unused_prefixed _ (prefixed_more (joinedVer_prefixed j r) _) []) _ _⟩
    · exact ⟨Grows.refl _, NewNamed.refl _ _⟩
  · exact ⟨Grows.refl _, NewNamed.refl _ _⟩

theorem lengthPlace_grows (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) :
    Grows acc.1 (lengthPlace j fork remaining r acc).1 ∧
      NewNamed j acc.1 (lengthPlace j fork remaining r acc).1 := by
  unfold lengthPlace
  dsimp only
  split
  · split
    · have hname := unused_prefixed acc.1 (prefixed_more (joinedVer_prefixed j r) " value") []
      exact ⟨(readInto_grows _ _ _ _).trans (addValue_grows _ _ _ _),
        (readInto_newNamed _ hname _ _).trans
          (addValue_newNamed _ (unused_prefixed _ (prefixed_more hname _) _) _ _)⟩
    · exact ⟨Grows.refl _, NewNamed.refl _ _⟩
  · exact ⟨Grows.refl _, NewNamed.refl _ _⟩

theorem measurePlace_grows (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) (pm : SPath × String) :
    Grows acc.1 (measurePlace j fork remaining r acc pm).1 ∧
      NewNamed j acc.1 (measurePlace j fork remaining r acc pm).1 := by
  unfold measurePlace
  dsimp only
  split
  · have hname := unused_prefixed acc.1
      (prefixed_more (prefixed_more (joinedVer_prefixed j r) (SPath.key pm.1)) " value") []
    exact ⟨(readInto_grows _ _ _ _).trans (measureRead_grows _ _ _ _),
      (readInto_newNamed _ hname _ _).trans
        (measureRead_newNamed _ (unused_prefixed _ (prefixed_more (prefixed_more hname _) _) _) _ _)⟩
  · exact ⟨Grows.refl _, NewNamed.refl _ _⟩

theorem foldl_placed_grows {α : Type} {j : String} {g : JoinPlaced σ → α → JoinPlaced σ}
    (hg : ∀ acc a, Grows acc.1 (g acc a).1 ∧ NewNamed j acc.1 (g acc a).1) :
    ∀ (l : List α) (acc : JoinPlaced σ), Grows acc.1 (l.foldl g acc).1 ∧ NewNamed j acc.1 (l.foldl g acc).1
  | [], acc => ⟨Grows.refl _, NewNamed.refl _ _⟩
  | a :: l, acc => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := hg acc a
    obtain ⟨h3, h4⟩ := foldl_placed_grows hg l (g acc a)
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem joinPlace_grows (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (acc : JoinPlaced σ)
    (rv : String × String) :
    Grows acc.1 (joinPlace j fork remaining acc rv).1 ∧
      NewNamed j acc.1 (joinPlace j fork remaining acc rv).1 := by
  unfold joinPlace
  split
  · next ty _ =>
    obtain ⟨h1, h2⟩ := bindingPlace_grows j fork remaining acc rv.1 ty
    obtain ⟨h3, h4⟩ := foldl_placed_grows (measurePlace_grows j fork remaining rv.1)
      (measuredPlaces remaining rv.1 ty) (lengthPlace j fork remaining rv.1 (bindingPlace j fork remaining acc rv.1 ty))
    obtain ⟨h5, h6⟩ := lengthPlace_grows j fork remaining rv.1 (bindingPlace j fork remaining acc rv.1 ty)
    exact ⟨h1.trans (h5.trans h3), h2.trans (h6.trans h4)⟩
  · exact ⟨Grows.refl _, NewNamed.refl _ _⟩

theorem joinPlaces_grows (j : String) (fork : State σ) (remaining : List (Nat × State σ))
    (joined : List (String × String)) (st : State σ) :
    Grows st (joinPlaces j fork remaining joined st).1 ∧
      NewNamed j st (joinPlaces j fork remaining joined st).1 :=
  foldl_placed_grows (joinPlace_grows j fork remaining) joined (st, [], [])

/-! ### The bounds -/

theorem joinBounds_grows (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (bs : List Bounded)
    (barred : List String) (st : State σ) : Grows st (joinBounds σ j fork remaining bs barred st) := by
  unfold Kernel.joinBounds
  dsimp only
  apply foldl_grows
  intro s a
  obtain ⟨⟨f, c, k⟩, n⟩ := a
  dsimp only
  cases c <;> cases k <;> dsimp only
  · exact Grows.refl _
  · exact carry_grows _ _ _
  · exact addFact_grows _ _ _ _ _ _
  · exact (addFact_grows _ _ _ _ _ _).trans (carry_grows _ _ _)

theorem joinBounds_nodes (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (bs : List Bounded)
    (barred : List String) (st : State σ) :
    (joinBounds σ j fork remaining bs barred st).nodes = st.nodes := by
  have hcarry : ∀ (s : State σ) (id : String) (r : Rel), (s.carry id r).nodes = s.nodes := by
    intro s id r
    unfold State.carry
    split <;> rfl
  unfold Kernel.joinBounds
  dsimp only
  rw [foldl_preserves State.nodes]
  intro s a
  obtain ⟨⟨f, c, k⟩, n⟩ := a
  dsimp only
  cases c <;> cases k <;> dsimp only
  · exact hcarry _ _ _
  · exact addFact_nodes _ _ _ _ _
  · rw [hcarry, addFact_nodes]

private theorem bound_prefixed (j : String) (n : Nat) : Prefixed j s!"{j} bound {n}" := by
  have h1 : " bound ".toList = " ".toList ++ "bound ".toList := by decide
  unfold Prefixed
  refine ⟨"bound ".toList ++ (toString n).toList, ?_⟩
  first
    | simp only [toString, String.toList_append, h1, List.append_assoc]
    | simp [toString, String.toList_append, h1, List.append_assoc]

/-- Each fact the last stage adds is a bound of this join, under a name the
join gives. -/
theorem joinBounds_facts (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (bs : List Bounded)
    (barred : List String) (st : State σ) : ∀ f ∈ (joinBounds σ j fork remaining bs barred st).facts,
      f ∈ st.facts ∨ (f.source = .join ∧ Prefixed j f.id) := by
  have hcarry : ∀ (s : State σ) (id : String) (r : Rel), (s.carry id r).facts = s.facts := by
    intro s id r
    unfold State.carry
    split <;> rfl
  unfold Kernel.joinBounds
  dsimp only
  refine fun f hf => (foldl_facts_mem (fun (f : Fact) _ => f.source = .join ∧ Prefixed j f.id)
    _ _ ?_ _ f hf).imp id fun ⟨_, _, hq⟩ => hq
  intro s a _ f' hf'
  obtain ⟨⟨f, c, k⟩, n⟩ := a
  dsimp only at hf'
  have hadd : ∀ (r : Rel), f' ∈ (s.addFact s!"{j} bound {n}" [] (.rel r) .join).facts →
      f' ∈ s.facts ∨ (f'.source = .join ∧ Prefixed j f'.id) := by
    intro r h
    rcases addFact_mem s _ _ _ _ none h with h | h
    · exact Or.inl h
    · subst h
      exact Or.inr ⟨rfl, bound_prefixed j n⟩
  cases c <;> cases k <;> dsimp only at hf'
  · exact Or.inl hf'
  · rw [hcarry] at hf'
    exact Or.inl hf'
  · exact hadd _ hf'
  · rw [hcarry] at hf'
    exact hadd _ hf'

/-! ### The join as a whole -/

/-- What the stages after the joined versions do to a join's state. -/
theorem join_grows {j : String} {fork : State σ} {inputs : List (State σ)} (hne : inputs ≠ []) :
    ∃ k first, (k, first) ∈ liveInputs σ inputs ∧
      Grows (placesOf j fork inputs first).1 (joinWhole σ j fork inputs) ∧
      Grows (versionsOf j fork inputs first) (joinWhole σ j fork inputs) ∧
      NewNamed j (versionsOf j fork inputs first) (joinWhole σ j fork inputs) ∧
      ∀ f ∈ (joinWhole σ j fork inputs).facts, f ∈ (placesOf j fork inputs first).1.facts ∨
        (f.source = .join ∧ Prefixed j f.id) := by
  obtain ⟨k, first, hm, he⟩ := join_stages (j := j) (fork := fork) hne
  obtain ⟨h1, h2⟩ := joinPlaces_grows j fork (joinRemaining σ inputs)
    (declaredOrder first (joinedRoots (liveInputs σ inputs) first))
    (versionsOf j fork inputs first)
  refine ⟨k, first, hm, ?_⟩
  rw [he]
  split
  · exact ⟨Grows.refl _, h1, h2, fun _ hf => Or.inl hf⟩
  · have hb := joinBounds_grows j fork (joinRemaining σ inputs) (placesOf j fork inputs first).2.1
      (placesOf j fork inputs first).2.2 (placesOf j fork inputs first).1
    exact ⟨hb, h1.trans hb, h2.trans (newNamed_of_nodes (joinBounds_nodes _ _ _ _ _ _)),
      joinBounds_facts _ _ _ _ _ _⟩

/-- The join a join's state records first is the join itself, over the
inputs the basis did not leave out. -/
theorem joinWhole_head {j : String} {fork : State σ} {inputs : List (State σ)} (hne : inputs ≠ []) :
    ([], j, (joinRemaining σ inputs).map (·.1)) ∈ (joinWhole σ j fork inputs).joins := by
  obtain ⟨k, first, _, _, h, _, _⟩ := join_grows (j := j) (fork := fork) hne
  have hv := joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  have he : (joinWhole σ j fork inputs).joins =
      (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).joins := h.joins.trans hv.joins
  rw [he]
  exact List.mem_append.2 (Or.inl (List.mem_cons.2 (Or.inl rfl)))

/-! ### The bounds of parts -/

theorem addRead_grows (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : Grows st (st.addRead id c s src route) := by
  unfold State.addRead
  split
  · exact addFact_grows _ _ _ _ _ _
  · exact Grows.refl st

theorem placePart_grows (ver : String) (acc : State σ × List (PartKey × String)) (k : PartKey) :
    Grows acc.1 (placePart ver acc k).1 := by
  unfold placePart
  dsimp only
  repeat' split
  all_goals first
    | exact Grows.refl _
    | exact addNode_grows _ _ _ _

theorem foldl_placePart_grows (ver : String) : ∀ (l : List PartKey) (acc : State σ × List (PartKey × String)),
    Grows acc.1 (l.foldl (placePart ver) acc).1
  | [], acc => Grows.refl acc.1
  | k :: l, acc => by
    rw [List.foldl_cons]
    exact (placePart_grows ver acc k).trans (foldl_placePart_grows ver l (placePart ver acc k))

theorem addPart_grows (ver : String) (st : State σ) (b : (PartForm × Int) × Nat) : Grows st (addPart ver st b) :=
  addRead_grows _ _ _ _ _ _

theorem verParts_grows (fork : State σ) (remaining : List (Nat × State σ)) (st : State σ) (ver : JoinedVer σ) :
    Grows st (verParts σ fork remaining st ver) := by
  unfold verParts
  split
  · exact Grows.refl st
  · exact (foldl_placePart_grows ver.1 _ (st, [])).trans (foldl_grows (addPart_grows ver.1) _ _)

/-- The last stage of a join only adds to the state. -/
theorem join_whole_grows (j : String) (fork : State σ) (inputs : List (State σ)) :
    Grows (joinWhole σ j fork inputs) (join σ j fork inputs) :=
  foldl_grows (verParts_grows fork (joinRemaining σ inputs)) _ _

/-- The join a join's state records first is the join itself, over the
inputs the basis did not leave out. -/
theorem join_head {j : String} {fork : State σ} {inputs : List (State σ)} (hne : inputs ≠ []) :
    ([], j, (joinRemaining σ inputs).map (·.1)) ∈ (join σ j fork inputs).joins := by
  rw [(join_whole_grows j fork inputs).joins]
  exact joinWhole_head hne

/-! ### What `joinFormed` checks -/

/-- What `joinFormed` says of the inputs of a join, two at a time where it
compares them. -/
structure InputsFormed (j : String) (fork : State σ) (inputs : List (State σ)) : Prop where
  nonempty : inputs ≠ []
  made : State.madeByTransfer (j ++ " ") = false
  known : ∀ s ∈ inputs, s.known = fork.known
  rootsOnce : ∀ s ∈ inputs, noRepeat (s.roots.map (·.1)) = true
  forkNodes : ∀ s ∈ inputs, ∀ m ∈ fork.nodes, s.has m.name = true
  entry : ∀ s ∈ inputs, ∀ x,
    (∃ n, (n ∈ fork.nodes ∨ ∃ t ∈ inputs, n ∈ t.nodes) ∧ n.name = entryVerName x) →
      s.has (entryVerName x) = true
  fact : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ f ∈ s.facts, t.facts.any (·.id == f.id) = true → f ∈ t.facts
  joins : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ e ∈ s.joins, t.joins.any (·.2.1 == e.2.1) = true → e ∈ t.joins
  rootTy : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ p ∈ s.roots, ∀ ver, t.rootVer p.1 = some ver →
    ∃ a b, s.tyOf p.2 = some a ∧ t.tyOf ver = some b ∧ σ.sameTy a b = true
  newNodes : ∀ s ∈ inputs, ∀ n ∈ s.nodes, ¬ Prefixed j n.name
  newIds : ∀ s ∈ inputs, ∀ f ∈ s.facts, ¬ Prefixed j f.id
  measures : ∀ s ∈ inputs, ∀ n ∈ s.nodes, ∀ x m, n.kind = .val (.measure x m) →
    σ.sameTy n.ty (σ.int 64 false) = true
  projected : ∀ s ∈ inputs, ∀ rv ∈ s.roots, s.projectionOf rv.1 ≠ none →
    s.valueOf rv.2 = none ∧ s.measuresOfVer rv.2 = []

theorem joinFormed_parts {j : String} {fork : State σ} {inputs : List (State σ)}
    (h : joinFormed j fork inputs = true) : InputsFormed j fork inputs := by
  unfold joinFormed at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have hfork : ∀ s ∈ inputs, ∀ m ∈ fork.nodes, s.has m.name = true := by
    intro s hs m hm
    obtain ⟨n, hn, he⟩ := listSame_right _ _ (List.all_eq_true.1 h5 s hs) m hm
    unfold SNode.same at he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    rw [← he.1.1]
    exact has_of_mem (List.mem_of_mem_drop hn)
  refine ⟨?_, by simpa using h2, ?_, ?_, hfork, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    simp [he] at h1
  · intro s hs
    have h := List.all_eq_true.1 h3 s hs
    simp only [Bool.and_eq_true] at h
    exact sameFormals_eq h.1.1
  · intro s hs
    have h := List.all_eq_true.1 h3 s hs
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  · -- An entry version of any input is the fork's, which every input has.
    intro s hs x hx
    obtain ⟨n, hn, hname⟩ := hx
    rw [← hname]
    rcases hn with hn | ⟨t, ht, hn⟩
    · exact hfork s hs n hn
    · rw [← List.take_append_drop (t.nodes.length - fork.nodes.length) t.nodes] at hn
      rcases List.mem_append.1 hn with hn | hn
      · have h := List.all_eq_true.1 (List.all_eq_true.1 h9 t ht) n hn
        have h' : n.name.startsWith (entryVerName "") = true := by
          rw [hname, String.startsWith_string_iff]
          unfold entryVerName
          rw [String.toList_append, String.toList_append]
          exact ⟨x.toList, by simp⟩
        simp [h'] at h
      · obtain ⟨m, hm, he⟩ := listSame_left _ _ (List.all_eq_true.1 h5 t ht) n hn
        unfold SNode.same at he
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        rw [he.1.1]
        exact hfork s hs m hm
  · intro s hs t ht f hf hany
    have h := List.all_eq_true.1 (List.all_eq_true.1 h6 s hs) t ht
    simp only [Bool.and_eq_true] at h
    exact find_same (List.all_eq_true.1 h.1.1.1.1.2 f hf) hany (fun g hg => (fact_same_eq f g hg).symm)
  · intro s hs t ht e he hany
    have h := List.all_eq_true.1 (List.all_eq_true.1 h6 s hs) t ht
    simp only [Bool.and_eq_true] at h
    exact find_same (List.all_eq_true.1 h.1.1.1.2 e he) hany (fun g hg => beq_iff_eq.1 hg)
  · intro s hs t ht p hp ver hv
    have h := List.all_eq_true.1 (List.all_eq_true.1 h6 s hs) t ht
    simp only [Bool.and_eq_true] at h
    have hr := List.all_eq_true.1 h.2 p hp
    try dsimp only at hr
    rw [hv] at hr
    simp only [Option.all_some, Bool.and_eq_true] at hr
    have hr2 := hr.2
    cases ha : s.tyOf p.2 with
    | none => simp [ha] at hr2
    | some a =>
      cases hb : t.tyOf ver with
      | none => simp [ha, hb] at hr2
      | some b =>
        simp only [ha, hb] at hr2
        exact ⟨a, b, rfl, rfl, hr2⟩
  · intro s hs n hn hnm
    have h := List.all_eq_true.1 h7 s hs
    simp only [Bool.and_eq_true] at h
    have h' := List.all_eq_true.1 h.2 n hn
    simp [prefixed_iff.1 hnm] at h'
  · intro s hs f hf hnm
    have h := List.all_eq_true.1 h8 s hs
    simp only [Bool.and_eq_true] at h
    have h' := List.all_eq_true.1 h.1 f hf
    simp [prefixed_iff.1 hnm] at h'
  · intro s hs n hn x m hk
    have h := List.all_eq_true.1 (List.all_eq_true.1 h10 s hs) n hn
    try dsimp only at h
    rw [hk] at h
    exact h
  · intro s hs rv hrv hp
    obtain ⟨r, ver⟩ := rv
    have h := List.all_eq_true.1 (List.all_eq_true.1 h11 s hs) (r, ver) hrv
    try dsimp only at h hp ⊢
    cases hpr : s.projectionOf r with
    | none => exact absurd hpr hp
    | some ref =>
      rw [hpr] at h
      simp only [Option.isNone_some, Bool.false_or, Bool.and_eq_true] at h
      exact ⟨Option.isNone_iff_eq_none.1 h.1, List.isEmpty_iff.1 h.2⟩

end JoinStages
end StateProof
end Kernel
