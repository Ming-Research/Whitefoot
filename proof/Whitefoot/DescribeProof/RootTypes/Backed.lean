import Whitefoot.DescribeProof.RootTypes.Wants

/-!
# A second row's trees as the source writes them (#2031)

The statement a second row carries out is the source's with the held values'
names in place of the moves of their values, and `PartMove.written` gives the
source's trees back. It keeps every production and word, so each tree a row
finds in its statement is written back to the one the source has there.
-/

namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (inv_seqCons inv_seqNil)

/-! ## The trees a node has -/

theorem found_prod {ks : List Tree} {q : String} {k : Tree} (h : ks.find? (·.prod == q) = some k) : k.prod = q :=
  eq_of_beq (by have is := List.find?_some h; exact is)

theorem stmt_same {s : Tree} (h : s.prod ≠ "stmt") : s.stmt = s := by
  unfold Tree.stmt
  split
  · exact absurd rfl h
  · rfl

theorem kid_node {s k : Tree} (h : k ∈ s.kids) : ∃ p ks, s = .node p ks := by
  cases s with
  | leaf _ => cases h
  | node p ks => exact ⟨p, ks, rfl⟩

theorem borrow_place {a p : Tree} (h : Derived (.node "borrow_expr" [a, p])) : p.prod = "place" := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.k "&", .r "place"] := DeliveryProof.rhs_of (n := "borrow_expr") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, e, _, t1⟩ := inv_seqCons shape
  obtain ⟨_, _, rfl, h2, t2⟩ := inv_seqCons t1
  obtain ⟨_, rfl⟩ := ref_one h2
  cases inv_seqNil t2
  rw [List.append_nil] at e
  rw [last_node (b := [a]) (a := l) e] <;> rfl

variable {m : PartMove}

theorem kids_back {k : Tree} (atom : k.prod ≠ "atom") (callee : k.prod ≠ "callee") :
    (m.written k).kids = k.kids.map m.written := by
  cases k with
  | leaf t => rw [written_leaf] <;> rfl
  | node p ks => rw [written_node (p := p) atom callee] <;> rfl

variable (atoms : HeldAtoms m.held)
include atoms

theorem node_back (p : String) (ks : List Tree) : ∃ q l, m.written (.node p ks) = .node q l := by
  cases h : m.written (.node p ks) with
  | leaf t => cases written_word atoms h
  | node q l => exact ⟨q, l, rfl⟩

theorem find_back (q : String) : ∀ ks : List Tree,
    (ks.map m.written).find? (·.prod == q) = (ks.find? (·.prod == q)).map m.written
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, written_prod atoms, find_back q ks]
    cases k.prod == q <;> rfl

theorem filter_back (q : String) : ∀ ks : List Tree,
    (ks.map m.written).filter (·.prod == q) = (ks.filter (·.prod == q)).map m.written
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, written_prod atoms, filter_back q ks]
    cases k.prod == q <;> rfl

theorem leaf_back (w : String) : ∀ ks : List Tree, hasLeaf (ks.map m.written) w = hasLeaf ks w
  | [] => rfl
  | k :: ks => by
    have ih := leaf_back w ks
    unfold hasLeaf at ih ⊢
    rw [List.map_cons, List.any_cons, List.any_cons, ih]
    cases k with
    | leaf t => rw [written_leaf]
    | node p l =>
      obtain ⟨q, l', e⟩ := node_back atoms p l
      rw [e] <;> rfl

/-- The names a result list writes are the same words. -/
theorem names_back : ∀ ks : List Tree,
    ((ks.map m.written).takeWhile fun k => !k.isLeafOf ")").filterMap (fun k =>
      match k with
      | .leaf t => if t.shape == .lower then some t.text else none
      | .node _ _ => none) =
    (ks.takeWhile fun k => !k.isLeafOf ")").filterMap (fun k =>
      match k with
      | .leaf t => if t.shape == .lower then some t.text else none
      | .node _ _ => none)
  | [] => rfl
  | k :: ks => by
    have ih := names_back ks
    cases k with
    | leaf t =>
      rw [List.map_cons, written_leaf, List.takeWhile_cons, List.takeWhile_cons]
      by_cases h : (!(Tree.leaf t).isLeafOf ")") = true
      · rw [ite_eq_left h, ite_eq_left h, List.filterMap_cons, List.filterMap_cons, ih]
      · rw [ite_eq_right h, ite_eq_right h]
    | node p l =>
      obtain ⟨q, l', e⟩ := node_back atoms p l
      rw [List.map_cons, e, List.takeWhile_cons, List.takeWhile_cons]
      have none1 : (!(Tree.node q l').isLeafOf ")") = true := rfl
      have none2 : (!(Tree.node p l).isLeafOf ")") = true := rfl
      rw [ite_eq_left none1, ite_eq_left none2, List.filterMap_cons, List.filterMap_cons, ih]

/-- An arm's payload binders are the same words. -/
theorem binders_back {arm : Tree} (is : arm.prod = "arm") {p : String × String} (h : p ∈ armBinders arm) :
    p ∈ armBinders (m.written arm) := by
  unfold armBinders at h ⊢
  rw [kids_back (by rw [is]; decide) (by rw [is]; decide), find_back atoms]
  cases found : arm.kids.find? (·.prod == "fieldbind_list") with
  | none =>
    rw [found] at h
    cases h
  | some fl =>
    rw [found] at h
    have isList := found_prod found
    obtain ⟨fb, hfb, hp⟩ := List.mem_filterMap.1 h
    have isBind : fb.prod = "fieldbind" := eq_of_beq (List.mem_filter.1 hfb).2
    refine List.mem_filterMap.2 ⟨m.written fb, ?_, ?_⟩
    · rw [kids_back (by rw [isList]; decide) (by rw [isList]; decide), filter_back atoms]
      exact List.mem_map.2 ⟨fb, hfb, rfl⟩
    · rw [kids_back (by rw [isBind]; decide) (by rw [isBind]; decide)]
      split at hp
      · next f y b hk =>
        rw [hk]
        simp only [List.map_cons, List.map_nil, written_leaf]
        exact hp
      · cases hp

/-- So is an arm's pattern. -/
theorem first_back : ∀ ks : List Tree, firstLeaf? (ks.map m.written) = firstLeaf? ks
  | [] => rfl
  | .leaf t :: ks => by rw [List.map_cons, written_leaf] <;> rfl
  | .node p l :: ks => by
    obtain ⟨q, l', e⟩ := node_back atoms p l
    rw [List.map_cons, e] <;> rfl

/-- What a `match` dispatches on, and whether through a reference, are the
source's: a scrutinee over a held value is a move, which names no place to
dispatch on. -/
theorem dispatched_back {c : Tree} (is : c.prod = "expr")
    (plain : (∀ t, m.written t = t) ∨ ∃ a ∈ operandsOf (m.written c), (movedPart? a).isSome = true) :
    m.written (dispatchedExpr c) = dispatchedExpr (m.written c) ∧
      (scrutineeThrough? c).isSome = (scrutineeThrough? (m.written c)).isSome := by
  rcases plain with same | ⟨a, ha, moved⟩
  · rw [same, same]
    exact ⟨rfl, rfl⟩
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  have shape : m.written (.node "expr" l) = .node "expr" (l.map m.written) := written_node (by decide) (by decide)
  have away : scrutineeThrough? (.node "expr" l) = none → scrutineeThrough? (m.written (.node "expr" l)) = none →
      m.written (dispatchedExpr (.node "expr" l)) = dispatchedExpr (m.written (.node "expr" l)) ∧
        (scrutineeThrough? (.node "expr" l)).isSome = (scrutineeThrough? (m.written (.node "expr" l))).isSome :=
    fun h h' => by
      unfold dispatchedExpr
      rw [h, h']
      exact ⟨rfl, rfl⟩
  -- A scrutinee that is no one atom names no place, and an atom that is a move
  -- of a part names none either.
  have other : ∀ {l' : List Tree}, (∀ ak, l' ≠ [.node "atom" ak]) → scrutineeThrough? (.node "expr" l') = none := by
    intro l' no
    unfold scrutineeThrough?
    split
    · next h => exact absurd h (no _)
    · next h => exact absurd h (no _)
    · rfl
  have move : ∀ {w x : Tree}, scrutineeThrough? (.node "expr" [.node "atom" [w, x]]) = none := by
    intro w x
    unfold scrutineeThrough?
    split
    · next h => cases h
    · next h => cases h
    · rfl
  by_cases one : ∃ ak, l = [.node "atom" ak]
  · obtain ⟨ak, rfl⟩ := one
    rw [shape, List.map_cons, List.map_nil] at ha
    have back : (m.written (.node "atom" ak)).prod = "atom" := written_prod atoms _
    obtain ⟨al, atom⟩ := node_of back (by decide)
    rw [atom] at ha
    have ha : a ∈ [Tree.node "atom" al] := ha
    rw [List.mem_singleton.1 ha] at moved
    obtain ⟨w, q, x, steps, hk⟩ := moved_shape moved
    have hk : al = [.leaf w, .node q (.node "pbase" [.leaf x] :: steps)] := hk
    have two : ∃ u v, ak = [u, v] := by
      cases whole : movedWhole? "atom" ak with
      | some y =>
        obtain ⟨_, u, t, e, _⟩ := moved_whole whole
        exact ⟨_, _, e⟩
      | none =>
        rw [written_kept whole (by decide), hk] at atom
        injection atom with _ atom
        obtain ⟨u, l1, rfl, _, rest⟩ := List.map_eq_cons_iff.1 atom
        obtain ⟨v, l2, rfl, _, rest⟩ := List.map_eq_cons_iff.1 rest
        cases List.map_eq_nil_iff.1 rest
        exact ⟨u, v, rfl⟩
    obtain ⟨u, v, rfl⟩ := two
    refine away move ?_
    rw [shape, List.map_cons, List.map_nil, atom, hk]
    exact move
  · refine away (other fun ak e => one ⟨ak, e⟩) ?_
    rw [shape]
    refine other fun ak e => ?_
    obtain ⟨k, l1, rfl, hk, rest⟩ := List.map_eq_cons_iff.1 e
    cases List.map_eq_nil_iff.1 rest
    have is : k.prod = "atom" := by rw [← written_prod atoms k, hk]; rfl
    obtain ⟨ak', rfl⟩ := node_of is (by decide)
    exact one ⟨ak', rfl⟩

end Kernel.DescribeProof.RootTypes
