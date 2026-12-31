module

public import Whitefoot.DescribeProof.Expressions.OperandTrees

/-!
# The trees of an atom (part L8, #2182)

An atom is a literal, a `move` of a place, a place or a borrow of one [GRAM-5].
Where the reading types it, it types the place too, or the run the borrow
forms (`atom_shape`). At the second row of a statement that moves a part an
atom is one over the held values. It borrows a place where the atom the source
wrote for it does (`outright_back`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open DeliveryProof (inv_seqCons inv_seqNil inv_alt inv_term)
open RootTypes

/-! ## What the grammar gives -/

theorem atom_kids {ak : List Tree} (h : RootTypes.Derived (.node "atom" ak)) :
    (∃ t, ak = [.leaf t]) ∨ (∃ o p, ak = [.leaf o, .node "place" p]) ∨ (∃ p, ak = [.node "place" p]) ∨
      ∃ b, ak = [.node "borrow_expr" b] := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .alt [.term .literal, .seq [.k "move", .r "place"], .r "place", .r "borrow_expr"] :=
    DeliveryProof.rhs_of (n := "atom") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨x, mem, shape⟩ := inv_alt shape
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl, _⟩ := inv_term shape
    exact .inl ⟨t, rfl⟩
  · obtain ⟨_, _, rfl, h1, t1⟩ := inv_seqCons shape
    obtain ⟨_, _, rfl, h2, t2⟩ := inv_seqCons t1
    cases inv_seqNil t2
    obtain ⟨t, rfl, _⟩ := inv_term (t := .fixed "move") h1
    obtain ⟨p, rfl⟩ := ref_one h2
    exact .inr (.inl ⟨t, p, rfl⟩)
  · obtain ⟨p, rfl⟩ := ref_one shape
    exact .inr (.inr (.inl ⟨p, rfl⟩))
  · obtain ⟨b, rfl⟩ := ref_one shape
    exact .inr (.inr (.inr ⟨b, rfl⟩))

theorem borrow_kids {bk : List Tree} (h : RootTypes.Derived (.node "borrow_expr" bk)) :
    ∃ t p, bk = [.leaf t, .node "place" p] := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.k "&", .r "place"] := DeliveryProof.rhs_of (n := "borrow_expr") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, rfl, h1, t1⟩ := inv_seqCons shape
  obtain ⟨_, _, rfl, h2, t2⟩ := inv_seqCons t1
  cases inv_seqNil t2
  obtain ⟨t, rfl, _⟩ := inv_term (t := .fixed "&") h1
  obtain ⟨p, rfl⟩ := ref_one h2
  exact ⟨t, p, rfl⟩

theorem tail_kids {l : List Tree} (h : RootTypes.Derived (.node "range_tail" l)) :
    ∃ t a, l = [.leaf t, .node "atom" a] := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.k "..", .r "atom"] := DeliveryProof.rhs_of (n := "range_tail") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, rfl, h1, t1⟩ := inv_seqCons shape
  obtain ⟨_, _, rfl, h2, t2⟩ := inv_seqCons t1
  cases inv_seqNil t2
  obtain ⟨t, rfl, _⟩ := inv_term (t := .fixed "..") h1
  obtain ⟨p, rfl⟩ := ref_one h2
  exact ⟨t, p, rfl⟩

/-! ## The run a borrow forms -/

theorem run_of_range {p s : Tree} {o : Tok} {lo : Tree} {rest : List Tree} (last : p.kids.getLast? = some s)
    (kids : s.kids = .leaf o :: lo :: rest) {d hi : Tree}
    (tail : rest.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, hi])) :
    (runBorrow? p).isSome = true := by
  unfold runBorrow?
  rw [last]
  simp only [Option.bind_eq_bind, Option.bind_some, kids, tail] <;> rfl

theorem run_parts {p : Tree} {run : RunBorrow} (h : runBorrow? p = some run) :
    ∃ s o lo rest d hi, p.kids.getLast? = some s ∧ s.kids = .leaf o :: lo :: rest ∧
      rest.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, hi]) := by
  unfold runBorrow? at h
  obtain ⟨last, hl, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next o lo rest hk =>
    obtain ⟨tail, hf, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next d hi => exact ⟨last, o, lo, rest, d, hi, hl, hk, hf⟩
    · cases h
  · cases h

theorem fit_range {w : Tree} (fit : Fit w) (range : hasNode w.kids "range_tail" = true) : w.prod = "psuffix" := by
  cases w with
  | leaf _ => simp [hasNode, Tree.kids] at range
  | node q l => exact (fit.1 range).1

/-- The part of a derived place up to a range step is a run to borrow. -/
theorem within_run {p w : Tree} (derived : Each RootTypes.Derived p) (h : w ∈ runsWithin p) :
    w.prod = p.prod ∧ (runBorrow? w).isSome = true := by
  obtain ⟨k, _, here, rfl⟩ := RootTypes.mem_runsWithin.1 h
  refine ⟨rfl, ?_⟩
  obtain ⟨s, hs, range⟩ := (Option.any_eq_true _ _).1 here
  have step := derived.kid (List.mem_of_getElem? hs)
  have last : (Tree.node p.prod (p.kids.take (k + 1))).kids.getLast? = some s := by
    show (p.kids.take (k + 1)).getLast? = some s
    rw [List.getLast?_take]
    simp [hs]
  cases s with
  | leaf _ => simp [hasNode, Tree.kids] at range
  | node pr l =>
    obtain ⟨_, o, a, more, rfl, _⟩ := step.self.fit.1 range
    have some_ : (more.find? fun k => k.prod == "range_tail").isSome = true := by
      rw [List.find?_isSome]
      obtain ⟨t, ht, is⟩ := List.any_eq_true.1 range
      have ht : t ∈ Tree.leaf o :: .node "atom" a :: more := ht
      rcases List.mem_cons.1 ht with rfl | ht
      · simp [Tree.prod] at is
      · rcases List.mem_cons.1 ht with rfl | ht
        · simp [Tree.prod] at is
        · exact ⟨t, ht, is⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 some_
    have mem : t ∈ (Tree.node pr (.leaf o :: .node "atom" a :: more)).kids :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some ht))
    have is := List.find?_some ht
    obtain ⟨l, rfl⟩ := node_of (eq_of_beq is) (by decide)
    obtain ⟨d, hi, rfl⟩ := tail_kids (step.kid mem).self
    exact run_of_range last (show _ = Tree.leaf o :: .node "atom" a :: more from rfl) ht

section Written

variable {m : PartMove} (atoms : HeldAtoms m.held)
include atoms

theorem written_to_leaf {k : Tree} {t : Tok} (h : m.written k = .leaf t) : k = .leaf t := by
  cases k with
  | leaf w => exact (written_leaf w).symm.trans h
  | node q l =>
    have none_ : q = "" := by
      have same := written_prod atoms (.node q l)
      rw [h] at same
      exact same.symm
    subst none_
    rw [written_node (by decide) (by decide)] at h
    cases h

/-- A place whose written tree is a run to borrow is one. -/
theorem run_back {p : Tree} (fit : Each Fit (m.written p)) (atom : p.prod ≠ "atom") (callee : p.prod ≠ "callee")
    (h : (runBorrow? (m.written p)).isSome = true) : (runBorrow? p).isSome = true := by
  obtain ⟨run, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨s', o, lo', rest', d', hi', last, kids, tail⟩ := run_parts h
  rw [kids_back atom callee, List.getLast?_map] at last
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 last
  have mem : m.written s ∈ (m.written p).kids := by
    rw [kids_back atom callee]
    exact List.mem_map.2 ⟨s, List.mem_of_getLast? hs, rfl⟩
  have range : hasNode (m.written s).kids "range_tail" = true := by
    rw [kids]
    exact has_kid (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some tail))) rfl
  have suffix : s.prod = "psuffix" := (written_prod atoms s).symm.trans (fit_range (fit.kid mem).self range)
  rw [suffix_kids suffix] at kids
  obtain ⟨k0, more, hk, first, others⟩ := List.map_eq_cons_iff.1 kids
  obtain ⟨lo, rest, rfl, _, rfl⟩ := List.map_eq_cons_iff.1 others
  cases written_to_leaf atoms first
  have same : ((fun k : Tree => k.prod == "range_tail") ∘ m.written) = fun k => k.prod == "range_tail" :=
    funext fun k => by
      show ((m.written k).prod == "range_tail") = _
      rw [written_prod atoms]
  rw [List.find?_map, same] at tail
  obtain ⟨t, ht, shape⟩ := Option.map_eq_some_iff.1 tail
  have is : t.prod = "range_tail" := (written_prod atoms t).symm.trans (by rw [shape] <;> rfl)
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  rw [written_node (by decide) (by decide)] at shape
  have shape : l.map m.written = [d', hi'] := (Tree.node.inj shape).2
  obtain ⟨d, l, rfl, _, shape⟩ := List.map_eq_cons_iff.1 shape
  obtain ⟨hi, l, rfl, _, shape⟩ := List.map_eq_cons_iff.1 shape
  cases List.map_eq_nil_iff.1 shape
  exact run_of_range hs hk ht

end Written

/-! ## What the reading types -/

/-- The trees of an atom that is typed at the position `q` of the function `f`. -/
def AtomShape (f : SourceFn) (q : SPos) (ak : List Tree) : Prop :=
  (∃ t, ak = [.leaf t]) ∨ (∃ o p, ak = [.leaf o, p]) ∨ (∃ p, ak = [p] ∧ p.prod = "place") ∨
    ∃ o p, ak = [.node "borrow_expr" [o, p]] ∧ p.prod = "place" ∧
      ((runBorrow? p).isSome = true ∨ (q, placeExpr p) ∈ typedExprs f)

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {f : SourceFn} {q : SPos}

theorem atom_shape (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {ak : List Tree}
    (mem : (q, atomExpr (.node "atom" ak)) ∈ typedExprs f) : AtomShape f q ak := by
  obtain ⟨s, W, he, all⟩ := typed_within reads hf mem
  have own : ∀ {l : List Tree}, Own s (.node "atom" l) → AtomShape f q l := by
    intro l h
    rcases atom_kids (W.derived _ h (show "atom" ∈ exprNames by decide)).self with
      ⟨t, rfl⟩ | ⟨o, p, rfl⟩ | ⟨p, rfl⟩ | ⟨b, rfl⟩
    · exact .inl ⟨t, rfl⟩
    · exact .inr (.inl ⟨o, _, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
    · have hb := W.kid h List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
      obtain ⟨t, p, rfl⟩ := borrow_kids (W.derived _ hb (show "borrow_expr" ∈ exprNames by decide)).self
      have hp := W.kid hb (List.mem_cons_of_mem _ List.mem_cons_self) (show "place" ∈ exprNames by decide)
      exact .inr (.inr (.inr ⟨_, _, rfl, rfl, .inr (all _ (Listed.trees_place hp rfl))⟩))
  have within : ∀ {w : Tree}, w ∈ ((ownNodes true ((s.tokens.length + 1) * 128) s).filter
      (·.prod == "place")).flatMap runsWithin → w.prod = "place" ∧ (runBorrow? w).isSome = true := by
    intro w hw
    obtain ⟨p, hp, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨hp, is⟩ := List.mem_filter.1 hp
    have is := eq_of_beq is
    obtain ⟨same, run⟩ := within_run (W.derived p hp (by rw [is]; decide)) hw
    exact ⟨same.trans is, run⟩
  unfold typedTrees at he
  dsimp only at he
  simp only [List.mem_append] at he
  rcases he with ((((he | he) | he) | he) | he) | he
  · exact own (W.kid (List.mem_filter.1 he).1 List.mem_cons_self (show "atom" ∈ exprNames by decide))
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 he
    have e : Tree.node "expr" [n] = .node "expr" [.node "atom" ak] := e
    cases e
    exact own (List.mem_filter.1 hn).1
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 he
    have e : Tree.node "expr" [.node "atom" [p]] = .node "expr" [.node "atom" ak] := e
    cases e
    exact .inr (.inr (.inl ⟨p, rfl, eq_of_beq (List.mem_filter.1 hp).2⟩))
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 he
    have e : Tree.node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] =
      .node "expr" [.node "atom" ak] := e
    cases e
    obtain ⟨is, run⟩ := within hw
    exact .inr (.inr (.inr ⟨_, w, rfl, is, .inl run⟩))
  · obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 he
    obtain ⟨run, formed, e⟩ := Option.map_eq_some_iff.1 h
    have e : Tree.node "expr" [.node "atom" [run.base]] = .node "expr" [.node "atom" ak] := e
    cases e
    refine .inr (.inr (.inl ⟨_, rfl, ?_⟩))
    unfold borrowedRun at formed
    split at formed
    · next x p hk =>
      rw [run_base formed]
      show p.prod = "place"
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
        have hk : [n] = [Tree.node "atom" [.node "borrow_expr" [x, p]]] := hk
        cases hk
        have hb := W.kid (List.mem_filter.1 hn).1 List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
        obtain ⟨_, _, same⟩ := borrow_kids (W.derived _ hb (show "borrow_expr" ∈ exprNames by decide)).self
        cases same
        rfl
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
        have hk : [Tree.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] =
          [Tree.node "atom" [.node "borrow_expr" [x, p]]] := hk
        cases hk
        exact (within hw).1
    · cases formed
  · obtain ⟨w, hw, one⟩ := List.mem_flatMap.1 he
    obtain ⟨p, hp, sel⟩ := List.mem_flatMap.1 hw
    have is : w.prod = "place" := by
      obtain ⟨_, _, _, _, rfl⟩ := RootTypes.mem_selectedRuns.1 sel
      exact eq_of_beq (List.mem_filter.1 hp).2
    have listed : placeExpr w ∈ typedTrees s := by
      unfold typedTrees
      dsimp only
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rcases List.mem_cons.1 one with e | one
    · have e : Tree.node "expr" [.node "atom" ak] =
        .node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] := e
      cases e
      exact .inr (.inr (.inr ⟨_, w, rfl, is, .inr (all _ listed)⟩))
    · have e : Tree.node "expr" [.node "atom" ak] = .node "expr" [.node "atom" [w]] := List.mem_singleton.1 one
      cases e
      exact .inr (.inr (.inl ⟨w, rfl, is⟩))

/-- The kids the source wrote for an atom's borrow, where the reading types it. -/
theorem borrow_back (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {m : PartMove}
    (atoms : HeldAtoms m.held) {o p : Tree}
    (mem : (q, m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs f) :
    p.prod = "place" ∧ (runBorrow? p = none → runBorrow? (m.written p) = none ∧
      (q, m.written (placeExpr p)) ∈ typedExprs f) := by
  have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
    written_node (by decide) (by decide)
  rw [written_expr, written_single, inner] at mem
  have is : p.prod = "place" ∧ ((runBorrow? (m.written p)).isSome = true ∨
      (q, placeExpr (m.written p)) ∈ typedExprs f) := by
    rcases atom_shape reads hf mem with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e, is⟩ | ⟨_, _, e, is, rest⟩
    · cases e
    · cases e
    · cases e
      exact absurd (show "borrow_expr" = "place" from is) (by decide)
    · cases e
      exact ⟨(written_prod atoms p).symm.trans is, rest⟩
  refine ⟨is.1, fun plain => ?_⟩
  have fit : Each Fit (m.written p) :=
    (((typed_fit reads hf _ mem).kid (k := .node "atom" [.node "borrow_expr" [m.written o, m.written p]])
      List.mem_cons_self).kid (k := .node "borrow_expr" [m.written o, m.written p]) List.mem_cons_self).kid
        (List.mem_cons_of_mem _ List.mem_cons_self)
  have none_ : runBorrow? (m.written p) = none := by
    cases h : runBorrow? (m.written p) with
    | none => rfl
    | some run =>
      have back := run_back atoms fit (by rw [is.1]; decide) (by rw [is.1]; decide) (by rw [h] <;> rfl)
      rw [plain] at back
      cases back
  refine ⟨none_, ?_⟩
  rcases is.2 with run | typed
  · rw [none_] at run
    cases run
  · show (q, m.written (atomExpr (.node "atom" [p]))) ∈ typedExprs f
    rw [written_expr, written_single]
    exact typed

/-- An atom borrows no place where the atom the source wrote for it does not. -/
theorem outright_back (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {m : PartMove}
    (atoms : HeldAtoms m.held) {a : Tree} (mem : (q, m.written (atomExpr a)) ∈ typedExprs f)
    (none_ : borrowedOutright (m.written (atomExpr a)) = none) : borrowedOutright (atomExpr a) = none := by
  cases h : borrowedOutright (atomExpr a) with
  | none => rfl
  | some p' =>
    unfold borrowedOutright at h
    split at h
    · next o p hk =>
      have hk : [a] = [Tree.node "atom" [.node "borrow_expr" [o, p]]] := hk
      cases hk
      split at h
      · cases h
      · next plain =>
        have plain : runBorrow? p = none := Option.not_isSome_iff_eq_none.1 plain
        have back := ((borrow_back reads hf atoms mem).2 plain).1
        have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
          written_node (by decide) (by decide)
        rw [written_expr, written_single, inner] at none_
        have none_ : (if (runBorrow? (m.written p)).isSome = true then none else some (m.written p)) = none := none_
        rw [back] at none_
        cases none_
    · cases h

end Reading

end DescribeProof
end Kernel
