module

public import Whitefoot.DescribeProof.KnownReferents.Syntax

/-!
# The two scopes of an atomic statement (part L8, #2193)

The header reads its handles before opening any state. The expression
after `when` is read in the block. The grammar puts every immediate
place before the guard, even when there are several handles.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Each Own stmt_derived root_of)
open DeliveryProof (atomicPre blockTail inv_seqApp inv_seqCons inv_opt inv_term inv_seqNil)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {s g p : Tree}

private theorem before_when {x : Ebnf} {ks : List Tree} (shape : Shapes x ks)
    (no : RootTypes.spellE "when" x = false) (words : ∀ t, Tree.leaf t ∈ ks → t.readable = true) :
    ∀ k ∈ ks, (!k.isLeafOf "when") = true := by
  intro k hk
  cases k with
  | node _ _ => rfl
  | leaf t =>
    have ne := RootTypes.shapes_spell RootTypes.sat_when shape no t hk (words t hk)
    simp [Tree.isLeafOf, ne]

private theorem atomic_cut (D : Each RootTypes.Derived s) (is : s.prod = "atomic_stmt") :
    (∀ p ∈ s.kids, p.prod = "place" → p ∈ s.kids.takeWhile (fun k => !k.isLeafOf "when")) ∧
    ∀ w g rest, s.kids.dropWhile (fun k => !k.isLeafOf "when") = w :: g :: rest → g.prod = "expr" := by
  obtain ⟨ks, rfl⟩ := RootTypes.node_of is (by decide)
  have words : ∀ t, Tree.leaf t ∈ ks → t.readable = true := fun t ht => (D.kid (k := .leaf t) ht).self
  obtain ⟨pr, hp, shape⟩ := D.self
  rw [DeliveryProof.rhs_of DeliveryProof.chk_atomic hp] at shape
  obtain ⟨first, last, rfl, pre, body⟩ := inv_seqApp shape
  obtain ⟨head, opt, rfl, handles, tail⟩ := inv_seqApp (xs := atomicPre.take 6) (ys := atomicPre.drop 6) pre
  obtain ⟨guard_, rest, rfl, guardShape, empty⟩ := inv_seqCons tail
  cases inv_seqNil empty
  simp only [Tree.kids, List.append_nil, List.append_assoc] at words ⊢
  have before := before_when handles (by decide) fun t ht => words t (List.mem_append_left _ ht)
  let test := fun k : Tree => !k.isLeafOf "when"
  have cut : (head ++ (guard_ ++ last)).dropWhile test = (guard_ ++ last).dropWhile test :=
    List.dropWhile_append_of_pos before
  have all : (head ++ (guard_ ++ last)).takeWhile test ++ (head ++ (guard_ ++ last)).dropWhile test =
      head ++ (guard_ ++ last) := List.takeWhile_append_dropWhile
  rw [cut] at all
  constructor
  · intro p mem place
    have mem : p ∈ head ++ (guard_ ++ last) := mem
    have inside : p ∈ head := by
      rcases List.mem_append.1 mem with h | h
      · exact h
      obtain ⟨l, rfl⟩ := RootTypes.node_of place (by decide)
      rcases List.mem_append.1 h with h | h
      · exact absurd (DeliveryProof.kid_ref guardShape h) (by decide)
      · exact absurd (DeliveryProof.kid_ref body h) (by decide)
    have kept : (head ++ (guard_ ++ last)).takeWhile test =
        head ++ (guard_ ++ last).takeWhile test := by
      have append : head ++ (guard_ ++ last) = (head ++ (guard_ ++ last).takeWhile test) ++
          (guard_ ++ last).dropWhile test := by rw [List.append_assoc, List.takeWhile_append_dropWhile]
      exact List.append_cancel_right (all.trans append)
    change p ∈ (head ++ (guard_ ++ last)).takeWhile test
    rw [kept]
    exact List.mem_append_left _ inside
  · intro w g rest eq
    change (head ++ (guard_ ++ last)).dropWhile test = w :: g :: rest at eq
    rw [cut] at eq
    rcases inv_opt guardShape with rfl | guardShape
    · have tail := before_when body (by decide) fun t ht => words t (List.mem_append_right _ ht)
      have done : last.dropWhile test = [] := by
        have gone : (last ++ []).dropWhile test = [].dropWhile test := List.dropWhile_append_of_pos tail
        simpa using gone
      rw [List.nil_append, done] at eq
      cases eq
    · obtain ⟨_, _, rfl, token, more⟩ := inv_seqCons guardShape
      obtain ⟨t, rfl, sat⟩ := inv_term token
      obtain ⟨_, _, rfl, expr, empty⟩ := inv_seqCons more
      cases inv_seqNil empty
      obtain ⟨ks, rfl⟩ := RootTypes.ref_one expr
      have text : (t.text == "when") = true := sat
      simp [test, Tree.isLeafOf, text] at eq
      rw [← eq.2.1]
      rfl

theorem target_place (mem : p ∈ (atomicTargets s).map (·.2)) : p ∈ s.stmt.kids ∧ p.prod = "place" := by
  obtain ⟨_, hit, rfl⟩ := List.mem_map.1 mem
  unfold atomicTargets at hit
  dsimp only at hit
  obtain ⟨i, _, h⟩ := List.mem_filterMap.1 hit
  split at h
  · next x eq amp t more hd =>
    split at h
    · next yes =>
      cases h
      refine ⟨List.mem_of_mem_drop (i := i) ?_, eq_of_beq (Bool.and_eq_true_iff.1 yes).2⟩
      rw [hd]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · cases h
  · cases h

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
  (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "atomic_stmt")
include reads hf hs is

/-- An atomic statement names a handle: the grammar asks for one [GRAM-4]. -/
theorem handle_named : atomicTargets s.stmt ≠ [] := by
  have D := stmt_derived reads hf hs
  obtain ⟨ks, eq⟩ := RootTypes.node_of is (by decide)
  rw [eq] at D ⊢
  obtain ⟨pr, hp, shape⟩ := D.self
  rw [DeliveryProof.rhs_of DeliveryProof.chk_atomic hp] at shape
  obtain ⟨_, _, rfl, word1, shape1⟩ := inv_seqCons shape
  obtain ⟨t, rfl, _⟩ := inv_term word1
  obtain ⟨_, _, rfl, word2, shape2⟩ := inv_seqCons shape1
  obtain ⟨x, rfl, _⟩ := inv_term word2
  obtain ⟨_, _, rfl, word3, shape3⟩ := inv_seqCons shape2
  obtain ⟨is_, rfl, isText⟩ := inv_term word3
  obtain ⟨_, _, rfl, word4, shape4⟩ := inv_seqCons shape3
  obtain ⟨amp, rfl, ampText⟩ := inv_term word4
  obtain ⟨_, rest, rfl, word5, _⟩ := inv_seqCons shape4
  obtain ⟨ps, rfl⟩ := RootTypes.ref_one word5
  have isText : (is_.text == "=") = true := isText
  have ampText : (amp.text == "&") = true := ampText
  have there : (x.text, Tree.node "place" ps) ∈ atomicTargets (.node "atomic_stmt"
      ([.leaf t] ++ ([.leaf x] ++ ([.leaf is_] ++ ([.leaf amp] ++ ([.node "place" ps] ++ rest)))))) := by
    unfold atomicTargets
    dsimp only
    rw [RootTypes.stmt_same (s := .node "atomic_stmt" _) (show "atomic_stmt" ≠ "stmt" by decide)]
    refine List.mem_filterMap.2 ⟨1, List.mem_range.2 (by simp [Tree.kids]), ?_⟩
    show (if is_.text == "=" && amp.text == "&" && (Tree.node "place" ps).prod == "place" then
      some (x.text, Tree.node "place" ps) else none) = _
    rw [isText, ampText]
    rfl
  intro none_
  rw [none_] at there
  cases there

theorem handle_seen (mem : p ∈ (atomicTargets s.stmt).map (·.2)) : Seen f q p ∧ p.prod = "place" := by
  obtain ⟨inside, place⟩ := target_place mem
  rw [RootTypes.stmt_same (s := s.stmt) (by rw [is]; decide)] at inside
  have D := stmt_derived reads hf hs
  have small : DeliveryProof.size (beforeGuard s) ≤ ((beforeGuard s).tokens.length + 1) * 128 := by
    unfold beforeGuard
    rw [DeliveryProof.size_node]
    have bound := DeliveryProof.bnd_sum (s.stmt.kids.takeWhile fun k => !k.isLeafOf "when") fun k hk => by
      obtain ⟨ks, eq⟩ := RootTypes.node_of is (by decide)
      rw [eq] at hk D
      exact D.self.bounded k ((List.takeWhile_sublist _).subset hk)
    show _ ≤ ((Tree.tokensList _).length + 1) * 128
    omega
  have kind : (beforeGuard s).prod = "atomic_stmt" := is
  refine ⟨⟨D.kid inside, beforeGuard s, small, ?_, fun _ => Listed.typed_at (mem_bodyPositions hs) hs⟩, place⟩
  refine RootTypes.own_child small (Own.self (t := beforeGuard s) (by rw [kind]; decide))
    ((atomic_cut D is).1 p inside place) (by rw [place]; decide) ?_
  unfold Listed.nestedIn
  rw [kind, place] <;> rfl

theorem guard_seen (guard_ : atomicGuard? s.stmt = some g) : Seen f (q ++ [0, 0]) g ∧ g.prod = "expr" := by
  have D := stmt_derived reads hf hs
  have found : atomicGuard? s = some g := by
    unfold atomicGuard? at guard_ ⊢
    rw [RootTypes.stmt_same (s := s.stmt) (by rw [is]; decide)] at guard_
    exact guard_
  have both : g ∈ s.stmt.kids ∧ g.prod = "expr" := by
    unfold atomicGuard? at found
    split at found
    · next cut =>
      cases found
      refine ⟨(List.dropWhile_sublist fun k => !k.isLeafOf "when").subset ?_, (atomic_cut D is).2 _ _ _ cut⟩
      rw [cut]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · cases found
  have d := D.kid both.1
  refine ⟨⟨d, g, (root_of d).small, Own.self (by rw [both.2]; decide), ?_⟩, both.2⟩
  intro e he
  unfold typedExprs statementsOf
  refine List.mem_flatMap.2 ⟨(q, s), List.mem_filterMap.2 ⟨q, mem_bodyPositions hs, by rw [hs]; rfl⟩, ?_⟩
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, by simp [found], List.mem_map.2 ⟨e, he, rfl⟩⟩)

end Kernel.DescribeProof.KnownReferents
