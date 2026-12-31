module

public import Whitefoot.SyntaxProof.Shared
public import Whitefoot.SyntaxProof.ShapeCert

/-!
# The proofs of the grammar's shape

Proves `DerivationStepsBounded` and `GrammarFollowsInhabited`: the recognizer
takes fewer steps on a lowered tree than `derive` gives it, and every
nonterminal's `FOLLOW_2` holds a string. It may take `GrammarDataLiteral`,
`GrammarTablesBounded` and `TablesClosed` as the premises of an implication:
the first ties the rules the kernel checked the certificates of
`SyntaxProof/ShapeCert.lean` on to the model's, and the other two give the
settled tables and their closure under the rules, without which `FOLLOW_2`
holds nothing. `research/investigations/spec-redesign/LEAN-L2.md`, "The
pieces of the proofs", names every piece's statements and premises.

Every lemma here is private: other pieces prove facts about the same shared
definitions, and the library's root imports every piece.
-/

@[expose] public section


namespace Kernel

/-! ## The recognizer's steps -/

private theorem sumEps_append : ∀ l1 l2 : List ISym,
    shapeSumEps (l1 ++ l2) = shapeSumEps l1 + shapeSumEps l2
  | [], l2 => by (try simp only [List.nil_append, shapeSumEps]) <;> omega
  | .t _ :: l1, l2 => by simp only [List.cons_append, shapeSumEps]; exact sumEps_append l1 l2
  | .n _ :: l1, l2 => by simp only [List.cons_append, shapeSumEps]; rw [sumEps_append l1 l2]; omega

private theorem sumNul_append : ∀ l1 l2 : List ISym,
    shapeSumNulEps (l1 ++ l2) = shapeSumNulEps l1 + shapeSumNulEps l2
  | [], l2 => by (try simp only [List.nil_append, shapeSumNulEps]) <;> omega
  | .t _ :: l1, l2 => by simp only [List.cons_append, shapeSumNulEps]; exact sumNul_append l1 l2
  | .n _ :: l1, l2 => by simp only [List.cons_append, shapeSumNulEps]; rw [sumNul_append l1 l2]; omega

private theorem sumNul_of_allNul : ∀ l : List ISym, shapeAllNul l = true → shapeSumNulEps l = shapeSumEps l
  | [], _ => rfl
  | .t _ :: _, h => absurd h (by simp [shapeAllNul])
  | .n b :: l, h => by
    simp only [shapeAllNul, Bool.and_eq_true] at h
    simp only [shapeSumNulEps, shapeSumEps, ite_eq_left h.1, sumNul_of_allNul l h.2]

private theorem sumNul_cons_le (s : ISym) (l : List ISym) : shapeSumNulEps l ≤ shapeSumNulEps (s :: l) := by
  cases s with
  | t _ => (try simp only [shapeSumNulEps]) <;> omega
  | n _ => (try simp only [shapeSumNulEps]) <;> omega

private theorem sumNul_cons_nul {b : Nat} (h : shapeNul b = true) (l : List ISym) :
    shapeSumNulEps (.n b :: l) = shapeEps b + shapeSumNulEps l := by
  simp only [shapeSumNulEps, ite_eq_left h]

/-- What `shapeUnits` checks at one position of a right side. -/
private theorem units_spec (ra : Nat) (post0 : List ISym) : ∀ (pre0 : List ISym), shapeUnits ra pre0 post0 = true →
    ∀ pre s post, post0 = pre ++ s :: post → shapeAllNul (pre0 ++ pre) = true → shapeAllNul post = true →
      ra + 2 + shapeSumEps (pre0 ++ pre) + shapeSumEps post ≤ shapeRank s := by
  induction post0 with
  | nil =>
    intro pre0 _ pre s post he
    simp at he
  | cons s0 post0 ih =>
    intro pre0 h pre s post he h1 h2
    simp only [shapeUnits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨hh, ht⟩ := h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [List.append_nil] at h1 ⊢
      rcases hh with hh | hh
      · exact absurd hh (by simp [h1, h2])
      · exact hh
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have := ih _ ht pre' s post rfl (by simpa using h1) h2
      simpa using this

/-- What the steps check gives of a rule. -/
private theorem ruleSteps_spec {a : Nat} {rhs : List ISym} (h : shapeRuleSteps a rhs = true) :
    (shapeAllNul rhs = true → shapeNul a = true ∧ 2 + shapeSumEps rhs ≤ shapeEps a ∧ shapeEps a ≤ 4095) ∧
    shapeUnits (shapeRank (.n a)) [] rhs = true ∧
    shapeRank (.n a) + 2 + shapeSumNulEps rhs ≤ 2 * shapeRlo ∧
    ∀ s ∈ rhs, shapeRlo ≤ shapeRank s := by
  simp only [shapeRuleSteps, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨hE, hU, hM, hlo⟩ := h
  refine ⟨fun hn => ?_, hU, hM, hlo⟩
  rcases hE with hE | hE
  · exact absurd (hn.symm.trans hE) (by decide)
  · exact hE

/-- A lowered tree of no token is of a nullable nonterminal and takes at most
its bound; a tree of `n` tokens takes at most `4096 * n` steps less its
symbol's rank. -/
def StepsInv (t : LTree) : Prop :=
  (t.yield = [] ∧ ∃ a, t.sym = .n a ∧ shapeNul a = true ∧ t.steps ≤ shapeEps a ∧ shapeEps a ≤ 4095) ∨
    t.steps + shapeRank t.sym ≤ 4096 * t.yield.length

/-- Lowered trees one after the other: all of no token, within their
symbols' bounds; one of tokens, the rest nullable; or two or more of tokens,
which leaves twice the least rank. -/
def StepsListInv (ks : List LTree) : Prop :=
  (LTree.yieldList ks = [] ∧ shapeAllNul (ks.map LTree.sym) = true ∧
      LTree.stepsList ks ≤ shapeSumEps (ks.map LTree.sym)) ∨
    (∃ k1 k k2, ks = k1 ++ k :: k2 ∧ shapeAllNul (k1.map LTree.sym) = true ∧
      shapeAllNul (k2.map LTree.sym) = true ∧
      LTree.stepsList ks + shapeRank k.sym ≤
        4096 * (LTree.yieldList ks).length + shapeSumEps (k1.map LTree.sym) + shapeSumEps (k2.map LTree.sym)) ∨
    LTree.stepsList ks + 2 * shapeRlo ≤ 4096 * (LTree.yieldList ks).length + shapeSumNulEps (ks.map LTree.sym)

private theorem stepsCons (k : LTree) (ks : List LTree) (hk : StepsInv k) (hks : StepsListInv ks)
    (hRk : shapeRlo ≤ shapeRank k.sym) (hR : ∀ x ∈ ks, shapeRlo ≤ shapeRank x.sym) :
    StepsListInv (k :: ks) := by
  have hy : LTree.yieldList (k :: ks) = k.yield ++ LTree.yieldList ks := rfl
  have hs : LTree.stepsList (k :: ks) = k.steps + LTree.stepsList ks := rfl
  have hm : (k :: ks).map LTree.sym = k.sym :: ks.map LTree.sym := rfl
  unfold StepsInv at hk
  unfold StepsListInv at hks ⊢
  rw [hy, hs, hm, List.length_append]
  rcases hk with ⟨hky, b, hb, hn, hst, -⟩ | hk
  · rw [hky, List.nil_append, List.length_nil, hb]
    have hE : shapeSumEps (.n b :: ks.map LTree.sym) = shapeEps b + shapeSumEps (ks.map LTree.sym) := rfl
    have hA : shapeAllNul (.n b :: ks.map LTree.sym) = (shapeNul b && shapeAllNul (ks.map LTree.sym)) := rfl
    have hNE := sumNul_cons_nul hn (ks.map LTree.sym)
    rcases hks with ⟨hy', hn', hs'⟩ | ⟨k1, k', k2, he, hn1, hn2, hs'⟩ | hs'
    · refine Or.inl ⟨hy', ?_, ?_⟩
      · simp only [hA, hn, hn', Bool.and_self]
      · rw [hE]; omega
    · have hE1 : shapeSumEps ((k :: k1).map LTree.sym) = shapeEps b + shapeSumEps (k1.map LTree.sym) := by
        show shapeSumEps (k.sym :: k1.map LTree.sym) = _
        simp only [hb, shapeSumEps]
      have hA1 : shapeAllNul ((k :: k1).map LTree.sym) = true := by
        show shapeAllNul (k.sym :: k1.map LTree.sym) = true
        rw [hb]
        show (shapeNul b && shapeAllNul (k1.map LTree.sym)) = true
        simp only [hn, hn1, Bool.and_self]
      refine Or.inr (Or.inl ⟨k :: k1, k', k2, by rw [he, List.cons_append], hA1, hn2, ?_⟩)
      rw [hE1]; omega
    · refine Or.inr (Or.inr ?_)
      rw [hNE]; omega
  · have hNle := sumNul_cons_le k.sym (ks.map LTree.sym)
    rcases hks with ⟨hy', hn', hs'⟩ | ⟨k1, k', k2, he, hn1, hn2, hs'⟩ | hs'
    · refine Or.inr (Or.inl ⟨[], k, ks, rfl, rfl, hn', ?_⟩)
      have h0 : (LTree.yieldList ks).length = 0 := by rw [hy', List.length_nil]
      have h1 : shapeSumEps (([] : List LTree).map LTree.sym) = 0 := rfl
      rw [h0, h1]; omega
    · refine Or.inr (Or.inr ?_)
      have hk' : k' ∈ ks := by rw [he]; simp
      have hR' := hR k' hk'
      have hsplit : ks.map LTree.sym = k1.map LTree.sym ++ k'.sym :: k2.map LTree.sym := by
        rw [he, List.map_append, List.map_cons]
      have h1 := sumNul_of_allNul _ hn1
      have h2 := sumNul_of_allNul _ hn2
      have h3 : shapeSumNulEps (ks.map LTree.sym) =
          shapeSumNulEps (k1.map LTree.sym) + shapeSumNulEps (k'.sym :: k2.map LTree.sym) := by
        rw [hsplit, sumNul_append]
      have h4 := sumNul_cons_le k'.sym (k2.map LTree.sym)
      omega
    · refine Or.inr (Or.inr ?_)
      omega

mutual
/-- `StepsInv` of a well-formed lowered tree. -/
private theorem stepsTree (hrule : ∀ r ∈ iRules.toList, shapeRuleSteps r.1 r.2 = true) :
    ∀ lt : LTree, lt.wf = true → StepsInv lt
  | .leaf _ _, _ => by
    unfold StepsInv
    right
    simp [LTree.steps, LTree.sym, LTree.yield, shapeRank]
  | .node r kids, h => by
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hr, hsym⟩, hwl⟩ := h
    have hmem : ruleAt r ∈ iRules.toList := by
      have e : ruleAt r = iRules[r] := by
        unfold ruleAt
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
      rw [e]
      exact Array.getElem_mem_toList hr
    obtain ⟨hE, hU, hM, hlo⟩ := ruleSteps_spec (hrule _ hmem)
    have hR : ∀ x ∈ kids, shapeRlo ≤ shapeRank x.sym := by
      intro x hx
      apply hlo
      rw [← hsym]
      exact List.mem_map_of_mem hx
    have hp : (if ntIsProduction.getD (ruleAt r).1 false = true then 1 else 0) ≤ 1 := by
      split <;> omega
    have hst : (LTree.node r kids).steps =
        1 + (if ntIsProduction.getD (ruleAt r).1 false = true then 1 else 0) + LTree.stepsList kids := rfl
    have hyl : (LTree.node r kids).yield = LTree.yieldList kids := rfl
    have hsy : (LTree.node r kids).sym = .n (ruleAt r).1 := rfl
    unfold StepsInv
    rw [hst, hyl, hsy]
    rcases stepsList hrule kids hwl hR with ⟨hy, hn, hs⟩ | ⟨k1, k, k2, he, hn1, hn2, hs⟩ | hs
    · rw [hsym] at hn hs
      obtain ⟨hna, hle, hmax⟩ := hE hn
      exact Or.inl ⟨hy, (ruleAt r).1, rfl, hna, by omega, hmax⟩
    · have hsplit : (ruleAt r).2 = k1.map LTree.sym ++ k.sym :: k2.map LTree.sym := by
        rw [← hsym, he, List.map_append, List.map_cons]
      have hu := units_spec _ _ [] hU (k1.map LTree.sym) k.sym (k2.map LTree.sym) hsplit
        (by simpa using hn1) hn2
      simp only [List.nil_append] at hu
      right
      omega
    · rw [hsym] at hs
      right
      omega

/-- `StepsListInv` of well-formed lowered trees one after the other. -/
private theorem stepsList (hrule : ∀ r ∈ iRules.toList, shapeRuleSteps r.1 r.2 = true) :
    ∀ ks : List LTree, LTree.wfList ks = true → (∀ x ∈ ks, shapeRlo ≤ shapeRank x.sym) → StepsListInv ks
  | [], _, _ => by
    unfold StepsListInv
    exact Or.inl ⟨rfl, rfl, Nat.le_refl _⟩
  | k :: ks, h, hR => by
    simp only [LTree.wfList, Bool.and_eq_true] at h
    exact stepsCons k ks (stepsTree hrule k h.1)
      (stepsList hrule ks h.2 fun x hx => hR x (List.mem_cons_of_mem _ hx))
      (hR k List.mem_cons_self) fun x hx => hR x (List.mem_cons_of_mem _ hx)
end

/-- `DerivationStepsBounded`, from the literal rules being the model's. -/
theorem derivationStepsBounded_of_literal (h : GrammarDataLiteral) : DerivationStepsBounded := by
  obtain ⟨hR, -⟩ := h
  intro lt hwf
  have hrule : ∀ r ∈ iRules.toList, shapeRuleSteps r.1 r.2 = true := by
    have hc := stepsCert_ok
    unfold shapeStepsCertOk at hc
    rw [hR]
    exact List.all_eq_true.mp hc
  rcases stepsTree hrule lt hwf with ⟨hy, _, _, _, hs, he⟩ | hb
  · rw [hy, List.length_nil]
    omega
  · omega

/-! ## A string of every `FOLLOW_2` -/

private theorem ofFn_getD {n : Nat} (f : Fin n → Nat) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

private theorem testBit_bit (i : Nat) : Nat.testBit (bit i) i = true := by
  rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

private theorem firsts_keep (g : F2) (y : Nat) : ∀ (l : List Nat) (m : Nat), Nat.testBit m y = true →
    Nat.testBit (l.foldl (fun m i => if g.two.getD i 0 != 0 then m ||| bit i else m) m) y = true
  | [], _, h => h
  | i :: l, m, h => by
    simp only [List.foldl_cons]
    apply firsts_keep g y l
    split
    · rw [Nat.testBit_or, h, Bool.true_or]
    · exact h

private theorem firsts_set (g : F2) (y : Nat) (hy : g.two.getD y 0 ≠ 0) : ∀ (l : List Nat) (m : Nat), y ∈ l →
    Nat.testBit (l.foldl (fun m i => if g.two.getD i 0 != 0 then m ||| bit i else m) m) y = true
  | [], _, h => absurd h (by simp)
  | i :: l, m, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h]
      apply firsts_keep g y l
      rw [ite_eq_left (bne_iff_ne.mpr hy), Nat.testBit_or, testBit_bit, Bool.or_true]
    · exact firsts_set g y hy l _ h

private theorem firsts_of_one (g : F2) (y : Nat) (h : Nat.testBit g.one y = true) :
    Nat.testBit g.firsts y = true := by
  unfold F2.firsts
  exact firsts_keep g y _ _ h

private theorem firsts_of_two (g : F2) (y z : Nat) (hy : y < nLa) (h : Nat.testBit (g.two.getD y 0) z = true) :
    Nat.testBit g.firsts y = true := by
  have hne : g.two.getD y 0 ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_testBit] at h
    exact absurd h (by decide)
  unfold F2.firsts
  exact firsts_set g y hne _ _ (List.mem_range.mpr hy)

private theorem cat_two (f g : F2) (x : Nat) (hx : x < nLa) :
    (f.cat g).two.getD x 0 =
      (f.two.getD x 0 ||| (if f.eps then g.two.getD x 0 else 0)) |||
        (if Nat.testBit f.one x then g.firsts else 0) := by
  simp only [F2.cat, ofFn_getD _ x hx]

/-- The concatenation of two sets holds the first two symbols of a string of
the first followed by a string of the second. -/
private theorem cat_has (f g : F2) (u v : List Nat) (hf : f.has u = true) (hg : g.has v = true)
    (hu : u.length ≤ 2) (hv : v.length ≤ 2) (hx : ∀ x ∈ (u ++ v).take 2, x < nLa) :
    (f.cat g).has ((u ++ v).take 2) = true := by
  match u, v, hf, hg, hu, hv, hx with
  | [], [], hf, hg, _, _, _ =>
    have hfe : f.eps = true := hf
    have hge : g.eps = true := hg
    show (f.eps && g.eps) = true
    simp only [hfe, hge, Bool.and_self]
  | [], [y], hf, hg, _, _, _ =>
    have hfe : f.eps = true := hf
    have hgy : Nat.testBit g.one y = true := hg
    show Nat.testBit ((if f.eps then g.one else 0) ||| (if g.eps then f.one else 0)) y = true
    simp only [ite_eq_left hfe, Nat.testBit_or, hgy, Bool.true_or]
  | [], [y, z], hf, hg, _, _, hx =>
    have hfe : f.eps = true := hf
    have hgz : Nat.testBit (g.two.getD y 0) z = true := hg
    have hy : y < nLa := hx y (by simp)
    show Nat.testBit ((f.cat g).two.getD y 0) z = true
    rw [cat_two f g y hy]
    simp only [ite_eq_left hfe, Nat.testBit_or, hgz, Bool.or_true, Bool.true_or]
  | [], _ :: _ :: _ :: _, _, _, _, hv, _ =>
    simp only [List.length_cons] at hv
    omega
  | [x], [], hf, hg, _, _, _ =>
    have hfx : Nat.testBit f.one x = true := hf
    have hge : g.eps = true := hg
    show Nat.testBit ((if f.eps then g.one else 0) ||| (if g.eps then f.one else 0)) x = true
    simp only [ite_eq_left hge, Nat.testBit_or, hfx, Bool.or_true]
  | [x], [y], hf, hg, _, _, hx =>
    have hfx : Nat.testBit f.one x = true := hf
    have hgy : Nat.testBit g.firsts y = true := firsts_of_one g y hg
    have hx0 : x < nLa := hx x (by simp)
    show Nat.testBit ((f.cat g).two.getD x 0) y = true
    rw [cat_two f g x hx0]
    simp only [ite_eq_left hfx, Nat.testBit_or, hgy, Bool.or_true]
  | [x], [y, z], hf, hg, _, _, hx =>
    have hfx : Nat.testBit f.one x = true := hf
    have hy : y < nLa := hx y (by simp)
    have hgy : Nat.testBit g.firsts y = true := firsts_of_two g y z hy hg
    have hx0 : x < nLa := hx x (by simp)
    show Nat.testBit ((f.cat g).two.getD x 0) y = true
    rw [cat_two f g x hx0]
    simp only [ite_eq_left hfx, Nat.testBit_or, hgy, Bool.or_true]
  | [_], _ :: _ :: _ :: _, _, _, _, hv, _ =>
    simp only [List.length_cons] at hv
    omega
  | [x, y], _, hf, _, _, _, hx =>
    have hfy : Nat.testBit (f.two.getD x 0) y = true := hf
    have hx0 : x < nLa := hx x (by simp)
    show Nat.testBit ((f.cat g).two.getD x 0) y = true
    rw [cat_two f g x hx0]
    simp only [Nat.testBit_or, hfy, Bool.true_or]
  | _ :: _ :: _ :: _, _, _, _, hu, _, _ =>
    simp only [List.length_cons] at hu
    omega

private theorem single_has (x : Nat) : (F2.single x).has [x] = true := testBit_bit x

/-- The set of `SOURCE_END` twice at a position `e` of `n` symbols holds its
string; stated for any `n` and `e`, so that no step unfolds the grammar's
own counts. -/
private theorem endEnd_set_has (n e : Nat) (h : e < n) :
    Nat.testBit (((Array.replicate n (0 : Nat)).set! e (bit e)).getD e 0) e = true := by
  have h' : e < (Array.replicate n (0 : Nat)).size := by
    rw [Array.size_replicate]
    exact h
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt h',
    Option.getD_some]
  exact testBit_bit e

private theorem endEnd_has : endEnd.has [eofIndex, eofIndex] = true := by
  have h : eofIndex < nLa := by
    unfold eofIndex nLa
    omega
  have key := endEnd_set_has nLa eofIndex h
  unfold endEnd
  simp only [F2.has]
  exact key

private theorem shapeFirstStr_length (c : Nat) : (shapeFirstStr c).length ≤ 2 := by
  simp only [shapeFirstStr, shapeStrOf, List.length_take, List.length_cons, List.length_nil]
  omega

private theorem shapeFollowStr_length (b : Nat) : (shapeFollowStr b).length ≤ 2 := by
  simp only [shapeFollowStr, List.length_cons, List.length_nil]
  omega

/-- A table's set of a sequence holds the first two symbols of its symbols'
certified strings, when each symbol's set holds its string. -/
private theorem seqSet_has (tbl : Array F2) : ∀ l : List ISym,
    (∀ s ∈ l, (symSet tbl s).has (shapeSymStr s) = true ∧ (shapeSymStr s).length ≤ 2 ∧
      ∀ x ∈ shapeSymStr s, x < nLa) →
    (seqSet tbl l).has (shapeSeqStr l) = true ∧ (shapeSeqStr l).length ≤ 2 ∧ ∀ x ∈ shapeSeqStr l, x < nLa
  | [], _ => ⟨rfl, by simp [shapeSeqStr], by simp [shapeSeqStr]⟩
  | s :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h s List.mem_cons_self
    obtain ⟨i1, i2, i3⟩ := seqSet_has tbl l fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have hx : ∀ x ∈ (shapeSymStr s ++ shapeSeqStr l).take 2, x < nLa := by
      intro x hx
      rcases List.mem_append.mp (List.mem_of_mem_take hx) with hx | hx
      · exact h3 x hx
      · exact i3 x hx
    refine ⟨cat_has _ _ _ _ h1 i1 h2 i2 hx, ?_, hx⟩
    show ((shapeSymStr s ++ shapeSeqStr l).take 2).length ≤ 2
    rw [List.length_take]
    omega

private theorem shapeMem_spec (c : Nat) : ∀ l : List Nat, shapeMem c l = true → c ∈ l
  | [], h => absurd h (by simp [shapeMem])
  | x :: l, h => by
    simp only [shapeMem, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (shapeMem_spec c l h)

private theorem firstPassK_out {α : Type} (k : List Nat → α) :
    ∀ (rs : List (Nat × List ISym)) (acc : List Nat),
      ∃ fa, shapeFirstPassK acc rs k = k fa ∧
        ∀ c ∈ fa, c ∈ acc ∨ ∃ r ∈ rs, r.1 = c ∧ shapeFirstRule r.1 r.2 = true
  | [], acc => ⟨acc, rfl, fun _ h => Or.inl h⟩
  | r :: rs, acc => by
    cases h : shapeFirstRule r.1 r.2
    · obtain ⟨fa, e, hf⟩ := firstPassK_out k rs acc
      refine ⟨fa, ?_, fun c hc => ?_⟩
      · simp only [shapeFirstPassK, h]
        exact e
      · rcases hf c hc with h1 | ⟨r', hr', h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h2, h3⟩
    · obtain ⟨fa, e, hf⟩ := firstPassK_out k rs (r.1 :: acc)
      refine ⟨fa, ?_, fun c hc => ?_⟩
      · simp only [shapeFirstPassK, h]
        exact e
      · rcases hf c hc with h1 | ⟨r', hr', h2, h3⟩
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact Or.inr ⟨r, List.mem_cons_self, h1.symm, h⟩
          · exact Or.inl h1
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h2, h3⟩

private theorem followSplitsK_out {α : Type} (a : Nat) :
    ∀ (post0 : List ISym) (acc : List Nat) (k : List Nat → α),
      ∃ acc', shapeFollowSplitsK a acc post0 k = k acc' ∧
        ∀ b ∈ acc', b ∈ acc ∨ ∃ pre post, post0 = pre ++ .n b :: post ∧ shapeFollowRule a b post = true
  | [], acc, _ => ⟨acc, rfl, fun _ h => Or.inl h⟩
  | .t x :: post0, acc, k => by
    obtain ⟨acc', e, h⟩ := followSplitsK_out a post0 acc k
    refine ⟨acc', ?_, fun b hb => ?_⟩
    · simp only [shapeFollowSplitsK]
      exact e
    · rcases h b hb with h | ⟨pre, post, he, hok⟩
      · exact Or.inl h
      · exact Or.inr ⟨.t x :: pre, post, by rw [he, List.cons_append], hok⟩
  | .n c :: post0, acc, k => by
    cases hc : shapeFollowRule a c post0
    · obtain ⟨acc', e, h⟩ := followSplitsK_out a post0 acc k
      refine ⟨acc', ?_, fun b hb => ?_⟩
      · simp only [shapeFollowSplitsK, hc]
        exact e
      · rcases h b hb with h | ⟨pre, post, he, hok⟩
        · exact Or.inl h
        · exact Or.inr ⟨.n c :: pre, post, by rw [he, List.cons_append], hok⟩
    · obtain ⟨acc', e, h⟩ := followSplitsK_out a post0 (c :: acc) k
      refine ⟨acc', ?_, fun b hb => ?_⟩
      · simp only [shapeFollowSplitsK, hc]
        exact e
      · rcases h b hb with h | ⟨pre, post, he, hok⟩
        · rcases List.mem_cons.mp h with h | h
          · rw [h]
            exact Or.inr ⟨[], post0, rfl, hc⟩
          · exact Or.inl h
        · exact Or.inr ⟨.n c :: pre, post, by rw [he, List.cons_append], hok⟩

private theorem followPassK_out {α : Type} (k : List Nat → α) :
    ∀ (rs : List (Nat × List ISym)) (acc : List Nat),
      ∃ ga, shapeFollowPassK acc rs k = k ga ∧
        ∀ b ∈ ga, b ∈ acc ∨
          ∃ r ∈ rs, ∃ pre post, r.2 = pre ++ .n b :: post ∧ shapeFollowRule r.1 b post = true
  | [], acc => ⟨acc, rfl, fun _ h => Or.inl h⟩
  | r :: rs, acc => by
    obtain ⟨acc1, e1, h1⟩ := followSplitsK_out r.1 r.2 acc (fun acc' => shapeFollowPassK acc' rs k)
    obtain ⟨ga, e2, h2⟩ := followPassK_out k rs acc1
    refine ⟨ga, ?_, fun b hb => ?_⟩
    · simp only [shapeFollowPassK]
      rw [e1]
      exact e2
    · rcases h2 b hb with h | ⟨r', hr', h⟩
      · rcases h1 b h with h | ⟨pre, post, he, hok⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, List.mem_cons_self, pre, post, he, hok⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h⟩

/-- What the follow check gives. -/
private theorem followCert_facts :
    shapeNts = namesLit.length ∧
    (∀ r ∈ rulesLit, shapeRuleGood r.1 r.2 = true) ∧
    (∀ c ∈ List.range shapeNts,
      (∀ x ∈ shapeFirstStr c, x < nLaLit) ∧ ∀ x ∈ shapeFollowStr c, x < nLaLit) ∧
    shapeFirstPassK [] rulesLit (fun fa => (List.range shapeNts).all fun c => shapeMem c fa) = true ∧
    shapeFollowPassK shapeFollowStart rulesLit
      (fun ga => (List.range shapeNts).all fun c => shapeMem c ga) = true := by
  have h := followCert_ok
  unfold shapeFollowCertOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

private theorem ruleGood_spec {a : Nat} {rhs : List ISym} (h : shapeRuleGood a rhs = true) :
    a < shapeNts ∧ ∀ s ∈ rhs, shapeSymGood s = true := by
  simp only [shapeRuleGood, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

/-- Every nonterminal's `FIRST_2` holds its certified string, by induction on
the strings' order. -/
private theorem first_has (T : Array F2)
    (hT : ∀ r ∈ rulesLit, (seqSet T r.2).le (T.getD r.1 F2.empty))
    (hL : nLa = nLaLit)
    (hgood : ∀ r ∈ rulesLit, shapeRuleGood r.1 r.2 = true)
    (hstr : ∀ c < shapeNts, ∀ x ∈ shapeFirstStr c, x < nLaLit)
    (hcov : ∀ c < shapeNts, ∃ rhs, (c, rhs) ∈ rulesLit ∧ shapeFirstRule c rhs = true) :
    ∀ n c, shapeFirstOrd c < n → c < shapeNts → (T.getD c F2.empty).has (shapeFirstStr c) = true := by
  intro n
  induction n with
  | zero =>
    intro c h
    omega
  | succ n ih =>
    intro c hc hcn
    obtain ⟨rhs, hmem, hok⟩ := hcov c hcn
    simp only [shapeFirstRule, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨hs, hord⟩ := hok
    have hg := (ruleGood_spec (hgood _ hmem)).2
    have hsym : ∀ s ∈ rhs, (symSet T s).has (shapeSymStr s) = true ∧ (shapeSymStr s).length ≤ 2 ∧
        ∀ x ∈ shapeSymStr s, x < nLa := by
      intro s hs'
      have hgs := hg s hs'
      cases s with
      | t x =>
        simp only [shapeSymGood, decide_eq_true_eq] at hgs
        refine ⟨single_has x, by simp [shapeSymStr], ?_⟩
        intro y hy
        simp only [shapeSymStr, List.mem_singleton] at hy
        rw [hy, hL]
        exact hgs
      | n c' =>
        simp only [shapeSymGood, decide_eq_true_eq] at hgs
        have ho := hord _ hs'
        simp only [shapeBefore, decide_eq_true_eq] at ho
        refine ⟨ih c' (by omega) hgs, shapeFirstStr_length c', ?_⟩
        intro y hy
        rw [hL]
        exact hstr c' hgs y hy
    have hseq := (seqSet_has T rhs hsym).1
    rw [hs]
    exact hT _ hmem _ hseq

/-- Every nonterminal's `FOLLOW_2` holds its certified string, by induction on
the strings' order. -/
private theorem follow_has (U T : Array F2)
    (hstart : ∀ s ∈ startNames, endEnd.le (U.getD (ntIndex s) F2.empty))
    (hrule : ∀ r ∈ rulesLit, ∀ (pre post : List ISym) (b : Nat), r.2 = pre ++ ISym.n b :: post →
      ((seqSet T post).cat (U.getD r.1 F2.empty)).le (U.getD b F2.empty))
    (hL : nLa = nLaLit) (hS : startNames.map ntIndex = startsLit)
    (hgood : ∀ r ∈ rulesLit, shapeRuleGood r.1 r.2 = true)
    (hfs : ∀ c < shapeNts, ∀ x ∈ shapeFollowStr c, x < nLaLit)
    (hfirst : ∀ c < shapeNts, (T.getD c F2.empty).has (shapeFirstStr c) = true)
    (hfirstStr : ∀ c < shapeNts, ∀ x ∈ shapeFirstStr c, x < nLaLit)
    (hcov : ∀ b < shapeNts, b ∈ shapeFollowStart ∨
      ∃ r ∈ rulesLit, ∃ pre post, r.2 = pre ++ .n b :: post ∧ shapeFollowRule r.1 b post = true) :
    ∀ n b, shapeFollowOrd b < n → b < shapeNts → (U.getD b F2.empty).has (shapeFollowStr b) = true := by
  intro n
  induction n with
  | zero =>
    intro b h
    omega
  | succ n ih =>
    intro b hb hbn
    rcases hcov b hbn with hs | ⟨r, hr, pre, post, he, hok⟩
    · simp only [shapeFollowStart, List.mem_filter, decide_eq_true_eq] at hs
      obtain ⟨hs, hstr⟩ := hs
      rw [← hS] at hs
      obtain ⟨s, hs, hsb⟩ := List.mem_map.mp hs
      have heof : eofIndex = nLaLit - 1 := by
        rw [← hL]
        unfold eofIndex nLa
        omega
      rw [hstr, ← heof, ← hsb]
      exact hstart s hs _ endEnd_has
    · simp only [shapeFollowRule, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hstr, hord⟩ := hok
      have hg := ruleGood_spec (hgood r hr)
      have ha := ih r.1 (by omega) hg.1
      have hpost : ∀ s ∈ post, (symSet T s).has (shapeSymStr s) = true ∧ (shapeSymStr s).length ≤ 2 ∧
          ∀ x ∈ shapeSymStr s, x < nLa := by
        intro s hs'
        have hgs := hg.2 s (by rw [he]; simp [hs'])
        cases s with
        | t x =>
          simp only [shapeSymGood, decide_eq_true_eq] at hgs
          refine ⟨single_has x, by simp [shapeSymStr], ?_⟩
          intro y hy
          simp only [shapeSymStr, List.mem_singleton] at hy
          rw [hy, hL]
          exact hgs
        | n c =>
          simp only [shapeSymGood, decide_eq_true_eq] at hgs
          refine ⟨hfirst c hgs, shapeFirstStr_length c, ?_⟩
          intro y hy
          rw [hL]
          exact hfirstStr c hgs y hy
      have hseq := seqSet_has T post hpost
      have hx : ∀ x ∈ (shapeSeqStr post ++ shapeFollowStr r.1).take 2, x < nLa := by
        intro x hx
        rcases List.mem_append.mp (List.mem_of_mem_take hx) with hx | hx
        · exact hseq.2.2 x hx
        · rw [hL]
          exact hfs r.1 hg.1 x hx
      have hcat := cat_has _ _ _ _ hseq.1 ha hseq.2.1 (shapeFollowStr_length r.1) hx
      rw [hstr]
      exact hrule r hr pre post b he _ hcat

/-- `GrammarFollowsInhabited`, from the literal grammar data being the
model's and the settled tables being closed under its rules. -/
theorem grammarFollowsInhabited_of (hD : GrammarDataLiteral) (hB : GrammarTablesBounded) (hC : TablesClosed) :
    GrammarFollowsInhabited := by
  obtain ⟨hR, hN, -, hS, hL, -⟩ := hD
  obtain ⟨hB1, hB2, -⟩ := hB
  obtain ⟨hCf, hCg⟩ := hC
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hB1
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hB2
  have hfirst : first2 = T := by simp only [first2, hT, Option.getD_some]
  have hfollow : follow2 = U := by simp only [follow2, hU, Option.getD_some]
  have hC1 := hCf T hT
  obtain ⟨hC2s, hC2r⟩ := hCg U hU
  rw [hR] at hC1 hC2r
  rw [hfirst] at hC2r
  obtain ⟨hNts, hgood, hstrs, hfp, hgp⟩ := followCert_facts
  have hfcov : ∀ c < shapeNts, ∃ rhs, (c, rhs) ∈ rulesLit ∧ shapeFirstRule c rhs = true := by
    intro c hc
    obtain ⟨fa, e, hfa⟩ :=
      firstPassK_out (fun fa => (List.range shapeNts).all fun c => shapeMem c fa) rulesLit []
    have hall : (List.range shapeNts).all (fun c => shapeMem c fa) = true := by
      rw [e] at hfp
      exact hfp
    have hm := shapeMem_spec c fa (List.all_eq_true.mp hall c (List.mem_range.mpr hc))
    rcases hfa c hm with h | ⟨⟨a, rhs⟩, hr, ha, hok⟩
    · exact absurd h (by simp)
    · refine ⟨rhs, ?_, ?_⟩
      · rw [← ha]
        exact hr
      · rw [← ha]
        exact hok
  have hgcov : ∀ b < shapeNts, b ∈ shapeFollowStart ∨
      ∃ r ∈ rulesLit, ∃ pre post, r.2 = pre ++ .n b :: post ∧ shapeFollowRule r.1 b post = true := by
    intro b hb
    obtain ⟨ga, e, hga⟩ :=
      followPassK_out (fun ga => (List.range shapeNts).all fun c => shapeMem c ga) rulesLit shapeFollowStart
    have hall : (List.range shapeNts).all (fun c => shapeMem c ga) = true := by
      rw [e] at hgp
      exact hgp
    exact hga b (shapeMem_spec b ga (List.all_eq_true.mp hall b (List.mem_range.mpr hb)))
  have hfirstHas := first_has T hC1 hL hgood (fun c hc => (hstrs c (List.mem_range.mpr hc)).1) hfcov
  have hfollowHas := follow_has U T hC2s hC2r hL hS hgood (fun c hc => (hstrs c (List.mem_range.mpr hc)).2)
    (fun c hc => hfirstHas (shapeFirstOrd c + 1) c (by omega) hc)
    (fun c hc => (hstrs c (List.mem_range.mpr hc)).1) hgcov
  intro a ha
  rw [hN, ← hNts] at ha
  have h := hfollowHas (shapeFollowOrd a + 1) a (by omega) ha
  rw [hfollow]
  unfold shapeFollowStr at h
  exact ⟨_, _, h⟩

end Kernel
