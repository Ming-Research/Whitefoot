import Whitefoot.Derive
import Whitefoot.SyntaxProof.TablesBits

/-!
# The lowered grammar's sets and trees

Definitions part L2's joint statements share: membership of a string in a
set of `FIRST_2` or `FOLLOW_2` strings; the derivation trees of the lowered
grammar (GRAM-1), whose nodes name a lowered rule by its index; and the
lookahead sets under which the recognizer's choice of an arm is stated.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", says which piece proves what of them.
-/

namespace Kernel

/-- Whether a set holds a string of at most two lookahead symbols: the empty
string, one symbol, or two. -/
def F2.has (f : F2) : List Nat → Bool
  | [] => f.eps
  | [i] => Nat.testBit f.one i
  | [i, j] => Nat.testBit (f.two.getD i 0) j
  | _ => false

/-- Every string of the first set is a string of the second. -/
def F2.le (f g : F2) : Prop := ∀ w, f.has w = true → g.has w = true

/-- `F2.le`, computed on the masks. -/
def F2.sub (f g : F2) : Bool :=
  (!f.eps || g.eps) && (f.one ||| g.one) == g.one &&
    (List.range (max f.two.size g.two.size)).all fun i =>
      (f.two.getD i 0 ||| g.two.getD i 0) == g.two.getD i 0

/-- A lowered rule by its index, or an empty rule of the first nonterminal
past the last. -/
def ruleAt (r : Nat) : Nat × List ISym := iRules.getD r (0, [])

/-- A derivation tree of the lowered grammar: a token with the index of the
terminal it stands for, or one node of a lowered rule, by its index, with a
child for each symbol of the rule's right side. -/
inductive LTree where
  | leaf (term : Nat) (tok : Tok)
  | node (rule : Nat) (kids : List LTree)
  deriving Inhabited

/-- The symbol a tree derives: its terminal, or its rule's left side. -/
def LTree.sym : LTree → ISym
  | .leaf i _ => .t i
  | .node r _ => .n (ruleAt r).1

mutual
/-- Whether a tree is a derivation of the lowered grammar: each leaf's token
satisfies its terminal, and each node names a lowered rule whose right side
is its children's symbols. -/
def LTree.wf : LTree → Bool
  | .leaf i tok => decide (i < eofIndex) && satisfies tok (termsArray.getD i default)
  | .node r kids => decide (r < iRules.size) && kids.map LTree.sym == (ruleAt r).2 && LTree.wfList kids

/-- Whether every tree of a list is a derivation of the lowered grammar. -/
def LTree.wfList : List LTree → Bool
  | [] => true
  | k :: ks => LTree.wf k && LTree.wfList ks
end

mutual
/-- The tokens a tree derives, in order. -/
def LTree.yield : LTree → List Tok
  | .leaf _ tok => [tok]
  | .node _ kids => LTree.yieldList kids

/-- The tokens a list of trees derives, in order. -/
def LTree.yieldList : List LTree → List Tok
  | [] => []
  | k :: ks => LTree.yield k ++ LTree.yieldList ks
end

mutual
/-- The terminals of a tree's leaves, by index, in order. -/
def LTree.terms : LTree → List Nat
  | .leaf i _ => [i]
  | .node _ kids => LTree.termsList kids

/-- The terminals of the leaves of a list of trees, in order. -/
def LTree.termsList : List LTree → List Nat
  | [] => []
  | k :: ks => LTree.terms k ++ LTree.termsList ks
end

mutual
/-- The derivation trees of the grammar a lowered tree stands for: a node of
a production is one node of that production around its children's trees,
and a node of a decision adds its children's trees to its production's node
[GRAM-1]. -/
def LTree.flatten : LTree → List Tree
  | .leaf _ tok => [.leaf tok]
  | .node r kids =>
    if ntIsProduction.getD (ruleAt r).1 false then [.node (ntArray.getD (ruleAt r).1 "") (LTree.flattenList kids)]
    else LTree.flattenList kids

/-- The derivation trees of the grammar a list of lowered trees stands for. -/
def LTree.flattenList : List LTree → List Tree
  | [] => []
  | k :: ks => LTree.flatten k ++ LTree.flattenList ks
end

mutual
/-- The steps the recognizer takes on a tree, as `recognize` counts them: one
for each leaf and each node, and one more to close a production's node. -/
def LTree.steps : LTree → Nat
  | .leaf _ _ => 1
  | .node r kids => 1 + (if ntIsProduction.getD (ruleAt r).1 false then 1 else 0) + LTree.stepsList kids

/-- The steps the recognizer takes on a list of trees. -/
def LTree.stepsList : List LTree → Nat
  | [] => 0
  | k :: ks => LTree.steps k + LTree.stepsList ks
end

/-- The lookahead symbols at a position of a list of lookahead sets, or
`SOURCE_END` past its end. -/
def laOf (las : List (List Nat)) (p : Nat) : List Nat := las.getD p [eofIndex]

/-- Whether a list of lookahead sets may follow a nonterminal: the symbols
of each of its first two sets, the two the recognizer reads, overlap
pairwise, as those a token satisfies do, and some pair of those two
positions' symbols is a string of the nonterminal's `FOLLOW_2`. -/
def admissible (a : Nat) (las : List (List Nat)) : Bool :=
  (las.take 2).all (fun l => l.all fun i => l.all fun j => laOverlap i j) &&
    (laOf las 0).any fun i => (laOf las 1).any fun j => (follow2.getD a F2.empty).has [i, j]

theorem eofIndex_lt : eofIndex < nLa := by
  unfold eofIndex nLa
  omega

theorem cat_eps (f g : F2) : (f.cat g).eps = (f.eps && g.eps) := rfl

theorem union_eps (f g : F2) : (f.union g).eps = (f.eps || g.eps) := rfl

theorem firsts_bit (g : F2) (j : Nat) :
    g.firsts.testBit j = true ↔ g.one.testBit j = true ∨ (j < nLa ∧ g.two.getD j 0 ≠ 0) := by
  unfold F2.firsts
  rw [TablesProof.testBit_foldl_ifor]
  constructor
  · rintro (h | ⟨x, hx, hc, hb⟩)
    · exact Or.inl h
    · rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      subst hb
      exact Or.inr ⟨List.mem_range.1 hx, by simpa using hc⟩
  · rintro (h | ⟨hj, hne⟩)
    · exact Or.inl h
    · refine Or.inr ⟨j, List.mem_range.2 hj, by simpa using hne, ?_⟩
      rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

theorem cat_two_getD (f g : F2) (i : Nat) (hi : i < nLa) :
    (f.cat g).two.getD i 0 =
      (f.two.getD i 0 ||| (if f.eps = true then g.two.getD i 0 else 0) |||
        (if Nat.testBit f.one i = true then g.firsts else 0)) := by
  unfold F2.cat
  simp only [TablesProof.getD_ofFn, dite_eq_left hi]

/-- A nonterminal's arms are its lowered rules, in order, each with its
`SELECT_2` rows. -/
theorem arms_getD (k : Nat) (hk : k < ntNames.length) :
    arms.getD k [] = (iRules.toList.filter fun r => r.1 == k).map fun r => (r.2, select2 r.1 r.2) := by
  have key : ∀ (rs : List (Nat × List ISym)) (acc : Array (List (List ISym × Array Nat))),
      k < acc.size →
      (rs.foldl (fun acc (a, rhs) => acc.modify a fun l => l ++ [(rhs, select2 a rhs)]) acc).getD k [] =
        acc.getD k [] ++ (rs.filter fun r => r.1 == k).map fun r => (r.2, select2 r.1 r.2) := by
    intro rs
    induction rs with
    | nil => intro acc _; simp
    | cons r rs ih =>
      intro acc hacc
      rw [List.foldl_cons]
      obtain ⟨a, rhs⟩ := r
      dsimp only
      rw [ih (acc.modify a fun l => l ++ [(rhs, select2 a rhs)]) (by simp [hacc]), TablesProof.getD_modify,
        List.filter_cons]
      by_cases ha : a = k
      · subst ha
        simp [hacc]
      · have hb : (a == k) = false := by simpa using ha
        simp [ha, hb]
  have h := key iRules.toList (Array.replicate ntNames.length []) (by simp [hk])
  rw [TablesProof.getD_replicate, ite_eq_left hk, List.nil_append] at h
  unfold arms
  rw [← Array.foldl_toList]
  exact h

/-- The set of `SOURCE_END` twice at a position `e` of `n` symbols holds its
string; stated for any `n` and `e`, so that no step unfolds the grammar's
own counts. -/
private theorem endEnd_set_has (n e : Nat) (h : e < n) :
    Nat.testBit (((Array.replicate n (0 : Nat)).set! e (bit e)).getD e 0) e = true := by
  have h' : e < (Array.replicate n (0 : Nat)).size := by
    rw [Array.size_replicate]
    exact h
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt h',
    Option.getD_some, bit, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

theorem endEnd_has : endEnd.has [eofIndex, eofIndex] = true := by
  have key := endEnd_set_has nLa eofIndex eofIndex_lt
  unfold endEnd
  simp only [F2.has]
  exact key

end Kernel
