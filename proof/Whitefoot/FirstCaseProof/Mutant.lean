module

public import Whitefoot.FirstCaseProof.Parses

/-!
# A tree of the first case with one production renamed

A control for the route of `Parses.lean`: the first case's tree with the
production of `wait_until_set`'s atomic statement renamed `loop_stmt`, its
tokens unchanged. The kernel's checker of derivation trees refuses its item,
and it is not the tree the first case's bytes derive.
-/

@[expose] public section


namespace Kernel

mutual
/-- A tree with each node of production `a` renamed `b`. -/
def CTree.rename (a b : String) : CTree → CTree
  | .leaf t => .leaf t
  | .node p kids => .node (if p = a then b else p) (CTree.renameList a b kids)

/-- `CTree.rename` of each tree of a list. -/
def CTree.renameList (a b : String) : List CTree → List CTree
  | [] => []
  | k :: ks => CTree.rename a b k :: CTree.renameList a b ks
end

/-- The first case's items with the atomic statement of the first,
`wait_until_set`, renamed `loop_stmt`. -/
def firstCaseItemsMut : List CTree := firstCaseItems.modifyHead (CTree.rename "atomic_stmt" "loop_stmt")

/-- The first case's tree with that production renamed. -/
def firstCaseTreeMut : Tree := .node "program" (CTree.toTreeList firstCaseItemsMut)

/-- The renamed tree has the first case's tokens, and one node of
`atomic_stmt` where the first case's has two. -/
theorem firstCaseMut_shape :
    CTree.ctoksList firstCaseItemsMut = CTree.ctoksList firstCaseItems ∧
      (firstCaseTreeMut.subtrees.map Tree.prod).count "atomic_stmt" = 1 ∧
      (firstCaseTree.subtrees.map Tree.prod).count "atomic_stmt" = 2 := by
  decide +kernel

/-- The checker of derivation trees refuses an item of the renamed tree. -/
theorem firstCaseMut_item_refused :
    (firstCaseItemsMut.all fun c => (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty) = false := by
  decide +kernel

/-- The first case's bytes do not derive the renamed tree. -/
theorem firstCaseMut_not_derived : ¬ ∃ toks, judgeRecord .source firstCaseBytes = .derived firstCaseTreeMut toks := by
  rintro ⟨toks, h⟩
  have hp := firstCaseParses
  unfold FirstCaseParses at hp
  obtain ⟨toks', h'⟩ := hp
  rw [h'] at h
  injection h with ht
  have h1 := firstCaseMut_shape.2.2
  have h2 := firstCaseMut_shape.2.1
  rw [ht] at h1
  exact absurd (h1.symm.trans h2) (by decide)

end Kernel
