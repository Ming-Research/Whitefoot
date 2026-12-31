module

public import Whitefoot.SyntaxStatements

/-!
# Lemmas more than one piece of part L2's proofs needs

The derivation relation and the derivation trees describe the same token
sequences; a lowered tree's flattening keeps its tokens; and a token's
terminal predicates and its being shaped read only its shape and text, not
its range. With them, the proof of `ConditionalFormsNeverCompete`, which the
kernel evaluates. `research/investigations/spec-redesign/LEAN-L2.md`, "The
pieces of the proofs", names what each piece proves.
-/

@[expose] public section


namespace Kernel

/-- The tokens of two lists of trees, one after the other. -/
theorem Tree.tokensList_append (a b : List Tree) :
    Tree.tokensList (a ++ b) = Tree.tokensList a ++ Tree.tokensList b := by
  induction a with
  | nil => simp [Tree.tokensList]
  | cons n ns ih => simp [Tree.tokensList, ih, List.append_assoc]

/-- A right-hand side derives a token sequence exactly when it has derivation
trees whose tokens are that sequence. -/
theorem derives_iff_shapes {x : Ebnf} {ts : List Tok} :
    Derives x ts ↔ ∃ ns, Shapes x ns ∧ Tree.tokensList ns = ts := by
  constructor
  · intro h
    induction h with
    | @term x tok hs => exact ⟨[.leaf tok], .term hs, by simp [Tree.tokensList, Tree.tokens]⟩
    | @ref name p ts hp _ ih =>
      obtain ⟨ns, hns, e⟩ := ih
      exact ⟨[.node name ns], .ref hp hns, by simp [Tree.tokensList, Tree.tokens, e]⟩
    | seqNil => exact ⟨[], .seqNil, by simp [Tree.tokensList]⟩
    | seqCons _ _ ih1 ih2 =>
      obtain ⟨a, ha, ea⟩ := ih1
      obtain ⟨b, hb, eb⟩ := ih2
      exact ⟨a ++ b, .seqCons ha hb, by rw [Tree.tokensList_append, ea, eb]⟩
    | alt hm _ ih =>
      obtain ⟨a, ha, ea⟩ := ih
      exact ⟨a, .alt hm ha, ea⟩
    | optNone => exact ⟨[], .optNone, by simp [Tree.tokensList]⟩
    | optSome _ ih =>
      obtain ⟨a, ha, ea⟩ := ih
      exact ⟨a, .optSome ha, ea⟩
    | starNil => exact ⟨[], .starNil, by simp [Tree.tokensList]⟩
    | starCons _ _ ih1 ih2 =>
      obtain ⟨a, ha, ea⟩ := ih1
      obtain ⟨b, hb, eb⟩ := ih2
      exact ⟨a ++ b, .starCons ha hb, by rw [Tree.tokensList_append, ea, eb]⟩
    | plus _ _ ih1 ih2 =>
      obtain ⟨a, ha, ea⟩ := ih1
      obtain ⟨b, hb, eb⟩ := ih2
      exact ⟨a ++ b, .plus ha hb, by rw [Tree.tokensList_append, ea, eb]⟩
  · rintro ⟨ns, h, rfl⟩
    induction h with
    | term hs => simpa [Tree.tokensList, Tree.tokens] using Derives.term hs
    | @ref name p kids hp _ ih => simpa [Tree.tokensList, Tree.tokens] using Derives.ref hp ih
    | seqNil => simpa [Tree.tokensList] using Derives.seqNil
    | seqCons _ _ ih1 ih2 => rw [Tree.tokensList_append]; exact .seqCons ih1 ih2
    | alt hm _ ih => exact .alt hm ih
    | optNone => simpa [Tree.tokensList] using Derives.optNone
    | optSome _ ih => exact .optSome ih
    | starNil => simpa [Tree.tokensList] using Derives.starNil
    | starCons _ _ ih1 ih2 => rw [Tree.tokensList_append]; exact .starCons ih1 ih2
    | plus _ _ ih1 ih2 => rw [Tree.tokensList_append]; exact .plus ih1 ih2

mutual
/-- A lowered tree's flattening derives the tokens the tree derives. -/
theorem LTree.tokens_flatten : ∀ lt : LTree, Tree.tokensList lt.flatten = lt.yield
  | .leaf _ tok => by simp [LTree.flatten, LTree.yield, Tree.tokensList, Tree.tokens]
  | .node r kids => by
    simp only [LTree.flatten, LTree.yield]
    split
    · simp [Tree.tokensList, Tree.tokens, LTree.tokens_flattenList kids]
    · exact LTree.tokens_flattenList kids

/-- The flattenings of a list of lowered trees derive the tokens the list
derives. -/
theorem LTree.tokens_flattenList : ∀ ks : List LTree, Tree.tokensList (LTree.flattenList ks) = LTree.yieldList ks
  | [] => by simp [LTree.flattenList, LTree.yieldList, Tree.tokensList]
  | k :: ks => by
    simp only [LTree.flattenList, LTree.yieldList]
    rw [Tree.tokensList_append, LTree.tokens_flatten k, LTree.tokens_flattenList ks]
end

/-- Whether a token satisfies a terminal predicate reads only its shape and
text. -/
theorem satisfies_of_shape_text {t u : Tok} (hs : t.shape = u.shape) (ht : t.text = u.text) (x : Terminal) :
    satisfies t x = satisfies u x := by
  obtain ⟨s, w, a, b⟩ := t
  obtain ⟨s', w', a', b'⟩ := u
  dsimp only at hs ht
  subst hs
  subst ht
  cases x <;> rfl

/-- Whether a token is shaped reads only its shape and text. -/
theorem shaped_of_shape_text {t u : Tok} (hs : t.shape = u.shape) (ht : t.text = u.text) :
    t.shaped = u.shaped := by
  obtain ⟨s, w, a, b⟩ := t
  obtain ⟨s', w', a', b'⟩ := u
  dsimp only at hs ht
  subst hs
  subst ht
  rfl

/-- GRAM-7's statement, evaluated by the kernel over the grammar data. -/
theorem conditionalFormsNeverCompete : ConditionalFormsNeverCompete := by
  unfold ConditionalFormsNeverCompete
  decide +kernel

end Kernel
