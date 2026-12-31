module

public import Whitefoot.ConcurrencyLemmas

/-! # The object inputs of a later child and the objects after the replay (#1162)

The shared statement is `MemberJoinObjects` in `ConcurrencyLemmas.lean`.
`memberJoinObjects_of` gives it from six statements there: three lifetime
facts of objects (`ObjectRootSteps`, `AbsentRootsEmpty`,
`JoinChildrenFresh`, #1599, in `ObjectRoots.lean`), the frozen and word
inputs at a cut (`JoinObjectInputsHold`, #1600, `JoinObjectInputs.lean`), the
frozen values after the last child (`JoinFrozenAgree`, #1601,
`JoinFrozen.lean`) and the words after it (`JoinWordsAgree`, #1639,
`JoinWords.lean`); #1604 applies it to their
proofs. The second half splits on the root: a place that is not ordinary is
under a frozen value or a word.
-/

@[expose] public section


namespace Kernel

/-- #1162. The six parts give the comparison of objects. -/
theorem memberJoinObjects_of (roots : ObjectRootSteps) (empty : AbsentRootsEmpty)
    (fresh : JoinChildrenFresh) (inputs : JoinObjectInputsHold) (frozen : JoinFrozenAgree)
    (words : JoinWordsAgree) : MemberJoinObjects := by
  intro begun paths C P Q _ c env J V den T m y k st b ids n start after next t ctx
  refine ⟨inputs roots empty fresh begun paths C P Q c env J V den T m y k st b ids n start after
    next t ctx, ?_⟩
  intro u pre s current control targets p ord kept outside
  cases root : p.root with
  | frozen o =>
    exact frozen roots empty fresh begun paths C P Q c env J V den T m y k st b ids n start after
      next t ctx u pre s current control targets o p root kept outside
  | word o =>
    exact words roots empty fresh begun paths C P Q c env J V den T m y k st b ids n start after
      next t ctx u pre s current control targets o p root kept outside
  | binding _ _ => exact (ord (by simp [root, OrdinaryRoot])).elim
  | state _ => exact (ord (by simp [root, OrdinaryRoot])).elim
  | constant _ => exact (ord (by simp [root, OrdinaryRoot])).elim

end Kernel
