module

public import Whitefoot.DerivationProof.Solve
public import Whitefoot.DerivationProof.FM
public import Whitefoot.DerivationProof.Theory
public import Whitefoot.DerivationProof.Elaborate
public import Whitefoot.DerivationProof.Names
public import Whitefoot.DerivationProof.Decide
public import Whitefoot.DerivationProof.Choice
public import Whitefoot.DerivationProof.Setwise
public import Whitefoot.DerivationStatements

/-!
# The statements of part L9 composed

The proofs of the derivation's statements (#797): each statement that another
piece proved as an implication from the pieces' joints is proved by applying
the implication to the joints, which the other pieces proved, and the three
statements about the outcome (`DerOutcomesHold`, `DerContradictoryStateSound`
and `DerBasisSound`) are proved from `DerElaborationSound`'s proof
(`elaborate_ext`), `DerDecisionSound` and `DerTheorySound`.

The outcome's statements share one fact: a valuation that makes a well-formed
problem and its obligation's use true makes the completed problem true, and
the decision, the theory step being sound, refutes no such problem
(`not_refuted`). `derive` gives proved only where the problem with the
obligation's negation is refuted, and refuted only where the problem with the
obligation is, `contradictoryState` is that of the problem with neither, and a
problem the basis decides is refuted with the obligation's negation, whatever
its size (`refuted_of_basis`).
-/

@[expose] public section


namespace Kernel.Der.ComposeProof

/-- Where the theory step is sound, the decision refutes no completed problem
that a valuation makes true with the obligation's use. -/
theorem not_refuted (hT : DerTheorySound) {p : Problem} (u : Use) {I : Interp}
    (hW : p.WellFormed) (hM : Model p I) (hU : Use.Holds u p.goal I) (s : Strategy) :
    (elaborate p u).refuted s = false := by
  obtain ⟨J, hG, _⟩ := NamesProof.elaborate_ext hW hM hU
  cases h : (elaborate p u).refuted s
  · rfl
  · exact (derDecisionSound hT s _ J hG h).elim

/-- The derivation proves only where the problem with the obligation's negation
is under no ceiling and refuted. -/
theorem derive_proved {s : Strategy} {p : Problem} (h : derive s p = .proved) :
    (elaborate p .negated).refuted s = true := by
  unfold derive at h
  dsimp only at h
  rcases hc : (elaborate p .negated).ceiling with _ | w
  · simp only [hc] at h
    split at h
    · assumption
    · split at h <;> cases h
  · simp only [hc] at h <;> cases h

/-- The derivation refutes only where the problem with the obligation is under
no ceiling and refuted. -/
theorem derive_refuted {s : Strategy} {p : Problem} (h : derive s p = .refuted) :
    (elaborate p .asserted).refuted s = true := by
  unfold derive at h
  dsimp only at h
  rcases hc : (elaborate p .negated).ceiling with _ | w
  · simp only [hc] at h
    split at h
    · cases h
    · split at h
      · rename_i hc'
        have h3 := hc'
        simp at h3
        exact h3.2
      · cases h
  · simp only [hc] at h <;> cases h

end Kernel.Der.ComposeProof

namespace Kernel

open Der Der.ComposeProof

/-- DER-1 step 3 is sound. -/
theorem derTheorySound : DerTheorySound :=
  derTheorySound_of derSolveExact derFMDecidesRational

/-- No choice of DER-1 step 3 changes its verdict. -/
theorem derTheoryChoiceFree : DerTheoryChoiceFree :=
  derTheoryChoiceFree_of derSolveExact derFMDecidesRational

/-- A set DER-1 step 3 finds contradictory stays contradictory as literals and
reads are added. -/
theorem derContradictionMonotone : DerContradictionMonotone :=
  derContradictionMonotone_of derSolveExact derFMDecidesRational

/-- DER-1 step 4: more trials and more literals refute no less. -/
theorem derTrialMonotone : DerTrialMonotone :=
  derTrialMonotone_of derTheorySetMonotone derSolvedSetMonotone

/-- DER-1 step 4: the order of settling and of trials, and the theory step's
choices, do not change the outcome of a well-formed problem. -/
theorem derChoiceFree : DerChoiceFree :=
  derChoiceFree_of derTheorySetMonotone derSolvedSetMonotone

/-- DER-3: what the basis decides, the derivation proves, unless the problem is
over a ceiling. -/
theorem derBasisWithinDerivation : DerBasisWithinDerivation :=
  derBasisWithinDerivation_of derSolveExact derContradictionMonotone derTheorySetMonotone

/-- DER-1, the outcome: an obligation proved holds, and one refuted fails, for
every valuation that makes the state true. -/
theorem derOutcomesHold : DerOutcomesHold := by
  intro s p hW
  constructor
  · intro hd I hM
    refine Classical.byContradiction fun hg => ?_
    have h1 := not_refuted derTheorySound .negated hW hM hg s
    have h2 := derive_proved hd
    rw [h1] at h2
    cases h2
  · intro hd I hM hg
    have h1 := not_refuted derTheorySound .asserted hW hM hg s
    have h2 := derive_refuted hd
    rw [h1] at h2
    cases h2

/-- DER-1, the outcome: a state contradictory to the derivation has no
valuation that makes it true. -/
theorem derContradictoryStateSound : DerContradictoryStateSound := by
  intro s p hW hc ⟨I, hM⟩
  simp only [contradictoryState, Bool.and_eq_true] at hc
  have h1 := not_refuted derTheorySound .absent hW hM trivial s
  rw [h1] at hc
  exact Bool.false_ne_true hc.2

/-- DER-3: an obligation the basis decides holds in every valuation that makes
the state true. -/
theorem derBasisSound : DerBasisSound := by
  intro ch p hW hb I hM
  refine Classical.byContradiction fun hg => ?_
  have h1 := not_refuted derTheorySound .negated hW hM hg ⟨ch, fun _ => 0⟩
  have h2 := Decide.refuted_of_basis derSolveExact derContradictionMonotone
    derTheorySetMonotone ⟨ch, fun _ => 0⟩ p hb
  rw [h1] at h2
  cases h2

end Kernel
