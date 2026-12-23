import Whitefoot.DerivationProof.Solve
import Whitefoot.DerivationProof.FM
import Whitefoot.DerivationProof.Theory
import Whitefoot.DerivationProof.Elaborate
import Whitefoot.DerivationProof.Names
import Whitefoot.DerivationProof.Decide
import Whitefoot.DerivationProof.Choice
import Whitefoot.DerivationProof.Setwise
import Whitefoot.DerivationStatements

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
obligation is, and `contradictoryState` is that of the problem with
neither.
-/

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
  obtain ⟨J, hG, _, hA⟩ := Elaborate.complete_ext (u := .negated) hW hM hg
  obtain ⟨⟨rs, hrs⟩, hlits, hbounds⟩ := Decide.complete_grows p .negated
  obtain ⟨hreads, hl, _⟩ := hG.holds
  have hT : ∀ a ∈ truthTags p.ranges, NamesProof.TV J a := by
    intro a ha
    show J.val a = 0 ∨ J.val a = 1
    rw [hA.val a (Elaborate.ranges_lt hW (NamesProof.mem_truthTags ha))]
    exact NamesProof.truthTags_tv hM ha
  have hlit : ∀ l ∈ (St.init p .negated).1.lits, l.holds J := fun l hlm =>
    hl l (List.mem_append_left _ (by rw [hlits]; exact hlm))
  have hbd : ∀ l ∈ (St.init p .negated).1.bounds, l.holds J := fun l hlm =>
    hl l (List.mem_append_right _ (by rw [hbounds]; exact hlm))
  have hway : ∃ w ∈ goalWays (truthTags p.ranges) p.goal, ∀ m ∈ w, m.holds J := by
    cases hgo : p.goal with
    | clause sc => exact ⟨[], List.mem_singleton.2 rfl, fun _ h => absurd h List.not_mem_nil⟩
    | rel g =>
      refine NamesProof.plainWays_cover hT (hlit g.neg ?_)
      unfold St.init
      rw [hgo]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  obtain ⟨w, hw, hwh⟩ := hway
  have hb' := List.all_eq_true.1 hb w hw
  refine derTheorySound ch _ _ J hb' ?_ ?_
  · intro r hr
    exact hreads r (by rw [hrs]; exact List.mem_append_left _ hr)
  · intro l hlm
    rcases List.mem_append.1 hlm with h | h
    · exact hbd l h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 h
        exact NamesProof.plainLits_holds hT (hlit x hx) l hm
      · exact hwh l h

end Kernel
