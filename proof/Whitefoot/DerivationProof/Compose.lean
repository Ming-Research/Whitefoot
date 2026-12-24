import Whitefoot.DerivationProof.Solve
import Whitefoot.DerivationProof.FM
import Whitefoot.DerivationProof.Theory
import Whitefoot.DerivationProof.Elaborate
import Whitefoot.DerivationProof.Decide
import Whitefoot.DerivationProof.Choice
import Whitefoot.DerivationProof.Setwise
import Whitefoot.DerivationProof.Basis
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
problem and its obligation's use true makes some branch of the completed
problem true, and the decision, the theory step being sound, closes no such
problem (`not_allClosed`). `derive` gives proved only where every branch of
the problem with the obligation's negation is closed, and refuted only where
that of the problem with the obligation is, and `contradictoryState` is that
of the problem with neither.
-/

namespace Kernel.Der.ComposeProof

/-- Where the theory step is sound, the decision closes no completed problem
that a valuation makes true with the obligation's use. -/
theorem not_allClosed (hT : DerTheorySound) {p : Problem} (u : Use) {I : Interp}
    (hW : p.WellFormed) (hM : Model p I) (hU : Use.Holds u p.goal I) (s : Strategy) :
    (elaborate p u).allClosed s = false := by
  obtain ⟨J, hG, _⟩ := Elaborate.elaborate_ext hW hM hU
  cases h : (elaborate p u).allClosed s
  · rfl
  · exact (derDecisionSound hT s _ J hG.holds h).elim

/-- The derivation proves only where the problem with the obligation's negation
is under no ceiling and every branch of it is closed. -/
theorem derive_proved {s : Strategy} {p : Problem} (h : derive s p = .proved) :
    (elaborate p .negated).allClosed s = true := by
  unfold derive at h
  dsimp only at h
  rcases hc : (elaborate p .negated).ceiling with _ | w
  · simp only [hc] at h
    split at h
    · assumption
    · split at h <;> cases h
  · simp only [hc] at h <;> cases h

/-- The derivation refutes only where the problem with the obligation is under
no ceiling and every branch of it is closed. -/
theorem derive_refuted {s : Strategy} {p : Problem} (h : derive s p = .refuted) :
    (elaborate p .asserted).allClosed s = true := by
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

/-- DER-1 step 4: the order of splits and probes, and the theory step's
choices, do not change the outcome of a well-formed problem. -/
theorem derChoiceFree : DerChoiceFree :=
  Der.Order.derChoiceFree_of derTheorySetMonotone derSolvedSetMonotone derInertLiterals

/-- DER-3: what the basis decides, the derivation proves, unless the problem is
over a ceiling. -/
theorem derBasisWithinDerivation : DerBasisWithinDerivation :=
  derBasisWithinDerivation_of ⟨derTheorySetMonotone, derSolvedSetMonotone, derInertLiterals⟩
    derContradictionMonotone

/-- DER-1, the outcome: an obligation proved holds, and one refuted fails, for
every valuation that makes the state true. -/
theorem derOutcomesHold : DerOutcomesHold := by
  intro s p hW
  constructor
  · intro hd I hM
    refine Classical.byContradiction fun hg => ?_
    have h1 := not_allClosed derTheorySound .negated hW hM hg s
    have h2 := derive_proved hd
    rw [h1] at h2
    cases h2
  · intro hd I hM hg
    have h1 := not_allClosed derTheorySound .asserted hW hM hg s
    have h2 := derive_refuted hd
    rw [h1] at h2
    cases h2

/-- DER-1, the outcome: a state contradictory to the derivation has no
valuation that makes it true. -/
theorem derContradictoryStateSound : DerContradictoryStateSound := by
  intro s p hW hc ⟨I, hM⟩
  simp only [contradictoryState, Bool.and_eq_true] at hc
  have h1 := not_allClosed derTheorySound .absent hW hM trivial s
  rw [h1] at hc
  exact Bool.false_ne_true hc.2

/-- DER-3: an obligation the basis decides holds in every valuation that makes
the state true. -/
theorem derBasisSound : DerBasisSound := by
  intro ch p hW hb I hM
  refine Classical.byContradiction fun hg => ?_
  obtain ⟨J, hG, _⟩ := Elaborate.elaborate_ext (u := .negated) hW hM hg
  obtain ⟨⟨rs, hrs⟩, hlits, hbounds⟩ := Decide.elaborate_grows p .negated
  obtain ⟨hreads, hl, _⟩ := hG.holds
  have hreads' : ReadsCoherent J (St.init p .negated).1.reads := fun r hr =>
    hreads r (by rw [hrs]; exact List.mem_append_left _ hr)
  have hbounds' : ∀ l ∈ (St.init p .negated).1.bounds, l.holds J := fun l h =>
    hl l (List.mem_append_right _ (by rw [hbounds]; exact h))
  have hlits' : ∀ l ∈ (St.init p .negated).1.lits, l.holds J := fun l h =>
    hl l (List.mem_append_left _ (by rw [hlits]; exact h))
  unfold basis at hb
  split at hb
  · rename_i l hgoal
    obtain ⟨hr0, hb0, hl0, hneg⟩ := Basis.init_negated hgoal
    rw [hr0] at hreads'
    rw [hb0] at hbounds'
    refine Basis.refutesParts_sound (I := J) (fun m hm hh => ?_) (l.neg.size + 1) l.neg
      (Nat.lt_succ_self _) hb (hlits' _ hneg)
    unfold refutes at hm
    rcases Bool.or_eq_true_iff.1 hm with hany | hth
    · obtain ⟨k, hk, hkm⟩ := List.any_eq_true.1 hany
      have hkm' : k.neg = m := beq_iff_eq.1 hkm
      subst hkm'
      exact (Lit.holds_neg J k).1 hh (hlits' k (hl0 k hk))
    · refine derTheorySound ch _ _ J hth hreads' (fun x hx => ?_)
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact hbounds' x hx
        · exact hlits' x (hl0 x hx)
      · rw [List.mem_singleton] at hx
        subst hx
        exact hh
  · exact derTheorySound ch _ _ J hb hreads' (fun x hx =>
      (List.mem_append.1 hx).elim (hbounds' x) (hlits' x))

end Kernel
