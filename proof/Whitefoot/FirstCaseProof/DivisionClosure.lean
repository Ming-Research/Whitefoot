module

public import Whitefoot.FirstCaseProof.DivisionPart5

/-! # Coverage checks for the guarded division

The kernel checks the guarded variant's keys in parts (`FactsParts.lean`)
joined here.
-/

@[expose] public section


namespace Kernel

theorem guardedDivision_factsClosure :
    closedFacts guardedDivisionFactsSpec ValidityDigest.step guardedDivisionCode ({} : Env).unordered
      (envFreeNoCopies guardedDivisionCode) guardedDivisionFix Machine.sameKeyB guardedDivisionKeys = true :=
  closedFacts_of_parts (n := factsParts) (by decide) fun
    | 0, _ => guardedDivisionFacts_part_0
    | 1, _ => guardedDivisionFacts_part_1
    | 2, _ => guardedDivisionFacts_part_2
    | 3, _ => guardedDivisionFacts_part_3
    | 4, _ => guardedDivisionFacts_part_4
    | 5, _ => guardedDivisionFacts_part_5
    | n + 6, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 6 n))

/-- The same checked keys give both the facts of the division's state and
the absence of copies that could redirect the read of its divisor. -/
theorem guardedDivisionDerived : GuardedDivisionDerived := by
  have checked := guardedDivision_factsClosure
  have cover := factsClosure_covers firstCaseStateSetting SourceCodeK guardedDivisionFactsSpec
    ValidityDigest.step guardedDivisionCode _ _ _ guardedDivisionKeys checked
    (fun _ h => (Bool.and_eq_true_iff.mp h).1) ValidityDigest.ofTrace_push
    (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _) guardedDivision_codeFixed
  exact guardedDivisionDerived_of_covered cover (closedFacts_noCopies checked ValidityDigest.ofTrace_push
    (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _) guardedDivision_codeFixed)

end Kernel
