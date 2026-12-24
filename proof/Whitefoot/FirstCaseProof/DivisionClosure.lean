import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.Fixed

/-! # Coverage checks for the guarded division

The guarded variant supplies both the symbolic code and the atomic headers.
The node check also excludes redirected reads, as required to identify
the divisor in the store. The kernel checks closure within 160 steps, which
allow for the 153 keys seen in the count.
-/

namespace Kernel

def guardedDivisionFactsSpec : FactsSpec firstCaseStateSetting where
  src := guardedDivisionCode.source
  sym := codeSym guardedDivisionCode
  derives := firstCaseDerives
  hist := fun _ => ()
  referent := referentBinding

theorem guardedDivision_factsClosure :
    factsCloses guardedDivisionFactsSpec guardedDivisionCode ({} : Env).unordered
      (envFreeNoCopies guardedDivisionCode)
      (Machine.fixUp (atomicHeaderAt firstCaseParams guardedDivisionCode.source) firstCaseWalk)
      Machine.sameKeyB 160 = true := by
  decide +kernel

/-- The same checked keys give both the facts of the division's state and
the absence of copies that could redirect the read of its divisor. -/
theorem guardedDivisionDerived : GuardedDivisionDerived := by
  obtain ⟨keys, checked⟩ := closedFacts_of_closes guardedDivision_factsClosure
  have cover := factsClosure_covers firstCaseStateSetting SourceCodeK guardedDivisionFactsSpec
    guardedDivisionCode _ _ _ keys checked (fun _ h => (Bool.and_eq_true_iff.mp h).1) (fun _ => rfl)
    (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _) guardedDivision_codeFixed
  exact guardedDivisionDerived_of_covered cover (closedFacts_noCopies checked
    (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _) guardedDivision_codeFixed)

end Kernel
