import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.Fixed

/-! # Coverage checks for the guarded division

The guarded variant supplies both the symbolic code and the atomic headers.
The node check also excludes redirected reads, as required to identify
the divisor in the store. The kernel checks closure within 128 keys.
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
      (Machine.fixUp (atomicHeaderAt firstCaseParams guardedDivisionCode.source) Owned.handles)
      Machine.sameKeyB 128 = true := by
  decide +kernel

end Kernel
