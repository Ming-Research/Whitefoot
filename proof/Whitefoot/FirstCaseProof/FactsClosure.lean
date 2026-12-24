import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.Fixed

/-! # Coverage checks for the first concurrent case

The kernel checks the ready strands of each normalized machine with its
arrival records and witnesses, and all its outgoing edges. Gathering in
160 steps allows for the 153 keys seen in the count. Exhaustion makes
`factsCloses` false.
-/

namespace Kernel

def firstCaseFactsSpec : FactsSpec firstCaseStateSetting where
  src := firstCaseSource
  sym := firstCaseSym
  derives := firstCaseDerives
  hist := fun _ => ()
  referent := referentBinding

theorem firstCase_factsClosure :
    factsCloses firstCaseFactsSpec firstCaseCode ({} : Env).unordered (envFreeNoCopies firstCaseCode)
      (Machine.fixUp (atomicHeaderAt firstCaseParams firstCaseSource) firstCaseWalk)
      Machine.sameKeyB 160 = true := by
  decide +kernel

/-- The closure checks the machine after restoring the source's functions.
Reachability ensures that this leaves the actual machine unchanged. -/
theorem firstCaseFacts_hold : FirstCaseFacts := by
  obtain ⟨keys, checked⟩ := closedFacts_of_closes firstCase_factsClosure
  exact factsClosure_covers firstCaseStateSetting SourceCodeK firstCaseFactsSpec firstCaseCode
    _ _ _ keys checked (fun _ h => (Bool.and_eq_true_iff.mp h).1) (fun _ => rfl)
    (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _) firstCase_codeFixed

theorem firstCaseArrivalsCovered : FirstCaseArrivalsCovered :=
  firstCaseArrivalsCovered_of_facts firstCaseFacts_hold

end Kernel
