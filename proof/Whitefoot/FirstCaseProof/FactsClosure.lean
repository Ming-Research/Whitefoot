import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.Fixed

/-! # Coverage checks for the first concurrent case

The kernel checks the ready strands of each normalized machine with its
arrival records and witnesses, and all its outgoing edges. Gathering in
128 steps allows for the 113 keys seen in the count. Exhaustion makes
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
      (Machine.fixUp (atomicHeaderAt firstCaseParams firstCaseSource) Owned.handles)
      Machine.sameKeyB 128 = true := by
  decide +kernel

end Kernel
