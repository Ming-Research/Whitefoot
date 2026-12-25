import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.Fixed

/-!
# The parts of the coverage checks of the first case and its guarded division

One check of a closure holds more than the 4 GiB a proof's process may take
(`research/investigations/places-and-progress/FIRST-CASE-PROOF.md`), so each
is checked in `factsParts` parts (`factsClosesPart`): each part gathers the
keys and checks those whose place in the list is its own. Every key is checked
once. `FactsPart0.lean` to `FactsPart5.lean` and `DivisionPart0.lean` to
`DivisionPart5.lean` hold one part each, and each imports the one before it, so
that a build checks at most one part of each closure at a time. Gathering in `factsFuel` steps allows
for the 153 keys seen in each count; exhaustion makes a part false.
-/

namespace Kernel

def firstCaseFactsSpec : FactsSpec firstCaseStateSetting where
  src := firstCaseSource
  sym := firstCaseSym
  derives := firstCaseDerives
  hist := fun _ => ()
  referent := referentBinding

def guardedDivisionFactsSpec : FactsSpec firstCaseStateSetting where
  src := guardedDivisionCode.source
  sym := codeSym guardedDivisionCode
  derives := firstCaseDerives
  hist := fun _ => ()
  referent := referentBinding

def factsParts : Nat := 6

def factsFuel : Nat := 160

def firstCaseFactsPart : Nat → Bool :=
  factsClosesPart firstCaseFactsSpec firstCaseCode ({} : Env).unordered (envFreeNoCopies firstCaseCode)
    (Machine.fixUp (atomicHeaderAt firstCaseParams firstCaseSource) firstCaseWalk) Machine.sameKeyB
    factsFuel factsParts

/-- The guarded variant supplies both the symbolic code and the atomic headers.
The node check also excludes redirected reads, as required to identify the
divisor in the store. -/
def guardedDivisionFactsPart : Nat → Bool :=
  factsClosesPart guardedDivisionFactsSpec guardedDivisionCode ({} : Env).unordered
    (envFreeNoCopies guardedDivisionCode)
    (Machine.fixUp (atomicHeaderAt firstCaseParams guardedDivisionCode.source) firstCaseWalk) Machine.sameKeyB
    factsFuel factsParts

end Kernel
