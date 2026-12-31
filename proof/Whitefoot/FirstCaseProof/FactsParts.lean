module

public meta import Whitefoot.ValidityDigest
public meta import Whitefoot.MachineKey
public meta import Whitefoot.FirstCaseState
public meta import Whitefoot.FactsClosure
public meta import Whitefoot.FirstCaseDivision
public import Whitefoot.FirstCaseFacts
public import Whitefoot.Literal
public import Whitefoot.FirstCaseProof.Fixed
public import Whitefoot.ValidityDigest

/-!
# The parts of the coverage checks of the first case and its guarded division

One check of a closure holds more than the 4 GiB a proof's process may take
(`research/investigations/places-and-progress/FIRST-CASE-PROOF.md`), so each
is checked in `factsParts` parts (`closedFactsPart`): each part reads the keys
along a literal tree (`keysAlong`), so that no part searches for them, and
checks those whose place in the list is its own. Every key is checked once.
`FactsPart0.lean` to `FactsPart5.lean` and `DivisionPart0.lean` to
`DivisionPart5.lean` hold one part each, and each imports the one before it, so
that a build checks at most one part of each closure at a time. The
`factsFuel` steps the trees are searched within allow for the 153 keys of
each; a tree cut short leaves a key that reaches none listed, which makes a
part false.
-/

@[expose] public section


namespace Kernel

def firstCaseFactsSpec : FactsSpec firstCaseStateSetting where
  src := firstCaseSource
  sym := firstCaseSym
  derives := firstCaseDerives
  hist := ValidityDigest.ofTrace
  referent := referentBinding

def guardedDivisionFactsSpec : FactsSpec firstCaseStateSetting where
  src := guardedDivisionCode.source
  sym := codeSym guardedDivisionCode
  derives := firstCaseDerives
  hist := ValidityDigest.ofTrace
  referent := referentBinding

def factsParts : Nat := 6

def factsFuel : Nat := 160

def firstCaseFix : Machine SourcePt → Machine SourcePt :=
  Machine.fixUp (atomicHeaderAt firstCaseParams firstCaseSource) firstCaseWalk

def guardedDivisionFix : Machine SourcePt → Machine SourcePt :=
  Machine.fixUp (atomicHeaderAt firstCaseParams guardedDivisionCode.source) firstCaseWalk

def firstCaseKeyTree : List (Nat × Nat) :=
  lit% keyTree firstCaseFactsSpec ValidityDigest.step firstCaseCode ({} : Env).unordered firstCaseFix
    Machine.sameKeyB factsFuel

def guardedDivisionKeyTree : List (Nat × Nat) :=
  lit% keyTree guardedDivisionFactsSpec ValidityDigest.step guardedDivisionCode ({} : Env).unordered
    guardedDivisionFix Machine.sameKeyB factsFuel

def firstCaseKeys : List (FactsKey firstCaseStateSetting) :=
  keysAlong firstCaseFactsSpec ValidityDigest.step firstCaseCode ({} : Env).unordered firstCaseFix firstCaseKeyTree

def guardedDivisionKeys : List (FactsKey firstCaseStateSetting) :=
  keysAlong guardedDivisionFactsSpec ValidityDigest.step guardedDivisionCode ({} : Env).unordered
    guardedDivisionFix guardedDivisionKeyTree

def firstCaseFactsPart : Nat → Bool :=
  closedFactsPart firstCaseFactsSpec ValidityDigest.step firstCaseCode ({} : Env).unordered
    (envFreeNoCopies firstCaseCode) firstCaseFix Machine.sameKeyB firstCaseKeys factsParts

/-- The guarded variant supplies both the symbolic code and the atomic headers.
The node check also excludes redirected reads, as required to identify the
divisor in the store. -/
def guardedDivisionFactsPart : Nat → Bool :=
  closedFactsPart guardedDivisionFactsSpec ValidityDigest.step guardedDivisionCode ({} : Env).unordered
    (envFreeNoCopies guardedDivisionCode) guardedDivisionFix Machine.sameKeyB guardedDivisionKeys factsParts

end Kernel
