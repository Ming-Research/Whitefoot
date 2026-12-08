import Fixtures.ModuleLocality
import Fixtures.Chapter6

/-!
# The module probes `lake exe runs` checks

`graphProbes` are the conformance cases whose rejection graph formation
gives, with the rule of the draft each must fail: section A of `runs` judges
them from their directories. `recordProbes` are the transcribed cases of
`Modules.lean`. Section C checks each probe's expectation against the
manifest as the draft's rule maps and ledger read it, and each transcribed
directory against what the reader reads from the case.
-/

namespace Kernel.Modules.Fixtures

def graphProbe (id rule : String) : Probe := { id, kind := .reject, rule := some rule }

/-- The cases that graph formation rejects, each with its rule. -/
def graphProbes : List Probe :=
  [graphProbe "mod1-neg-later-dependency" "MOD-1", graphProbe "mod1-neg-self-dependency" "MOD-1",
   graphProbe "mod1-neg-row-registers-bound-path" "MOD-1",
   graphProbe "mod10-neg-unknown-standard-module" "MOD-10", graphProbe "mod10-neg-standard-row" "MOD-10",
   graphProbe "mod10-neg-standard-entry" "MOD-10",
   graphProbe "mod11-neg-binding-cycle" "MOD-11", graphProbe "mod11-neg-package-bound-twice" "MOD-11",
   graphProbe "mod11-neg-name-bound-twice" "MOD-11", graphProbe "mod11-neg-location-not-relative" "MOD-11",
   graphProbe "mod11-neg-dependency-root-unbound" "MOD-16",
   graphProbe "mod11-neg-dependency-names-no-bound-module" "MOD-16"]

/-- The transcribed probes. -/
def recordProbes : List Probe :=
  [slotCollisionProbe, aliasAfterItemProbe, caseMismatchProbe, missingEdgeProbe, privateFieldSelectionProbe,
   qualifiedConstProbe, publicInImplementationProbe, privateTypeInSignatureProbe, interfaceBodyProbe,
   definitionDiffersProbe, pendingBlocksProbe, privateEntryProbe, heapInModuleProbe, namesBoxProbe,
   callsRowProbe, closureAllocatesProbe, holdsHeapLayoutProbe, recursiveComponentProbe, calledActualProbe,
   uncalledActualProbe, unusedHelperProbe, forwardVisibilityProbe, aliasesProbe, headerAfterHeapProbe,
   privateFieldsInsideProbe, defineSharingProbe, pendingChecksProbe, noHeapProgramProbe, typeArgumentProbe]

def probes : List Probe := graphProbes ++ recordProbes ++ chapter6Probes

#eval (recordProbes.filter fun p => !p.agrees).map fun p => (p.id, match p.program with
  | some prog => reprStr (runProbe prog)
  | none => "")

#guard recordProbes.all Probe.agrees

end Kernel.Modules.Fixtures
