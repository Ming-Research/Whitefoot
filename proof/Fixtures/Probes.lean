import Fixtures.ModuleLocality
import Fixtures.Chapter6

/-!
# The module probes `lake exe runs` checks

`graphProbes` are the conformance cases whose rejection graph formation
gives, with the rule of the specification each must fail: section A of `runs` judges
them from their directories. `recordProbes` are the transcribed cases of
`Modules.lean`. Section C checks each probe's expectation against the
manifest, and each transcribed
directory against what the reader reads from the case.
-/

namespace Kernel.Modules.Fixtures

def graphProbe (id rule : String) : Probe := { id, kind := .reject, rule := some rule }

/-- The cases that graph formation rejects, each with its rule. -/
def graphProbes : List Probe :=
  [graphProbe "mod1-neg-later-dependency" "MOD-1", graphProbe "mod1-neg-self-dependency" "MOD-1",
   graphProbe "mod1-neg-row-registers-bound-path" "MOD-1",
   graphProbe "mod9-neg-an-entry-name-written-twice" "MOD-9",
   graphProbe "mod9-neg-an-entry-of-an-unregistered-module" "MOD-9",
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

def probes : List Probe := graphProbes ++ recordProbes ++ chapter6Probes ++ const2Programs ++ type9Programs ++ op16Programs

#guard recordProbes.all Probe.agrees

/-! ## TYPE-6's lookup extends part L13's

Every path use of every module probe's records, looked up by TYPE-6's
`lookup` in its record's scope, finds the target part L13's `resolvePath`
finds, and fails where it finds none. -/

/-- A target's identity, for comparing two lookups. -/
def targetKey : Target → String
  | .module n => s!"module {n.text}"
  | .decl r _ => r.text
  | .variant r _ v => s!"{r.text}::{v}"
  | .prelude n _ => s!"prelude::{n}"

/-- The use TYPE-6 looks up for a path use part L13 reads in a domain. -/
def nameUseOf (dom : Domain) (q : Path) (site : Site) : Kernel.NameUse :=
  match dom with
  | .typeName =>
    { path := q, domain := .nominal, admits := [.genericType, .nominalType, .interface, .binding],
      role := "type name", point := none, site }
  | .callable => { path := q, domain := .lexical, admits := [.function, .fnParam, .opFamily], role := "callee", point := none, site }
  | .value => { path := q, domain := .lexical, admits := [.namedConst, .constGeneric, .value], role := "value", point := none, site }

/-- Each path use of a program's records with what `lookup` and
`resolvePath` find for it. -/
def lookupPairs (p : Program) : List (Option String × Option String) :=
  p.unitModules.flatMap fun m => (p.recordsOf m).flatMap fun f =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p m f { kind := .func, name := "", site := default }
    (p.view f).uses.filterMap fun u =>
      match u.kind with
      | .path dom q =>
        let found := match Kernel.lookup sc (nameUseOf dom q u.site) with
          | .ok (.target t _) => some (targetKey t)
          | _ => none
        some (found, (resolvePath fixtureParams p m f dom q).map targetKey)
      | _ => none

#guard recordProbes.all fun pr => (pr.program.map fun p => (lookupPairs p).all fun (a, b) => a == b).getD true
#guard (recordProbes.filterMap (·.program)).any fun p => !(lookupPairs p).isEmpty

end Kernel.Modules.Fixtures
