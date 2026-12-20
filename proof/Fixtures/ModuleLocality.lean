import Fixtures.Modules
import Whitefoot.ModuleInputs

/-!
# Two pairs of programs that show what a module's verdict reads

`ModuleVerdictReadsOnlyInterfaces` (`Whitefoot/Modules/Statements.lean`)
states that a module's verdict is a function of its own records, the graph
records and the interface records of the modules it reaches. These pairs
show that the hypothesis can be met and is no stronger than needed.

- Pair 1 differs only in another module's implementation record: the
  closure scope's views of the calling module are equal, and so are its
  verdicts, while composition, which does read that record, differs.
- Pair 2 differs in a named module's interface: the views differ, and the
  verdict changes from none to MOD-5.
-/

namespace Kernel.Modules.Fixtures

open Kernel.Modules

/-- `mod8-pos-pending-declaration-checks` with a definition of `later`, which
returns its parameter, added to `data/sign.wf`. -/
def pendingDefined : Program :=
  { pendingChecks with
    records := pendingChecks.records.map fun fr =>
      if fr.1 == dataSign then
        (fr.1, { items := [.decl signOfDef, .decl (fnDef "later" dataSign 147 190
          [retAtom (rd "value" (signAt 185 190)) (signAt 178 191)] laterSig)] })
      else fr }

/-- A module's verdict with the fixture choice and no other chapter's
judgment. -/
def verdictOf (p : Program) (m : ModId) : Option Rejection :=
  moduleVerdict fixtureParams (selectFor p) [] p m

/-- An entry naming `pkg::caller`, which the pair's graph does not write. -/
def callerEntry : EntryDecl := entryOf "caller" ["caller"] false

/- The host lists the interface and the implementation. Their order in
the record store is immaterial, but the first value of each key matters.
An absent dependency interface is distinct from a present empty one. -/
private def lookupPair (swap : Bool) : Program :=
  let body := (rootMain, pendingChecks.view rootMain)
  let iface := (rootIface, ({} : RecordView))
  let first := if swap then [iface, body] else [body, iface]
  { pendingChecks with records := first ++ [(rootMain, {})] }

#guard
  let p := lookupPair false
  let v := ScopeView.of closureScope p rootMod
  v.records == [(rootIface, some {}), (rootMain, some (pendingChecks.view rootMain))] &&
    v.interfaces == [(rootMod, some {}), (dataMod, none)] &&
    v == ScopeView.of closureScope (lookupPair true) rootMod &&
    v != ScopeView.of closureScope { p with records := (rootMain, {}) :: p.records } rootMod &&
    v != ScopeView.of closureScope { p with records := (dataIface, {}) :: p.records } rootMod

namespace InputChecks

private def requests (p : Program) (m : ModId) :=
  (L3.ModuleInput.read p m).interfaces

private def input (p : Program) (m : ModId) := (L3.ModuleInput.read p m).program

private def invOf (p : Program) (m : ModId) :=
  (L3.ModuleInput.read p m).inventory fixtureParams l3Fixture

private def judgments := L3.ModuleInput.judgments fixtureParams l3Fixture

#guard
  let p := lookupPair false
  let q := input p rootMod
  q.records.map Prod.fst == [rootIface, rootMain] &&
    q == input (lookupPair true) rootMod &&
    q == input { p with records := p.records ++ [(rootMain, {})] } rootMod &&
    q != input { p with records := (rootMain, {}) :: p.records } rootMod &&
    q != input { p with records := (dataIface, {}) :: p.records } rootMod

-- Private fields in a public type remain available to the type table.
#guard
  let p := privateFieldsInside
  let q := input (p.typed fixtureParams l3Fixture) rootMod
  q.view dataIface == (p.view dataIface).untyped &&
    q.records.lookup pairFile == none && q == input p rootMod &&
    ((invOf p rootMod).find? (.program dataMod "Pair")).any fun d =>
      d.fields.map (·.name) == ["left", "right"]

-- A dependency's own dependency supplies a field type, without granting
-- the caller a direct name for it.
private def leaf : ModId := ⟨[], ["leaf"]⟩

private def throughData : Program :=
  let f := leaf.interfaceFile
  let l : DeclView := { kind := .struct, name := "Leaf", isPublic := true, site := ⟨f, 0, 20⟩ }
  let d : DeclView :=
    { kind := .struct, name := "Wrap", isPublic := true, site := ⟨dataIface, 0, 20⟩,
      fields := [{ name := "inner", ty := [.name (pkgP ["leaf", "Leaf"]) 0], site := ⟨dataIface, 21, 42⟩ }] }
  moduleProgram (leaf.dir :: signFiles.1) (f :: signFiles.2)
    { rows := [row ["leaf"] [], row ["data"] [pkgP ["leaf"]], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl d] }), (rootIface, {}), (rootMain, {}), (f, { items := [.decl l] })]

#guard
  let q := input throughData rootMod
  let inv := invOf throughData rootMod
  !q.mayName rootMod leaf && q.mayName dataMod leaf &&
    (inv.find? (.program leaf "Leaf")).isSome &&
    (inv.find? (.program dataMod "Wrap")).any fun d =>
      d.fields.map (·.ty) == [.named (.program leaf "Leaf") [] []]

#guard
  let other : DirId := ["other"]
  let p := { pendingChecks with graphs := pendingChecks.graphs ++ [(other, { entries := [callerEntry] })] }
  let q := withEntries p [callerEntry]
  let a := input q rootMod
  (a.graphAt other).entries == [callerEntry] && (a.graphAt []).entries == [] &&
    a == input p rootMod &&
    tagged judgments (p.typed fixtureParams l3Fixture) rootMod ==
      tagged judgments (q.typed fixtureParams l3Fixture) rootMod

open BundleSelection

-- Count requested keys even when the interface record is absent.
#guard requests (bundle []) rootMod == []
#guard requests BundleSelection.direct rootMod == [⟨x.pkg, ["base"]⟩, x]
#guard (input BundleSelection.direct rootMod).graphs == BundleSelection.direct.graphs

private def libraryEntry := entryOf "run" ["x", "f"] true

-- Use the host graph as the main graph so its binding of "other"
-- reaches the package that declares x.f, separate from the std root.
private def boundWithEntries : Program :=
  let p := BundleSelection.unbound
  let app := { p.graphAt [] with entries := [entryOf "app" ["main"] false] }
  let lib := { p.graphAt hostModule.pkg with entries := [libraryEntry] }
  { p with
    main := .graph []
    stdRoot := BundleSelection.direct.stdRoot
    host := { p.host with files := rootIface :: stdBundleFile :: p.host.files }
    graphs := [([], app), (hostModule.pkg, lib)]
    records := (rootIface, {}) :: p.records }

#guard match boundUnit boundWithEntries with
  | .ok u => u.walk.bound [] "other" == some hostModule.pkg && u.modules == [rootMod, hostModule]
  | _ => false

#guard
  let p := boundWithEntries
  let q := input p rootMod
  (p.graphAt []).entries == [entryOf "app" ["main"] false] &&
    (q.graphAt []).entries == [] && (q.graphAt hostModule.pkg).entries == [libraryEntry] &&
    q.graphs == [([], { p.graphAt [] with entries := [] }), (hostModule.pkg, p.graphAt hostModule.pkg)]

private def bundleWithEntry : Program :=
  let p := BundleSelection.direct
  { p with graphs := [(p.stdRoot, { p.graphAt p.stdRoot with entries := [libraryEntry] })] }

#guard bundleWithEntry.unitModules == BundleSelection.expected
#guard
  let p := bundleWithEntry
  let q := input p rootMod
  (q.graphAt p.stdRoot).entries == [libraryEntry] && q.graphs == p.graphs

private def nextSite : Site := ⟨x.interfaceFile, 25, 36⟩

private def withLoop (p : Program) : Program :=
  let loop : DeclView :=
    { kind := .struct, name := "Loop", site := ⟨x.interfaceFile, 11, 24⟩,
      fields := [{ name := "next", ty := tyN "Loop", site := nextSite }] }
  { p with records := p.records.map fun (f, r) =>
      (f, if f == x.interfaceFile then { r with items := r.items ++ [.decl loop] } else r) }

private def seesLoop (p : Program) : Bool :=
  ((invOf p x).find? (.program x "Loop")).isSome &&
    ((tagged judgments p x).filterMap fun (_, r) =>
      if r.rule == "TYPE-2" then some r.site else none) == [nextSite]

#guard (withLoop (bundle [])).unitModules == [rootMod]
#guard seesLoop (withLoop BundleSelection.direct)
#guard seesLoop (withLoop (bundle []))

end InputChecks

/-- An entry's composition, when the program's bound unit forms. -/
def composesOf (p : Program) (e : EntryDecl) : Option Verdict :=
  let typed := p.typed fixtureParams l3Fixture
  match boundUnit typed with
  | .ok u => some (composes fixtureParams probeFuel (selectFor p) [] (perFunction (fun _ _ => []))
      fixtureSupplied typed u e)
  | _ => none

/-! ## Pair 1: another module's implementation record -/

#guard ScopeView.of closureScope pendingChecks rootMod == ScopeView.of closureScope pendingDefined rootMod
#guard verdictOf pendingChecks rootMod == none
#guard verdictOf pendingDefined rootMod == none
-- Composition reads the implementation record: `later` is pending in the
-- first program and defined in the second.
#guard match composesOf pendingChecks callerEntry with
  | some (.reject r) => r.rule == "MOD-8"
  | _ => false
#guard composesOf pendingDefined callerEntry == some .accept

/-! ## Pair 2: a named module's interface -/

#guard !(ScopeView.of namedScope (privateFieldsInsideWith true) rootMod ==
  ScopeView.of namedScope (privateFieldsInsideWith false) rootMod)
#guard !(ScopeView.of closureScope (privateFieldsInsideWith true) rootMod ==
  ScopeView.of closureScope (privateFieldsInsideWith false) rootMod)
#guard verdictOf (privateFieldsInsideWith true) rootMod == none
#guard (verdictOf (privateFieldsInsideWith false) rootMod).map (·.rule) == some "MOD-5"

end Kernel.Modules.Fixtures
