import Fixtures.Modules
import Whitefoot.ModuleInputs
import Whitefoot.TypeProof.Sources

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
- Pair 3 differs only in a private type of another module that one fixed
  operation supplier names as a result.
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

namespace Boundaries

-- The first record uses x.f as a module alias. The shadow record uses
-- the same spelling as a call. Neither can contribute the other's keys.
#guard
  let p := { aliasOnly with records := aliasOnly.records ++ collision.records }
  let q := { p with records := collision.records ++ aliasOnly.records }
  requests p rootMod == [⟨x.pkg, ["x", "f"]⟩] &&
    requests q rootMod == [⟨x.pkg, ["base"]⟩, x]

-- Preserve occurrences in the bundle, even across a missing own record.
-- A derived field access on the first foreign hit disappears. A later
-- empty hit neither replaces that interface nor adds another record.
#guard
  let p := BundleSelection.direct
  let r := p.view x.interfaceFile
  let filled := { r with uses := [useAt x.interfaceFile (.field (.decl x "T") "v") 12 15] }
  let q := { p with main := .bundle [stdBundleFile, rootMain, stdBundleFile],
                     records := [(x.interfaceFile, filled), (stdBundleFile, p.view stdBundleFile),
                                 (x.interfaceFile, {})] }
  let body := (stdBundleFile, p.view stdBundleFile)
  (input q rootMod).records == [body, body, (x.interfaceFile, r)] &&
    (input { q with records := (x.interfaceFile, {}) :: q.records } rootMod).records ==
      [body, body, (x.interfaceFile, {})]

private def cycleRecord (f : FileId) (name : String) (start : Nat) : RecordView :=
  let d : DeclView :=
    { kind := .struct, name, site := ⟨f, 0, start⟩,
      fields := [{ name := "next", ty := tyN name, site := ⟨f, start, start + 10⟩ }] }
  { items := [.decl d] }

-- A graph with a self dependency fails MOD-1. The two modules still
-- have distinct identities at the same directory. Only the target supplies
-- sign.wf. Neither the self edge nor the shared key merges declarations.
private def sameDirectory : Program :=
  { main := .graph [], stdRoot := ["data"],
    host := { dirs := [[], ["data"]], files := [graphFile, dataSign, dataIface] },
    graphs := [([], { rows := [row ["data"] [pkgP ["data"], stdP []]] }),
               (["data"], { rows := [row [] []] })],
    records := [(dataSign, cycleRecord dataSign "Tail" 12), (dataIface, cycleRecord dataIface "Loop" 24)] }

#guard unitRule (boundUnit sameDirectory) == some "MOD-1"
#guard
  let lib : ModId := ⟨["data"], []⟩
  let inv := invOf sameDirectory dataMod
  requests sameDirectory dataMod == [lib] &&
    (inv.decls.map Prod.fst).filter (fun | .program .. => true | _ => false) ==
      [.program dataMod "Loop", .program dataMod "Tail", .program lib "Loop"]

private def cycleSites (js : List ModuleJudgment) (p : Program) :=
  (tagged js p dataMod).filterMap fun (s, r) =>
    if r.rule == "TYPE-2" then some (s, r.site) else none

-- Interface before implementation, even when the store and offsets
-- give the reverse order. The full judgment still needs a formed unit.
#guard
  let p := moduleProgram signFiles.1 signFiles.2 (dataGraph []) sameDirectory.records
  let full := chapter6Judgments fixtureParams l3Fixture
  let q := withEntries p [callerEntry]
  cycleSites full sameDirectory == [] &&
    cycleSites full p == [(.semantic, ⟨dataIface, 24, 34⟩), (.semantic, ⟨dataSign, 12, 22⟩)] &&
    cycleSites judgments q == cycleSites full p &&
    tagged judgments (p.typed fixtureParams l3Fixture) dataMod == tagged judgments (q.typed fixtureParams l3Fixture) dataMod
#guard cycleSites judgments sameDirectory ==
  [(.semantic, ⟨dataIface, 24, 34⟩), (.semantic, ⟨dataSign, 12, 22⟩)]

-- CONST-2 must substitute the argument of Cell before evaluating the
-- array. A private record changes the full reader's depth.
private def arrayConstant : Program :=
  let a := tyN "Array" [tyP "u8", [.const { left := .num 2 }]]
  let cell : DeclView :=
    { kind := .struct, name := "Cell", generic := true, header := { generics := [{ name := "T" }] },
      fields := [{ name := "value", ty := tyN "T", site := ⟨dataIface, 16, 25⟩ }],
      site := ⟨dataIface, 0, 15⟩ }
  let c : DeclView :=
    { kind := .constDecl, name := "cell", constTy := tyN "Cell" [a], site := ⟨dataIface, 30, 96⟩,
      cvalue := [.construct (here "Cell") [a] none ["value"], .list 2, .num 3 "u8", .num 5 "u8"] }
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"]])
    [(dataIface, { items := [.decl cell, .decl c] }), (dataSign, {}), (rootIface, {}), (rootMain, {})]

#guard (input arrayConstant rootMod).records.map Prod.fst == [rootIface, rootMain, dataIface]
#guard
  let p := arrayConstant
  let q := input p rootMod
  let env := fun (r : Program) inv => interfaceConstEnv fixtureParams l3Fixture r inv (r.records.length + 1) dataMod
  let t := Ty.named (.program dataMod "Cell") [Ty.prelude "Array" [Ty.u8] [.lit 2]] []
  let v := Owned.agg false 0 (.full (.fullArray [.int 8 false 3, .int 8 false 5]) .nil)
  let full := env p (Inventory.ofProgram fixtureParams l3Fixture p)
  full == [("cell", t, v)] && env q (invOf p rootMod) == full &&
    p.unitModules == [dataMod, rootMod] &&
    p.unitModules.all fun m => (tagged judgments p m).isEmpty && (moduleStaged fixtureParams l3Fixture p m).isEmpty

end Boundaries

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

/-! ## Pair 3: an operation result naming another module's private type

The chapter 6 judgments are quantified over every supplier, including one
`externalAt` refuses. Here the same supplier gives `imin` a result that
neither its operands nor its type arguments name, and the two programs
differ only in whether `data::Hidden` in `data/sign.wf` is `nocopy`. The
caller compares the result with itself. -/

private def hidden : Ty := .named (.program dataMod "Hidden") [] []

private def supplying (t : Ty) : L3Params :=
  { l3Fixture with opResult := fun op xs ys =>
      if op == "imin" then some t else l3Fixture.opResult op xs ys }

private def compareResult (restricted : Bool) : Program :=
  let other : DeclView :=
    { kind := .struct, name := "Hidden", site := signAt 0 20,
      modifier := if restricted then .nocopy else .none,
      fields := [{ name := "value", ty := tyP "u8", site := signAt 21 30 }] }
  let a := lit "1" "u8" (mainAt 32 36)
  let b := lit "2" "u8" (mainAt 38 42)
  let caller := fnDef "test" rootMain 0 18
    [letCall "x" (callW (here "imin") (mainAt 27 43) [("", a), ("", b)]) (mainAt 19 44),
     stmt (.ret [.infix "==" (rd "x" (mainAt 52 53)) (rd "x" (mainAt 57 58)) (mainAt 52 58)]) (mainAt 45 59)]
    { results := [{ name := "r", ty := tyN "Bool" }], row := [.lit "pure"] }
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl other] }), (rootIface, {}),
     (rootMain, { items := [.decl caller] })]

private def callerReports (l3 : L3Params) (p : Program) :=
  tagged (chapter6Judgments fixtureParams l3) p rootMod

#guard ScopeView.of closureScope (compareResult false) rootMod ==
  ScopeView.of closureScope (compareResult true) rootMod
#guard callerReports l3Fixture (compareResult false) == []
#guard callerReports l3Fixture (compareResult true) == []
-- externalAt reads the raw supplier, so both programs keep failing it.
#guard [false, true].all fun b => !(L3.externalResults fixtureParams (supplying hidden) (compareResult b))
#guard callerReports (supplying hidden) (compareResult false) ==
  callerReports (supplying hidden) (compareResult true)
-- The restricted input of #1555 gives the same reports as the whole program.
#guard [false, true].all fun b =>
  tagged (L3.ModuleInput.judgments fixtureParams (supplying hidden)) (compareResult b) rootMod ==
    callerReports (supplying hidden) (compareResult b)

/-! The read both typing rules use. It keeps a result whose program types
come from the operands or the type arguments, at any depth, and withholds
one that names any other program type. -/

private def readAt (t : Ty) (ts us : List Ty) : Option Ty := (supplying t).readResult "imin" ts us

private def option (t : Ty) : Ty := Ty.prelude "Option" [t]

#guard readAt hidden [] [Ty.u8, Ty.u8] == none
#guard readAt (option hidden) [] [Ty.u8, Ty.u8] == none
#guard readAt (.run false hidden) [] [Ty.u8, Ty.u8] == none
#guard readAt (option (.named (.program rootMod "Hidden") [] [])) [] [hidden] == none
#guard readAt (option (option hidden)) [] [Ty.u8, option Ty.u8] == none
#guard readAt Ty.bool [] [Ty.u8, Ty.u8] == some Ty.bool
#guard readAt hidden [] [hidden] == some hidden
#guard readAt hidden [option hidden] [Ty.u8] == some hidden
#guard readAt (.run true (option hidden)) [] [Ty.u8, .run false (option hidden)] ==
  some (.run true (option hidden))

end Kernel.Modules.Fixtures
