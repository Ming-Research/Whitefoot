import Fixtures.Modules
import Whitefoot.ExpansionLimit
import Whitefoot.TypeProof.Sources

/-!
# Programs that show what a module's verdict reads

`ModuleVerdictReadsOnlyInterfaces` (`Whitefoot/Modules/Statements.lean`)
states that a module's verdict is a function of its own records, the graph
records and the interface records of the modules it reaches. These pairs
show that the hypothesis can be met and is no stronger than needed.

- Pair 1 differs only in another module's implementation record: the
  closure scope's views of the calling module are equal, and so are its
  verdicts, while composition, which does read that record, differs.
- Pair 2 differs in a named module's interface: the views differ, and the
  verdict changes from none to MOD-5.
- Pair 3 varies an unrelated field's depth while keeping a long
  TYPE-2 cycle and its entire diagnostic unchanged.
- Pair 4 differs only in a private type of another module that one fixed
  operation supplier names as a result.
- Pair 5 changes a foreign recursive call, including one whose recorded
  site names the caller's file.
- Pair 6 changes whether a bundle selects the library module asked about.
- Pair 7 adds an implementation record beside an interface const that the
  caller reads.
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

private def judgments := chapter6Judgments fixtureParams l3Fixture

/-- The whole program's reports, read from every record. -/
private def wholeReports (p : Program) (m : ModId) : List Kernel.Staged :=
  (type6Inventory fixtureParams l3Fixture p m).map (Stage.inventory, ·) ++ moduleStaged fixtureParams l3Fixture p m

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
      d.fields.map (·.ty) == [.named (.program leaf "Leaf") [] [] []]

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

-- On the input's explicit inventory, nominals and record order, the
-- direct query of the selected library module gives the whole
-- program's TYPE-2 report.
#guard
  let p := withLoop BundleSelection.direct
  let i := L3.ModuleInput.read p x
  let own := layoutCycleFaults fixtureParams l3Fixture i.program
    (i.inventory fixtureParams l3Fixture) i.nominals i.order x
  !own.isEmpty && own == layoutCycleFaults fixtureParams l3Fixture p
    (Inventory.ofProgram fixtureParams l3Fixture p) p.nominals p.unitOrdinal x

-- The build that does not select the library: the direct query of x
-- reports the loop once, at Loop.next, on the input's explicit inventory,
-- nominals and record order. The whole program has no report to compare
-- with, since its unit omits x.
#guard
  let i := L3.ModuleInput.read (withLoop (bundle [])) x
  (layoutCycleFaults fixtureParams l3Fixture i.program (i.inventory fixtureParams l3Fixture)
      i.nominals i.order x).map (·.site) == [nextSite]

-- TYPE-2 orders eligible fields by the bound unit's records. x's
-- interface precedes its implementation record, against the offsets of
-- Wrap.value and S.w on the cycle S → Wrap<S> → Option<S> → S. The input
-- of x cannot form that unit: the bundle's selection reads the bundle's
-- records, which the input lacks.
private def xImpl : FileId := (x.dir, "a.wf")
private def wrapValue : Site := ⟨x.interfaceFile, 60, 80⟩

private def acrossRecords (p : Program) : Program :=
  let wrap : DeclView :=
    { kind := .struct, name := "Wrap", isPublic := true, site := ⟨x.interfaceFile, 40, 59⟩,
      generic := true, header := { generics := [{ name := "T" }] },
      fields := [{ name := "value", ty := tyN "Option" [tyN "T"], site := wrapValue }] }
  let s : DeclView :=
    { kind := .struct, name := "S", site := ⟨xImpl, 0, 10⟩,
      fields := [{ name := "w", ty := tyN "Wrap" [tyN "S"], site := ⟨xImpl, 11, 30⟩ }] }
  { p with
    host := { p.host with files := p.host.files ++ [xImpl] }
    records := (p.records.map fun (f, r) =>
      (f, if f == x.interfaceFile then { r with items := r.items ++ [.decl wrap] } else r)) ++
      [(xImpl, { items := [.decl s] })] }

private def type2Sites (js : List ModuleJudgment) (p : Program) : List Site :=
  (tagged js p x).filterMap fun (_, r) => if r.rule == "TYPE-2" then some r.site else none

#guard
  let p := acrossRecords BundleSelection.direct
  p.recordsOf x == [x.interfaceFile, xImpl] && p.unitModules == BundleSelection.expected &&
    ordinalsOf p x.interfaceFile < ordinalsOf p xImpl &&
    !((input p x).unitModules.contains x) &&
    (wholeReports p x).filterMap (fun (_, r) => if r.rule == "TYPE-2" then some r.site else none) == [wrapValue]
#guard type2Sites judgments (acrossRecords BundleSelection.direct) == [wrapValue]
#guard type2Sites judgments (acrossRecords (bundle [])) == [wrapValue]

-- TYPE-6 control. x's implementation record redeclares its interface's
-- `W` with one more const parameter, and x's own TYPE-6 check reports
-- it. The whole program's inventory then has a key for `W`'s const form,
-- which the bundle module's input, reading only x's interface, lacks,
-- and the two copy summaries differ there.
private def redeclared (p : Program) : Program :=
  let w : DeclView :=
    { kind := .struct, name := "W", isPublic := true, modifier := .nocopy,
      site := ⟨x.interfaceFile, 90, 99⟩ }
  let wide : DeclView :=
    { kind := .struct, name := "W", modifier := .nocopy, site := ⟨xImpl, 31, 50⟩,
      header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] } }
  { p with
    host := { p.host with files := p.host.files ++ [xImpl] }
    records := (p.records.map fun (f, r) =>
      (f, if f == x.interfaceFile then { r with items := r.items ++ [.decl w] } else r)) ++
      [(xImpl, { items := [.decl wide] })] }

#guard
  let p := redeclared BundleSelection.direct
  let k : DeclId × Cap := (.program x "W", .consts [false])
  let whole := Inventory.ofProgram fixtureParams l3Fixture p
  let own := (L3.ModuleInput.read p rootMod).inventory fixtureParams l3Fixture
  !(type6Inventory fixtureParams l3Fixture (L3.ModuleInput.read p x).program x).isEmpty &&
    (Kernel.keys whole).contains k && !(Kernel.keys own).contains k &&
    Table.get (summaries copyFollow whole) k != Table.get (summaries copyFollow own) k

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

private def cycleSites (reports : List Kernel.Staged) :=
  reports.filterMap fun (s, r) => if r.rule == "TYPE-2" then some (s, r.site) else none

private def inputSites (p : Program) := cycleSites (tagged judgments p dataMod)
private def wholeSites (p : Program) := cycleSites (wholeReports p dataMod)

-- Interface before implementation, even when the store and offsets
-- give the reverse order. The whole program's reports need a formed unit.
#guard
  let p := moduleProgram signFiles.1 signFiles.2 (dataGraph []) sameDirectory.records
  let q := withEntries p [callerEntry]
  wholeSites sameDirectory == [] &&
    wholeSites p == [(.semantic, ⟨dataIface, 24, 34⟩), (.semantic, ⟨dataSign, 12, 22⟩)] &&
    inputSites q == wholeSites p &&
    tagged judgments (p.typed fixtureParams l3Fixture) dataMod == tagged judgments (q.typed fixtureParams l3Fixture) dataMod
#guard inputSites sameDirectory ==
  [(.semantic, ⟨dataIface, 24, 34⟩), (.semantic, ⟨dataSign, 12, 22⟩)]

-- CONST-2 must substitute the argument of Cell before evaluating the
-- array. A private record changes the record count, not the depth.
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
#guard (input arrayConstant rootMod).records.length < arrayConstant.records.length &&
  interfaceDepth (input arrayConstant rootMod) == interfaceDepth arrayConstant
#guard
  let p := arrayConstant
  let q := input p rootMod
  let env := fun (r : Program) inv => interfaceConstEnv fixtureParams l3Fixture r inv (interfaceDepth r) dataMod
  let t := Ty.named (.program dataMod "Cell") [Ty.prelude "Array" [Ty.u8] [.lit 2]] [] []
  let v := Owned.agg false 0 (.full (.fullArray [.int 8 false 3, .int 8 false 5]) .nil)
  let full := env p (Inventory.ofProgram fixtureParams l3Fixture p)
  full == [("cell", t, v)] && env q (invOf p rootMod) == full &&
    p.unitModules == [dataMod, rootMod] &&
    p.unitModules.all fun m => (tagged judgments p m).isEmpty && (moduleStaged fixtureParams l3Fixture p m).isEmpty

end Boundaries

/-! ## Lookups of retained declarations (#1556)

Each control looks a path up from a retained record in the restricted
program and in the source program, and again in the restricted program
without the interface record that the lookup reads. -/

private def lookupKey : Except Kernel.Miss Kernel.Found → String
  | .ok f => s!"found {f.key}"
  | .error .qualified => "qualified"
  | .error _ => "miss"

private def probeDecl (f : FileId) : DeclView := { kind := .func, name := "probe", site := ⟨f, 0, 0⟩ }

/-- A lookup from record `f` of module `n` in program `q`. -/
private def lookAt (q : Program) (n : ModId) (f : FileId) (u : Kernel.NameUse) : String :=
  lookupKey (Kernel.lookup (Kernel.NameScope.of fixtureParams l3Fixture q n f (probeDecl f)) u)

private def calleeUse (q : Path) : Kernel.NameUse :=
  { path := q, domain := .lexical, admits := [.function, .fnParam], role := "callee", point := none,
    site := default }

private def typeNameAt (q : Path) : Kernel.NameUse :=
  { path := q, domain := .nominal, admits := [.genericType, .nominalType, .interface, .binding],
    role := "type name", point := none, site := default }

/-- A program without the records of one file. -/
private def without (q : Program) (f : FileId) : Program :=
  { q with records := q.records.filter (·.1 != f) }

-- A direct dependency: the caller's record names `pkg::data::later`.
#guard
  let u := calleeUse (pkgP ["data", "later"])
  let k := lookAt (input pendingChecks rootMod) rootMod rootMain u
  k.startsWith "found" && k == lookAt pendingChecks rootMod rootMain u
#guard
  let u := calleeUse (pkgP ["data", "later"])
  lookAt (without (input pendingChecks rootMod) dataIface) rootMod rootMain u !=
    lookAt (input pendingChecks rootMod) rootMod rootMain u

-- A transitive dependency: data's interface names `pkg::leaf::Leaf`, which
-- the caller may not name.
#guard
  let u := typeNameAt (pkgP ["leaf", "Leaf"])
  let k := lookAt (input throughData rootMod) dataMod dataIface u
  k.startsWith "found" && k == lookAt throughData dataMod dataIface u
#guard
  let u := typeNameAt (pkgP ["leaf", "Leaf"])
  lookAt (without (input throughData rootMod) leaf.interfaceFile) dataMod dataIface u !=
    lookAt (input throughData rootMod) dataMod dataIface u

-- A missing interface record: the miss is a miss in both programs.
private def pendingMissing : Program := without pendingChecks dataIface

#guard
  let u := calleeUse (pkgP ["data", "later"])
  let k := lookAt (input pendingMissing rootMod) rootMod rootMain u
  !k.startsWith "found" && k == lookAt pendingMissing rootMod rootMain u
#guard
  let u := calleeUse (pkgP ["data", "later"])
  lookAt (input pendingMissing rootMod) rootMod rootMain u !=
    lookAt (input pendingChecks rootMod) rootMod rootMain u

-- An alias: the bundle's record names `std::x::f` by an item alias `g`.
private def itemAlias : Program :=
  bundle [.aliasItem { name := "g", upper := false, path := BundleSelection.target, site := BundleSelection.site }]

#guard
  let k := lookAt (input itemAlias rootMod) rootMod stdBundleFile (calleeUse (here "g"))
  k.startsWith "found" && k == lookAt itemAlias rootMod stdBundleFile (calleeUse (here "g"))
#guard
  lookAt (without (input itemAlias rootMod) x.interfaceFile) rootMod stdBundleFile (calleeUse (here "g")) !=
    lookAt (input itemAlias rootMod) rootMod stdBundleFile (calleeUse (here "g"))

-- A bound package: the caller names `other::x::f` through its graph's binding.
#guard
  let k := lookAt (input boundWithEntries rootMod) rootMod stdBundleFile (calleeUse otherPath)
  k.startsWith "found" && k == lookAt boundWithEntries rootMod stdBundleFile (calleeUse otherPath)
#guard
  lookAt (without (input boundWithEntries rootMod) hostModule.interfaceFile) rootMod stdBundleFile
      (calleeUse otherPath) !=
    lookAt (input boundWithEntries rootMod) rootMod stdBundleFile (calleeUse otherPath)

-- A function with an interface header and a body is found at its header,
-- whose record the restricted program holds without the body's.
private def signScope (q : Program) : Option (ModId × FileId × Bool) :=
  (Kernel.L3.inventoryScope fixtureParams l3Fixture q dataMod "sign_of" (· == .func)).map
    fun s => (s.m, s.f, s.d.body)

#guard
  signScope (input pendingChecks rootMod) == some (dataMod, dataIface, false) &&
    signScope (input pendingChecks rootMod) == signScope pendingChecks
#guard signScope (without (input pendingChecks rootMod) dataIface) != signScope (input pendingChecks rootMod)

-- A bundle that selects no library module requests no interface. A
-- qualified use whose role admits no module domain is a qualified miss in
-- both programs, although the source program's library declares the path.
#guard
  let p := bundle []
  let u : Kernel.NameUse := { calleeUse BundleSelection.target with admits := [.nominalType] }
  requests p rootMod == [] && lookAt (input p rootMod) rootMod stdBundleFile u == "qualified" &&
    lookAt p rootMod stdBundleFile u == "qualified" &&
    (lookAt p rootMod stdBundleFile (calleeUse BundleSelection.target)).startsWith "found"

/-! ## Typing in a module's input (#1560)

Each control types every declaration of the queried module in its input
and in the source program, and compares what `ModuleInput.Typing`
compares: each declaration's typing reports, argument reports, const slot
reports, TYPE-9 questions and placement reports, and the module's
per-declaration and CONST-2 reports. -/

/-- Each declaration of `m` in `q`, typed with `inv`, as the text of the
parts `declarationReads` compares. -/
private def declarationParts (q : Program) (inv : Inventory) (m : ModId) : List String :=
  (moduleDecls q m).map fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture q m f d
    let x := Kernel.typeDeclState sc inv
    let qs := Kernel.type9Questions sc x.2
    reprStr (x.1.staged, Kernel.argumentReports sc inv x.1.staged,
      (d.constSlots sc).flatMap Kernel.ConstSlot.faults, qs, Kernel.placementReports inv qs)

/-- The checks of `m` with the source program's inventory. -/
private def originalChecks (p : Program) (m : ModId) : Kernel.ModuleChecks :=
  Kernel.moduleChecks fixtureParams l3Fixture p m (Inventory.ofProgram fixtureParams l3Fixture p)
    p.nominals p.unitOrdinal

private def typingAgrees (p : Program) (m : ModId) : Bool :=
  let i := L3.ModuleInput.read p m
  let c := i.checks fixtureParams l3Fixture
  let o := originalChecks p m
  declarationParts i.program (invOf p m) m ==
      declarationParts p (Inventory.ofProgram fixtureParams l3Fixture p) m &&
    c.perDecl == o.perDecl && c.constants == o.constants && c.const2 == o.const2

/-- The rules of `m`'s per-declaration reports in the source program. -/
private def declRules (p : Program) (m : ModId) : List String :=
  (originalChecks p m).perDecl.map (·.2.rule)

private def u8Result : Sig := u8Sig

/-- `data`'s interface: `Pages`, whose field is paged, `Plain`, an
interface `I` with a member `run`, its binding `B` to `one`, `one`'s
header and a const `limit`. -/
private def typingItems : List ItemView :=
  [.decl { kind := .struct, name := "Pages", isPublic := true, site := ⟨dataIface, 0, 15⟩,
           fields := [{ name := "elements", ty := tyN "Paged" [tyP "u64"], site := ⟨dataIface, 18, 39⟩ }] },
   .decl { kind := .struct, name := "Plain", isPublic := true, site := ⟨dataIface, 40, 55⟩,
           fields := [{ name := "value", ty := tyP "u64", site := ⟨dataIface, 58, 70⟩ }] },
   .decl { kind := .interface, name := "I", isPublic := true, site := ⟨dataIface, 72, 80⟩,
           members := [{ name := "run", sig := { results := [{ name := "result", ty := tyP "u8" }],
                                                 row := [.lit "pure"] },
                         site := ⟨dataIface, 82, 110⟩ }] },
   .decl { kind := .func, name := "one", isPublic := true, doc := true, header := u8Result,
           site := ⟨dataIface, 112, 150⟩ },
   .decl { kind := .binding, name := "B", isPublic := true, bindsTo := some (here "I", []),
           entries := [{ member := "run", fn := here "one", site := ⟨dataIface, 170, 179⟩ }],
           site := ⟨dataIface, 152, 168⟩ },
   .decl { kind := .constDecl, name := "limit", isPublic := true, constTy := tyP "u8",
           cvalue := [.num 3 "u8"], site := ⟨dataIface, 182, 210⟩ }]

/-- `pkg::data: []; pkg: [pkg::data];`, `data`'s interface and `one`'s
body, and the root module's `main.wf` items. -/
private def typingProgram (items : List ItemView) : Program :=
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := typingItems }),
     (dataSign, { items := [.decl (fnDef "one" dataSign 0 10 [retAtom (lit "1" "u8" (signAt 19 23)) (signAt 12 24)])] }),
     (rootMain, { items }), (rootIface, {})]

/-- `struct Holder { inner: pkg::data::name; }`. -/
private def holding (name : String) : Program :=
  typingProgram
    [.decl { kind := .struct, name := "Holder", site := mainAt 0 15,
             fields := [{ name := "inner", ty := [.name (pkgP ["data", name]) 0], site := mainAt 18 45 }] }]

-- A field of a type from `data`'s interface whose part is paged: TYPE-9
-- refuses it alike in the input and in the source program.
#guard typingAgrees (holding "Pages") rootMod && (declRules (holding "Pages") rootMod).contains "TYPE-9"
-- A field of a plain type from `data`'s interface is placed in both.
#guard typingAgrees (holding "Plain") rootMod && !(declRules (holding "Plain") rootMod).contains "TYPE-9"

/-- `fn outer<interface pkg::data::I>() -> result: u8 pure { return
pkg::data::I::run(); }` and `fn caller() -> result: u8 pure { return
outer::<pkg::data::B>(); }`: a member call through `data`'s binding. -/
private def throughBinding : Program :=
  typingProgram
    [.decl (fnDef "outer" rootMain 0 40
       [stmt (.ret [.call (callW (pkgP ["data", "I"]) (mainAt 50 58) (member := some "run"))]) (mainAt 43 59)]
       { u8Sig with generics := [{ name := "I", kind := "interface", group := some (pkgP ["data", "I"]) }] }),
     .decl (fnDef "caller" rootMain 62 90
       [stmt (.ret [.call (callW (here "outer") (mainAt 100 128) [] [[.name (pkgP ["data", "B"]) 0]])])
         (mainAt 93 129)])]

#guard typingAgrees throughBinding rootMod && declRules throughBinding rootMod == []

/-- `alias limit = pkg::data::limit;`, `const total: u8 = limit;` and
`fn caller() -> result: u8 pure { let k = limit; return pkg::data::one(); }`. -/
private def importedUses : Program :=
  typingProgram
    [pathAlias "limit" false ["data", "limit"] rootMain 0 30,
     .decl { kind := .constDecl, name := "total", constTy := tyP "u8", cvalue := [.ident "limit"],
             site := mainAt 32 56 },
     .decl (fnDef "caller" rootMain 58 90
       [stmt (.letE "k" (.atom (rd "limit" (mainAt 101 106)))) (mainAt 93 107),
        stmt (.ret [.call (callW (pkgP ["data", "one"]) (mainAt 117 134))]) (mainAt 110 135)])]

#guard typingAgrees importedUses rootMod && declRules importedUses rootMod == [] &&
  (originalChecks importedUses rootMod).constants == []

/-- `fn caller() -> result: u8 pure { return pkg::data::B::run(); }`: the
qualified callee names a binding, which no member call admits. -/
private def bindingCallee : Program :=
  typingProgram
    [.decl (fnDef "caller" rootMain 0 30
       [stmt (.ret [.call (callW (pkgP ["data", "B"]) (mainAt 40 60) (member := some "run"))]) (mainAt 33 61)])]

-- The failed lookup's TYPE-6 report is the same in the input and the
-- source program.
#guard typingAgrees bindingCallee rootMod && declRules bindingCallee rootMod == ["TYPE-6"]

/-! ## Expansions and CONST-2's environments (#1557)

Each control compares what `ModuleInput.Expansions` and `Environments`
compare: FN-3 condition 7's reports, each own const's named value, and
the const environment of each requested interface, in the module's input
and in the source program. -/

/-- The const environments of `m`'s requested interfaces, in the input and
in the source program. -/
private def envsAgree (p : Program) (m : ModId) : Bool :=
  let i := L3.ModuleInput.read p m
  i.interfaces.all fun n =>
    interfaceConstEnv fixtureParams l3Fixture i.program (invOf p m) (interfaceDepth i.program) n ==
      interfaceConstEnv fixtureParams l3Fixture p (Inventory.ofProgram fixtureParams l3Fixture p) (interfaceDepth p) n

/-- FN-3 condition 7's reports and each own const's named value, in the
input and in the source program. -/
private def expansionsAgree (p : Program) (m : ModId) : Bool :=
  let i := L3.ModuleInput.read p m
  (i.checks fixtureParams l3Fixture).bindings == (originalChecks p m).bindings &&
    (moduleDecls p m).all fun (f, d) =>
      d.kind != .constDecl ||
        namedConstInt (Kernel.NameScope.of fixtureParams l3Fixture i.program m f d) (.decl m d.name) d ==
          namedConstInt (Kernel.NameScope.of fixtureParams l3Fixture p m f d) (.decl m d.name) d

/-- The const environment of `n`'s interface in the source program. -/
private def envOf (p : Program) (n : ModId) : ConstEnv :=
  interfaceConstEnv fixtureParams l3Fixture p (Inventory.ofProgram fixtureParams l3Fixture p) (interfaceDepth p) n

/-- `data`'s interface items, its implementation's items and the root
module's `main.wf` items. -/
private def twoModules (dataItems sign rootItems : List ItemView) : Program :=
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := dataItems }), (dataSign, { items := sign }), (rootMain, { items := rootItems }),
     (rootIface, {})]

private def constAt (name ty : String) (v : List CVTok) (s : Site) (pub : Bool := false) : DeclView :=
  { kind := .constDecl, name, isPublic := pub, constTy := tyP ty, cvalue := v, site := s }

/-- `alias limit = pkg::data::limit; const total: ty = limit;` beside
`typingItems`, `data`'s implementation holding a private const or not. -/
private def importedAt (ty : String) (hidden : Bool) : Program :=
  let spare := constAt "spare" "u8" [.num 9 "u8"] ⟨dataSign, 30, 50⟩
  twoModules typingItems (if hidden then [.decl spare] else [])
    [pathAlias "limit" false ["data", "limit"] rootMain 0 30,
     .decl (constAt "total" ty [.ident "limit"] (mainAt 32 56))]

-- An imported const of the type it is read at: no CONST-2 report in
-- either program, whatever `data`'s implementation holds.
#guard [false, true].all fun hidden =>
  let p := importedAt "u8" hidden
  input p rootMod == input (importedAt "u8" false) rootMod &&
    envsAgree p rootMod && expansionsAgree p rootMod && typingAgrees p rootMod &&
    (originalChecks p rootMod).constants == [] && (envOf p dataMod).any (·.1 == "limit")
-- Read at another type: the same CONST-2 report in both.
#guard [false, true].all fun hidden =>
  let p := importedAt "u16" hidden
  envsAgree p rootMod && expansionsAgree p rootMod && typingAgrees p rootMod &&
    ((originalChecks p rootMod).constants.map (·.2.rule)).contains "CONST-2"

/-- Whether a declaration of `m`, typed in the module's input, asks TYPE-9
about a value of type `t` at `place`, reported at `at_`. -/
private def asks (p : Program) (m : ModId) (t : Kernel.Ty) (place : Kernel.ValuePlace)
    (at_ : Kernel.Type9At) : Bool :=
  let i := L3.ModuleInput.read p m
  (moduleDecls i.program m).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture i.program m f d
    (Kernel.type9Questions sc (Kernel.typeDeclState sc (invOf p m)).2).any fun (q, _) =>
      q.site == place && q.at_ == at_ && match q.placed with
        | .value u => u == t
        | .reference _ => false

private def plainTy : Kernel.Ty := .named (.program dataMod "Plain") [] [] []

/-- The root module's items beside `typingItems` and `make`'s header, which
returns a `Plain`. `data`'s implementation holds a private type or not. -/
private def askedAt (rootItems : List ItemView) (hidden : Bool) : Program :=
  let make : DeclView :=
    { kind := .func, name := "make", isPublic := true, doc := true, site := ⟨dataIface, 220, 260⟩,
      header := { results := [{ name := "result", ty := tyN "Plain" }], row := [.lit "pure"] } }
  let spare : DeclView :=
    { kind := .struct, name := "Spare", site := ⟨dataSign, 30, 45⟩,
      fields := [{ name := "value", ty := tyP "u8", site := ⟨dataSign, 48, 57⟩ }] }
  twoModules (typingItems ++ [.decl make]) (if hidden then [.decl spare] else []) rootItems

/-- `fn caller() -> result: u8 pure { let v = pkg::data::make(); return 1_u8; }`. -/
private def boundResult (hidden : Bool) : Program :=
  askedAt
    [.decl (fnDef "caller" rootMain 0 30
      [letCall "v" (callW (pkgP ["data", "make"]) (mainAt 41 60)) (mainAt 33 61),
       retAtom (lit "1" "u8" (mainAt 71 75)) (mainAt 64 76)])] hidden

-- The binding places the callee's result type, and the call places its
-- field, alike in both programs.
#guard [false, true].all fun hidden =>
  let p := boundResult hidden
  input p rootMod == input (boundResult false) rootMod && typingAgrees p rootMod
#guard asks (boundResult true) rootMod plainTy .binding .type
#guard asks (boundResult true) rootMod (.int 64 false) .field .call

/-- `fn trade(first: &pkg::data::Plain, second: &pkg::data::Plain) -> result:
u8 pure { swap(first: first, second: second); return 1_u8; }`. -/
private def exchanged (hidden : Bool) : Program :=
  let operand (x : String) : Param := { name := x, kind := "&", ty := [.name (pkgP ["data", "Plain"]) 0] }
  askedAt
    [.decl (fnDef "trade" rootMain 0 80
      [stmt (.call (callW (here "swap") (mainAt 83 120)
        [("first", rd "first" (mainAt 95 100)), ("second", rd "second" (mainAt 110 116))])) (mainAt 83 121),
       retAtom (lit "1" "u8" (mainAt 131 135)) (mainAt 124 136)]
      { u8Sig with params := [operand "first", operand "second"] })] hidden

-- An exchange's operand places the type its reference names.
#guard [false, true].all fun hidden =>
  let p := exchanged hidden
  input p rootMod == input (exchanged false) rootMod && typingAgrees p rootMod
#guard asks (exchanged true) rootMod plainTy .exchangeOperand .call

/-- `leaf` declares `base`; `data` reads it through an alias as `limit`;
the root module reads `limit` through an alias as `total`. -/
private def aliasChain (v : Int := 3) : Program :=
  let f := leaf.interfaceFile
  moduleProgram (leaf.dir :: signFiles.1) (f :: signFiles.2)
    { rows := [row ["leaf"] [], row ["data"] [pkgP ["leaf"]], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [pathAlias "base" false ["leaf", "base"] dataIface 0 25,
                             .decl (constAt "limit" "u8" [.ident "base"] ⟨dataIface, 30, 50⟩ true)] }),
     (rootIface, {}),
     (rootMain, { items := [pathAlias "limit" false ["data", "limit"] rootMain 0 30,
                            .decl (constAt "total" "u8" [.ident "limit"] (mainAt 32 56))] }),
     (f, { items := [.decl (constAt "base" "u8" [.num v "u8"] ⟨f, 0, 20⟩ true)] })]

#guard
  let p := aliasChain
  envsAgree p rootMod && expansionsAgree p rootMod && typingAgrees p rootMod &&
    (originalChecks p rootMod).constants == [] && (envOf p dataMod).any (·.1 == "limit")
-- The environment sees the value at the end of the chain: another value
-- there gives another environment.
#guard envOf (aliasChain 3) dataMod != envOf (aliasChain 4) dataMod

/-- `data`'s `a` and `b` name each other; the root module reads `a`. -/
private def cyclicConsts : Program :=
  twoModules
    [.decl (constAt "a" "u8" [.ident "b"] ⟨dataIface, 0, 20⟩ true),
     .decl (constAt "b" "u8" [.ident "a"] ⟨dataIface, 21, 40⟩ true)] []
    [pathAlias "a" false ["data", "a"] rootMain 0 30, .decl (constAt "total" "u8" [.ident "a"] (mainAt 32 56))]

-- Neither program gives the cycle a value.
#guard
  let p := cyclicConsts
  envsAgree p rootMod && expansionsAgree p rootMod && typingAgrees p rootMod && (envOf p dataMod).isEmpty

/-- `interface J<T> {}`, `binding P = J<Q>;` and `binding Q = J<P>;`. -/
private def bindingCycle : Program :=
  let j : DeclView := { kind := .interface, name := "J", header := { generics := [{ name := "T" }] },
                        site := mainAt 0 10 }
  let b (name other : String) (a : Nat) : DeclView :=
    { kind := .binding, name, bindsTo := some (here "J", [tyN other]), site := mainAt a (a + 18) }
  twoModules typingItems [] [.decl j, .decl (b "P" "Q" 12), .decl (b "Q" "P" 32)]

-- FN-3 condition 7 reports the cycle alike.
#guard expansionsAgree bindingCycle rootMod && typingAgrees bindingCycle rootMod &&
  !(originalChecks bindingCycle rootMod).bindings.isEmpty

/-- `alias Run = pkg::data::I;`, `fn outer<interface Run>() -> result: u8
pure { return Run::run(); }` and a caller that applies `outer` to
`pkg::data::B` twice. -/
private def aliasedGroup : Program :=
  let call (a : Nat) := stmt (.ret [.call (callW (here "outer") (mainAt a (a + 28)) [] [[.name (pkgP ["data", "B"]) 0]])])
    (mainAt (a - 7) (a + 29))
  typingProgram
    [pathAlias "Run" true ["data", "I"] rootMain 0 20,
     .decl (fnDef "outer" rootMain 22 60
       [stmt (.ret [.call (callW (here "Run") (mainAt 70 78) (member := some "run"))]) (mainAt 63 79)]
       { u8Sig with generics := [{ name := "I", kind := "interface", group := some (here "Run") }] }),
     .decl (fnDef "caller" rootMain 82 200 [call 130, call 170])]

#guard expansionsAgree aliasedGroup rootMod && typingAgrees aliasedGroup rootMod

/-- The root module's `binding R = pkg::data::I<pkg::data::B>;`. -/
private def forwarder : DeclView :=
  { kind := .binding, name := "R", bindsTo := some (pkgP ["data", "I"], [[.name (pkgP ["data", "B"]) 0]]),
    site := mainAt 0 40 }

/-- `data`'s public `interface I<const a: u64> {}`, `binding C = I<5>;` and
`binding B = I<C>;` beside `forwarder`, `data`'s implementation holding a
private const or not. R's position 0 is B's, which is C's 5. -/
private def forwarded (c : Nat) (hidden : Bool) : Program :=
  let i : DeclView := { kind := .interface, name := "I", isPublic := true, site := ⟨dataIface, 0, 18⟩,
                        header := { generics := [{ name := "a", kind := "const", ty := tyP "u64" }] } }
  let bind (name : String) (arg : TyW) (a : Nat) : DeclView :=
    { kind := .binding, name, isPublic := true, bindsTo := some (here "I", [arg]), site := ⟨dataIface, a, a + 18⟩ }
  let spare := constAt "spare" "u8" [.num 9 "u8"] ⟨dataSign, 30, 50⟩
  twoModules [.decl i, .decl (bind "C" [.const { left := .num c }] 20), .decl (bind "B" (tyN "C") 40)]
    (if hidden then [.decl spare] else []) [.decl forwarder]

/-- What R's position `j` reads in `q` at the fuel `stepSlot` gives it: the
owning binding's module, file and name, its token and its const. -/
private def forwardedRead (q : Program) (j : Nat) : Option (ModId × FileId × String × Nat × ConstW) :=
  let sc := Kernel.NameScope.of fixtureParams l3Fixture q rootMod rootMain forwarder
  (Kernel.bindingConst (Kernel.L3.FullArguments.bound q) sc j).map fun (o, tok, c) => (o.m, o.f, o.d.name, tok, c)

-- A const position forwarded through two of another module's bindings
-- reads the same binding, token and const in both programs: C's 5.
#guard [false, true].all fun hidden =>
  let p := forwarded 5 hidden
  forwardedRead (L3.ModuleInput.read p rootMod).program 0 == forwardedRead p 0 &&
    (forwardedRead p 0).map (fun (_, _, name, _, c) => (name, c)) == some ("C", { left := .num 5 }) &&
    expansionsAgree p rootMod
-- The read sees the const at the end of the chain: another const there
-- gives another read.
#guard forwardedRead (forwarded 5 false) 0 != forwardedRead (forwarded 6 false) 0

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

/-! ## A private field outside the layout path (TYPE-2, MOD-8) -/

private def layoutSites (p : Program) (m : ModId) : List Site :=
  (tagged (chapter6Judgments fixtureParams l3Fixture) p m).filterMap fun (_, r) =>
    if r.rule == "TYPE-2" then some r.site else none

/- `Start` stores `D0<Start>`. Each generic wrapper stores two nested
applications of the next wrapper, and the last stores its parameter.
Following fields returns to Start after 512 steps. The other module's
field has no part in the cycle. -/

private def startField := mainAt 15 31

private def nestedLayout (deep : Bool) : Program :=
  let start : DeclView :=
    { kind := .struct, name := "Start", site := mainAt 0 14,
      fields := [{ name := "next", ty := tyN "D0" [tyN "Start"], site := startField }] }
  let wrappers := (List.range 9).map fun i =>
    let n := s!"D{i + 1}"
    let inner := if i == 8 then tyN "T" else tyN n [tyN n [tyN "T"]]
    let a := 40 + 40 * i
    ItemView.decl
      { kind := .struct, name := s!"D{i}", site := mainAt a (a + 14),
        generic := true, header := { generics := [{ name := "T" }] },
        fields := [{ name := "value", ty := inner, site := mainAt (a + 15) (a + 34) }] }
  let field := (List.range (if deep then 6 else 0)).foldl (fun t _ => tyN "Option" [t]) (tyP "u8")
  let other : DeclView :=
    { kind := .struct, name := "Other", site := signAt 0 14,
      fields := [{ name := "value", ty := field, site := signAt 15 74 }] }
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl other] }), (rootIface, {}),
     (rootMain, { items := .decl start :: wrappers })]

#guard (nestedLayout false).unitModules == [dataMod, rootMod]
#guard (nestedLayout true).unitModules == [dataMod, rootMod]
#guard ScopeView.of closureScope (nestedLayout false) rootMod ==
  ScopeView.of closureScope (nestedLayout true) rootMod
#guard layoutSites (nestedLayout true) rootMod == [startField]
#guard layoutSites (nestedLayout false) rootMod == [startField]

-- Compare the whole report as well as its site. The last destination
-- closes the path, so it adds no owner to the payload.
private def expectedOwners : List String :=
  let name := fun n => (DeclId.program rootMod n).text
  name "Start" :: (List.range 9).foldr (fun i rest => name s!"D{i}" :: (rest ++ rest)) []

#guard
  let faults := fun deep =>
    (tagged (chapter6Judgments fixtureParams l3Fixture) (nestedLayout deep) rootMod).filter
      fun (_, r) => r.rule == "TYPE-2"
  match faults false, faults true with
  | [(.semantic, r)], [(.semantic, s)] =>
    r == s && r.site == startField && r.payload.head? == some "condition 4" &&
    r.payload.length == 513 && r.repair.isSome && r.payload == "condition 4" :: expectedOwners
  | _, _ => false

-- One field per declaration reaches resolution, even though the same
-- ordinal occurs at many different instances in the payload.
#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture (nestedLayout false)
  let start := Ty.named (.program rootMod "Start") [] [] []
  match L3.LayoutSearch.search inv .belowRoot start with
  | .found r =>
    r.stem.isEmpty && r.cycle.length == 512 &&
      L3.LayoutReports.keys r.cycle ==
        ("Start" :: (List.range 9).map fun i => s!"D{i}").map (fun n => (DeclId.program rootMod n, 0))
  | _ => false

-- The module's own input at both private depths: the explicit inventory
-- returns along the same 512 steps, and the input's TYPE-2 reports equal
-- the whole program's, site and payload included.
#guard
  let start := Ty.named (.program rootMod "Start") [] [] []
  [false, true].all fun deep =>
    let p := nestedLayout deep
    let i := L3.ModuleInput.read p rootMod
    let own := i.inventory fixtureParams l3Fixture
    let whole := Inventory.ofProgram fixtureParams l3Fixture p
    let steps := match L3.LayoutSearch.search own .belowRoot start,
        L3.LayoutSearch.search whole .belowRoot start with
      | .found r, .found s =>
        r.cycle.length == 512 && L3.LayoutReports.keys r.cycle == L3.LayoutReports.keys s.cycle
      | _, _ => false
    let faults := layoutCycleFaults fixtureParams l3Fixture i.program own i.nominals i.order rootMod
    steps && faults.length == 1 &&
      faults == layoutCycleFaults fixtureParams l3Fixture p whole p.nominals p.unitOrdinal rootMod &&
      (tagged (chapter6Judgments fixtureParams l3Fixture) p rootMod).filter
          (fun (_, r) => r.rule == "TYPE-2") ==
        (moduleStaged fixtureParams l3Fixture p rootMod).filter
          (fun (_, r) => r.rule == "TYPE-2")


-- The summary and placement tables of the input's explicit inventory
-- equal the whole program's at every key the input declares, the queried
-- module's own among them.
private def tablesAgree (p : Program) (m : ModId) : Bool :=
  let own := (L3.ModuleInput.read p m).inventory fixtureParams l3Fixture
  let whole := Inventory.ofProgram fixtureParams l3Fixture p
  let tables := [copyFollow, dropFollow, eqFollow, constFollow].map fun P =>
    (summaries P own, summaries P whole)
  let places := (placeSummaries own, placeSummaries whole)
  let ks := Kernel.keys own
  ks.any (fun k => match k.1 with | .program n _ => n == m | _ => false) &&
    ks.all fun k => tables.all (fun (s, t) => Table.get s k == Table.get t k) &&
      PlaceTable.get places.1 k == PlaceTable.get places.2 k

#guard tablesAgree (nestedLayout false) rootMod && tablesAgree (nestedLayout true) rootMod
#guard tablesAgree (InputChecks.acrossRecords BundleSelection.direct) BundleSelection.x
#guard tablesAgree (InputChecks.withLoop BundleSelection.direct) BundleSelection.x

/-! ## Pair 4: an operation result naming another module's private type

The chapter 6 judgments are quantified over every supplier, including one
`externalAt` refuses. Here the same supplier gives `imin` a result that
neither its operands nor its type arguments name, and the two programs
differ only in whether `data::Hidden` in `data/sign.wf` is `nocopy`. The
caller compares the result with itself. -/

private def hidden : Ty := .named (.program dataMod "Hidden") [] [] []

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

/-- The caller's reports. -/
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
-- The judgments give the same reports as the whole program.
#guard [false, true].all fun b =>
  callerReports (supplying hidden) (compareResult b) ==
    moduleStaged fixtureParams (supplying hidden) (compareResult b) rootMod

/-! The read both typing rules use. It keeps a result whose program types
come from the operands or the type arguments, at any depth, and withholds
one that names any other program type. -/

private def readAt (t : Ty) (ts us : List Ty) : Option Ty := (supplying t).readResult "imin" ts us

private def option (t : Ty) : Ty := Ty.prelude "Option" [t]

#guard readAt hidden [] [Ty.u8, Ty.u8] == none
#guard readAt (option hidden) [] [Ty.u8, Ty.u8] == none
#guard readAt (.run false hidden) [] [Ty.u8, Ty.u8] == none
#guard readAt (option (.named (.program rootMod "Hidden") [] [] [])) [] [hidden] == none
#guard readAt (option (option hidden)) [] [Ty.u8, option Ty.u8] == none
#guard readAt Ty.bool [] [Ty.u8, Ty.u8] == some Ty.bool
#guard readAt hidden [] [hidden] == some hidden
#guard readAt hidden [option hidden] [Ty.u8] == some hidden
#guard readAt (.run true (option hidden)) [] [Ty.u8, .run false (option hidden)] ==
  some (.run true (option hidden))
#guard readAt (Ty.result hidden Ty.overflow) [] [hidden] == some (Ty.result hidden Ty.overflow)

/-! A supplier that is the operation table is read unchanged. `==` is the
row whose operands may be program types: at two `data::Hidden` operands its
Result type is `Bool`, which names no program type. -/

private def tableAt (p : Program) : L3Params :=
  { l3Fixture with opResult := opRowType (Inventory.ofProgram fixtureParams l3Fixture p) [] }

#guard (tableAt (compareResult false)).readResult "==" [] [hidden, hidden] == some Ty.bool
#guard [false, true].all fun b =>
  (tableAt (compareResult b)).readResult "==" [] [hidden, hidden] ==
    (tableAt (compareResult b)).opResult "==" [] [hidden, hidden]

/-! ## Pair 5: the owner of an FN-6 report

`ReadsOnly` quantifies over every record view. Even a foreign body with
a misplaced call site must leave the caller's judgments alone. -/

private def recursiveData (s : Site) (grows : Bool) : Program :=
  let t := tyN "T"
  let arg := if grows then tyN "Option" [t] else t
  let call := callW (here "grow") s [] [arg]
  let fn := fnDef "grow" dataSign 0 12 [stmt (.ret [.call call]) (signAt 13 41)]
    { generics := [{ name := "T" }], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl fn] }), (rootIface, {}), (rootMain, {})]

private def growthSites (p : Program) (m : ModId) : List Site :=
  (tagged (chapter6Judgments fixtureParams l3Fixture) p m).filterMap fun (_, r) =>
    if r.rule == "FN-6" then some r.site else none

#guard growthSites (recursiveData (signAt 20 40) true) dataMod == [signAt 20 40]
#guard growthSites (recursiveData (signAt 20 40) true) rootMod == []
#guard ScopeView.of closureScope (recursiveData (mainAt 20 40) false) rootMod ==
  ScopeView.of closureScope (recursiveData (mainAt 20 40) true) rootMod
#guard growthSites (recursiveData (mainAt 20 40) false) rootMod == []
#guard growthSites (recursiveData (mainAt 20 40) true) rootMod == []

/-! ## Pair 6: selection and an individual module judgment

The field in `struct Loop { next: Loop; }` belongs to the standard
library module in both programs. Only the bundle's call changes. -/

private def loopField : Site := ⟨BundleSelection.x.interfaceFile, 25, 36⟩

private def libraryLoop (selected : Bool) : Program :=
  let p := BundleSelection.bundle (if selected then
    [BundleSelection.body (callW BundleSelection.target BundleSelection.site)] else [])
  let loop : DeclView :=
    { kind := .struct, name := "Loop", site := ⟨loopField.file, 11, 24⟩,
      fields := [{ name := "next", ty := tyN "Loop", site := loopField }] }
  { p with records := p.records.map fun (f, r) =>
      (f, if f == loopField.file then { r with items := r.items ++ [.decl loop] } else r) }

#guard (libraryLoop true).unitModules == BundleSelection.expected
#guard (libraryLoop false).unitModules == [rootMod]
#guard ScopeView.of closureScope (libraryLoop true) BundleSelection.x ==
  ScopeView.of closureScope (libraryLoop false) BundleSelection.x
#guard layoutSites (libraryLoop true) BundleSelection.x == [loopField]
#guard layoutSites (libraryLoop false) BundleSelection.x == [loopField]

/-! ## Pair 7: an interface const beside a different amount of unrelated input -/

private def importedLimit (extra : Bool) (bad : Bool) : Program :=
  let limit : DeclView :=
    { kind := .constDecl, name := "limit", isPublic := true, constTy := tyP "u64",
      cvalue := [.num 4 "u64"], site := ⟨dataIface, 0, 28⟩ }
  let copy : DeclView :=
    { kind := .constDecl, name := "size", constTy := tyP (if bad then "u8" else "u64"),
      cvalue := [.ident "bound"], site := mainAt 35 59 }
  let useBound := pathAlias "bound" false ["data", "limit"] rootMain 0 34
  let field : DeclView :=
    { kind := .struct, name := "Table", site := mainAt 60 80,
      fields := [{ name := "values", ty := tyN "Array" [tyP "u8", [.const { left := .name "bound" }]],
                   site := mainAt 81 110 }] }
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    ([(dataIface, { items := [.decl limit] }), (rootIface, { items := [] }),
      (rootMain, { items := [useBound, .decl copy, .decl field] })] ++
     (if extra then [(dataSign, { items := [.decl signOfDef] })] else []))

#guard [false, true].all fun bad =>
  let p := importedLimit false bad
  let q := importedLimit true bad
  ScopeView.of closureScope p rootMod == ScopeView.of closureScope q rootMod &&
    p.records.length < q.records.length &&
    callerReports l3Fixture p == callerReports l3Fixture q
#guard callerReports l3Fixture (importedLimit false false) == []
#guard (callerReports l3Fixture (importedLimit false true)).any (·.2.rule == "CONST-2")

end Kernel.Modules.Fixtures
