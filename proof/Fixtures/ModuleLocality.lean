import Fixtures.Modules
import Whitefoot.TypeProof.Sources

/-!
# What a module's verdict reads

`ModuleVerdictReadsOnlyInterfaces` (`Whitefoot/Modules/Statements.lean`)
states that a module's verdict is a function of its own records, the graph
records and the interface records of the modules it reaches. These pairs
show that the hypothesis can be met and is no stronger than needed.

- Pair 1 differs only in another module's implementation record: the
  closure scope's views of the calling module are equal, and so are its
  verdicts, while composition, which does read that record, differs.
- Pair 2 differs in a named module's interface: the views differ, and the
  verdict changes from none to MOD-5.
- Pair 3 changes a foreign recursive call in the records quantified over
  by chapter 6, including a call whose recorded site names the wrong file.
- Pair 4 changes whether a bundle selects the module being judged.
- Pair 5 changes the depth of a field in another module's private type.
- Pair 6 uses one fixed operation supplier mentioning a private type.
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

/-! ## Pair 3: the owner of an FN-6 report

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

private def cycleSites (p : Program) (m : ModId) : List Site :=
  (tagged (chapter6Judgments fixtureParams l3Fixture) p m).filterMap fun (_, r) =>
    if r.rule == "FN-6" then some r.site else none

#guard cycleSites (recursiveData (signAt 20 40) true) dataMod == [signAt 20 40]
#guard cycleSites (recursiveData (signAt 20 40) true) rootMod == []
#guard ScopeView.of closureScope (recursiveData (mainAt 20 40) false) rootMod ==
  ScopeView.of closureScope (recursiveData (mainAt 20 40) true) rootMod
#guard cycleSites (recursiveData (mainAt 20 40) false) rootMod == []
#guard cycleSites (recursiveData (mainAt 20 40) true) rootMod == []

/-! ## Pair 4: selection and an individual module judgment

The field in `struct Loop { next: Loop; }` belongs to the standard
library module in both records. Only the bundle's call changes. -/

private def layoutSites (p : Program) (m : ModId) : List Site :=
  (tagged (chapter6Judgments fixtureParams l3Fixture) p m).filterMap fun (_, r) =>
    if r.rule == "TYPE-2" then some r.site else none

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

/-! ## Pair 5: layout in a selected module

`Start` stores `D0<Start>`. Each generic wrapper stores two nested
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

/-! ## Pair 6: a result that the operation table cannot supply

The raw judgment is quantified over all suppliers. Here the same
supplier gives `imin` the result `data::Hidden` in both programs.
The caller compares the result with itself. -/

private def privateResult : L3Params :=
  { l3Fixture with opResult := fun op xs ys =>
      if op == "imin" then some (.named (.program dataMod "Hidden") [] [])
      else l3Fixture.opResult op xs ys }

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
#guard callerReports privateResult (compareResult false) == callerReports privateResult (compareResult true)

/-! ## Read the same interface const with a different amount of unrelated input -/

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
    p.records.length < q.records.length && declCount p < declCount q &&
    callerReports l3Fixture p == callerReports l3Fixture q
#guard callerReports l3Fixture (importedLimit false false) == []
#guard (callerReports l3Fixture (importedLimit false true)).any (·.2.rule == "CONST-2")

private def project (p : Program) (m : ModId) : Program :=
  let view := ScopeView.of closureScope p m
  let records := view.records ++ view.interfaces.map fun (n, r) => (n.interfaceFile, r)
  withEntries { p with records := records.filterMap fun (f, r) => r.map (f, ·) } []

#eval [false, true].map fun b =>
  let p := compareResult b
  let q := project p rootMod
  let reports := fun r => (callerReports privateResult r).map (fun x => (x.2.rule, x.2.site.start))
  let clear := fun m =>
    let v := (if m == rootMod then q else project p m).typed fixtureParams privateResult
    (tagged (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams privateResult) v m).map (·.2.rule)
  (reports p, reports q, p.unitModules.map clear, L3.externalResults fixtureParams privateResult p,
    (callerReports l3Fixture (importedLimit false b)).map (·.2.rule))

#eval [false, true].map fun b =>
  let x := BundleSelection.x
  let lp := libraryLoop b
  let np := nestedLayout b
  let rp := recursiveData (mainAt 20 40) b
  ((layoutSites lp x).length, (layoutSites (project lp x) x).length,
   (layoutSites np rootMod).length, (layoutSites (project np rootMod) rootMod).length,
   (cycleSites rp rootMod).length, (cycleSites (project rp rootMod) rootMod).length)

end Kernel.Modules.Fixtures
