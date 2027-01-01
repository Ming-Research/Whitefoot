import Fixtures.Chapter6
import Whitefoot.Front
import Whitefoot.Rows
import Whitefoot.TypeProof.SourceFormat

/-! # Source records and the reports behind a module verdict -/

namespace Kernel.Modules.Fixtures.VerdictInputs

open Kernel.Modules

/-- All module reports, before DIAG-4 chooses one. Missing formation
cannot give a clean test result. -/
def reports (pr : Params) (l3 : L3Params) (p : Program) : Option (List (Stage × Rejection)) :=
  let q := p.typed pr l3
  match boundUnit q with
  | .ok u => some (u.modules.flatMap (tagged (chapter5Judgments pr ++ chapter6Judgments pr l3) q))
  | _ => none

def clean (pr : Params) (l3 : L3Params) (p : Program) : Bool :=
  let q := p.typed pr l3
  match boundUnit q, reports pr l3 p with
  | .ok u, some [] => (unitVerdicts pr (selectFor p) (chapter6Judgments pr l3) q u.modules []).isNone
  | _, _ => false

def atUse (pr : Params) (l3 : L3Params) (p : Program) (s : Site) : List String :=
  match reports pr l3 p with
  | none => ["formation failed"]
  | some rs => rs.filterMap fun (stage, r) =>
    if r.site == s then some (if stage == .resolution then r.rule else "unexpected stage") else none

-- PRE-1 fixes both inputs. Varying the toolchain can no longer advertise
-- Ghost as a nominal, add an interface to Box or reserve Fresh as a type.
-- Keep the field, binding and conflict checks below on the actual inventory.
example (pr : Params) (l3 : L3Params) (name : String) :
    pr.prel = Prelude.moduleNames ∧ l3.prelExtra = l3Fixture.prelExtra ∧
    prelClasses pr l3 name = prelClasses fixtureParams l3Fixture name := by
  exact ⟨rfl, rfl, rfl⟩

def fieldProgram (n : String) : Program :=
  bundleProgram rootMain { items := [.decl {
    kind := .struct, name := "Holder", site := mainAt 0 35,
    fields := [{ name := "kept", ty := tyN n, site := mainAt 16 28 }] }] }

/-- Read the elaborated field, including its namedIn requirement from
Inventory.Applies. The declaration it names must have a row in this inventory. -/
def namesField (pr : Params) (n : String) : Bool :=
  let inv := Inventory.ofProgram pr l3Fixture (fieldProgram n)
  (inv.find? (.program rootMod "Holder")).any fun d =>
    d.allFields.any fun f =>
      f.ty == .named (.prelude n) [] [] [] && (f.ty.namedIn.map Prod.fst).contains (.prelude n)

def inInventory (pr : Params) (n : String) : Bool :=
  ((Inventory.ofProgram pr l3Fixture (fieldProgram n)).find? (.prelude n)).isSome

#guard clean fixtureParams l3Fixture (fieldProgram "Bool")
#guard namesField fixtureParams "Bool" && inInventory fixtureParams "Bool"
#guard (atUse fixtureParams l3Fixture (fieldProgram "Ghost") (mainAt 16 28)).contains "TYPE-5"
#guard !namesField fixtureParams "Ghost" && !inInventory fixtureParams "Ghost"

def boxBinding : DeclView := bindingView "B" "Box" [] [] (mainAt 0 18)

def boxProgram : Program := bundleProgram rootMain { items := [.decl boxBinding] }

/-- Exactly the two lookups in L3.BindingTarget, at the binding's own site. -/
def bindingTarget (l3 : L3Params) (p : Program) (d : DeclView) (q : Path) : Bool :=
  let sc := NameScope.of fixtureParams l3 p rootMod rootMain d
  match groupTarget sc none (d.sitesAt 0 0 d.site).argument q with
  | some (.iface r i) => (scopeOf sc r i).isSome
  | _ => false

#guard atUse fixtureParams l3Fixture boxProgram boxBinding.site == ["FN-3"]
#guard !(prelClasses fixtureParams l3Fixture "Box").contains .interface
#guard !bindingTarget l3Fixture boxProgram boxBinding (here "Box")

-- Only constructors and bounds enter independently of module lookup.
#guard l3Fixture.prelExtra.all fun x =>
  x.2.domain == .constructor || x.2.domain == .builtinBound
#guard (preludeConflicts fixtureParams l3Fixture "Fresh" [.nominalType]).isEmpty
#guard !(preludeConflicts fixtureParams l3Fixture "Bool" [.nominalType]).isEmpty

def findsPrelude (name : String) (c : DeclClass) : Bool :=
  let sc := NameScope.of fixtureParams l3Fixture boxProgram rootMod rootMain boxBinding
  match lookup sc { path := here name, domain := c.domain, admits := [c], role := c.text,
                    point := none, site := boxBinding.site } with
  | .ok (.target (.prelude n _) cls) => n == name && cls == c
  | _ => false

#guard findsPrelude "Box" .structCtor && findsPrelude "True" .enumVariant
#guard findsPrelude "Eq" .builtinBound && findsPrelude "Run" .nominalType

-- Keep the enum, alias, const name and declared type fixed. Only the
-- spelling of the initializer changes between Signal::Ready() and Chosen().
def signalItem (viaAlias : Bool) : DeclView :=
  constItem "selected" (tyN "Signal")
    [if viaAlias then .construct (here "Chosen") [] none []
     else .construct (here "Signal") [] (some "Ready") []] (mainAt 50 95)

def signalProgram (viaAlias : Bool) : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootIface, {}), (rootMain, { items := [
      pathAlias "Chosen" true ["Signal", "Ready"] rootMain 0 26,
      .decl { kind := .enum, name := "Signal", variants := ["Ready"], site := mainAt 27 49 },
      .decl (signalItem viaAlias)] })]

def signalScope (l3 : L3Params) (viaAlias : Bool) : NameScope :=
  NameScope.of fixtureParams l3 (signalProgram viaAlias) rootMod rootMain (signalItem viaAlias)

def onlyReady (l3 : L3Params) : Bool :=
  match moduleCandidates (signalScope l3 true) .constructor "Chosen" with
  | [.target (.variant (.decl m "Signal") _ "Ready") .enumVariant] => m == rootMod
  | _ => false

def signalCallee (l3 : L3Params) (viaAlias : Bool) : Option CalleeIs :=
  let sc := signalScope l3 viaAlias
  let cx := TCtx.of sc (Inventory.ofProgram fixtureParams l3 sc.p)
  match sc.d.initializerCalls with
  | [c] => (Id.run ((Kernel.resolveCallee cx none c).run {})).1
  | _ => none

def constructsReady (l3 : L3Params) (viaAlias : Bool) : Bool :=
  match signalCallee l3 viaAlias with
  | some (.construct (.program m "Signal") (some "Ready")) => m == rootMod
  | _ => false

-- No choice of the other judgments can inject a variant into lookup.
-- In particular Chosen stays the source alias, even when changing the
-- effect comparison used for function arguments.
example (sc : NameScope) (l3 : L3Params) (n : String) :
    moduleCandidates { sc with l3 } .constructor n = moduleCandidates sc .constructor n := rfl

def strictRows : L3Params := { l3Fixture with rowSubset := fun a b => a == b }

#guard !(DeclClass.enumVariant.hasVariantOwner "Chosen")
#guard !(DeclClass.enumVariant.hasVariantOwner "Box")
#guard !(DeclClass.enumVariant.hasVariantOwner "Bool")
#guard DeclClass.enumVariant.hasVariantOwner "True"

#guard clean fixtureParams l3Fixture (signalProgram false)
#guard constructsReady l3Fixture false
#guard onlyReady l3Fixture
#guard onlyReady strictRows
#guard [l3Fixture, strictRows].all fun l3 =>
  let sc := signalScope l3 true
  match lookup sc { path := here "Chosen", domain := .constructor, admits := [.structCtor, .enumVariant],
                    role := "construction type name", point := none, site := sc.d.site } with
  | .ok (.target (.variant (.decl m "Signal") _ "Ready") .enumVariant) => m == rootMod
  | _ => false

-- Changing the effect comparison leaves the original reports unchanged.
#guard reports fixtureParams strictRows (signalProgram true) ==
  reports fixtureParams l3Fixture (signalProgram true)

#guard [l3Fixture, strictRows].all fun l3 =>
  (signalScope l3 true).d.initializerCalls.length == 1 && constructsReady l3 true &&
    clean fixtureParams l3 (signalProgram true)

-- Box has one refused struct constructor and no enum variant.
#guard
  let sc := NameScope.of fixtureParams l3Fixture boxProgram rootMod rootMain boxBinding
  match moduleCandidates sc .constructor "Box" with
  | [.target (.prelude "Box" .typeName) .structCtor] => true
  | _ => false

def dataPath : Path := pkgP ["data", "Shape"]
def useSite : Site := mainAt 12 28
def dataBinding : DeclView :=
  { kind := .binding, name := "B", bindsTo := some (dataPath, []), site := mainAt 0 31,
    argumentSites := [((0, 0), { argument := useSite })] }

/-- Only the class and public mark of Shape vary. -/
def cross (pub iface : Bool) : Program :=
  let d : DeclView :=
    { kind := if iface then .interface else .struct, name := "Shape", isPublic := pub,
      site := ⟨dataIface, 0, 24⟩ }
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl d] }), (rootIface, {}),
     (rootMain, { items := [.decl dataBinding], uses := [sigUse rootMain dataPath 12 28] })]

def shapeReports (pub iface : Bool) : List String :=
  atUse fixtureParams l3Fixture (cross pub iface) useSite

#guard shapeReports false false == ["MOD-5"]
#guard shapeReports true false == ["FN-3"]
#guard match reports fixtureParams l3Fixture (cross true false) with
  | some [(.resolution, r)] => r.site == useSite && r.payload ==
      ["condition 1", dataPath.text, "binding interface", "interface", "nominal type"]
  | _ => false
#guard match reports fixtureParams l3Fixture (cross false false) with
  | some [(.resolution, r)] => r.site == useSite && r.rule == "MOD-5" && r.payload.head? == some "Shape"
  | _ => false
#guard !bindingTarget l3Fixture (cross true false) dataBinding dataPath
#guard clean fixtureParams l3Fixture (cross true true)
#guard bindingTarget l3Fixture (cross true true) dataBinding dataPath

/-- A qualified argument of h, with a const or a function of that spelling. -/
def argProgram (fn : Bool) : Program :=
  let q := pkgP ["work"]
  let d := if fn then unitFnAt "work" 40 else constItem "work" (tyP "u8") [.num 0 "u8"] (cat 40 58)
  let formal := unitFnAt "h" 10 [{ name := "p", kind := "fn", fnSig := some unitSigW }]
  let main := { mainCalling [unitCallAt "h" [[.fnArg q 0]] 60] with rawArgSites := [(0, cat 62 64)] }
  bundleProgram constructedFile {
    items := caseAliases (cat 0 1) (cat 1 2) ++ [.decl formal, .decl d, .decl main],
    uses := [useAt constructedFile (.path .callable q) 62 64] }

#guard atUse fixtureParams l3Fixture (argProgram false) (cat 62 64) == ["MOD-5"]
#guard clean fixtureParams l3Fixture (argProgram true)

open Kernel.Modules.Reader (stdDir)

def mvFile : FileId := ([], "verdicts.wf")

def vsite (a b : Nat) : Site := ⟨mvFile, a, b⟩

def judgedClean := clean fixtureParams l3Fixture

def vectorMod : ModId := ⟨stdDir, ["collections", "vector"]⟩

def vectorFile : FileId := (stdDir ++ ["collections", "vector"], "module.wfm")

/-- `public struct Tally { public count: u8; }` and `public fn touch() ->
result: unit pure doc ...;` in `std::collections::vector`'s interface. -/
def vectorInterface : RecordView :=
  { items := [
      .decl { kind := .struct, name := "Tally", isPublic := true, site := ⟨vectorFile, 0, 0⟩,
              fields := [{ name := "count", isPublic := true, ty := tyP "u8", site := ⟨vectorFile, 0, 0⟩ }] },
      .decl { kind := .func, name := "touch", isPublic := true, doc := true, site := ⟨vectorFile, 0, 0⟩,
              header := { results := [{ name := "result", ty := tyP "unit" }], row := [.lit "pure"] } }] }

def tallyPath : Path := stdP ["collections", "vector", "Tally"]
def touchPath : Path := stdP ["collections", "vector", "touch"]

/-- `struct Holder { kept: Q; }`. -/
def holderType (q : Path) : DeclView :=
  { kind := .struct, name := "Holder", site := vsite 0 40,
    fields := [{ name := "kept", ty := [Modules.WTok.name q 0], site := vsite 16 38 }] }

/-- `fn main() -> status: std::process::ExitStatus pure {
std::collections::vector::touch(); return std::process::exit_status(code: 0_u8); }`. -/
def touchMain : DeclView :=
  mainView [stmt (.call (callW touchPath (vsite 90 125))) (vsite 90 126), stdExitWith "0" (vsite 130 175)]
    (vsite 42 88) stdMainSig

/-- The program with `Holder` and `touchMain`, its record listing each path
it writes as a use when `listed` holds, as MOD-5 reads them. -/
def touching (listed : Bool) : Program :=
  bundleProgram mvFile
    { items := [.decl (holderType tallyPath), .decl touchMain],
      uses := if listed then
        [sigUse mvFile tallyPath 16 38, sigUse mvFile (stdP ["process", "ExitStatus"]) 60 85,
         useAt mvFile (.path .callable touchPath) 90 125,
         useAt mvFile (.path .callable (stdP ["process", "exit_status"])) 130 175]
      else [] }
    [(vectorFile, vectorInterface)]

def holderFieldTy (p : Program) : Option Kernel.Ty :=
  ((p.view mvFile).decls.find? (·.name == "Holder")).bind fun d =>
    ((elaborate (NameScope.of fixtureParams l3Fixture p bundleModule mvFile d) d).fields.head?).map (·.ty)

def tallyId : Kernel.DeclId := .program vectorMod "Tally"

def hasTally (p : Program) : Bool :=
  ((Inventory.ofProgram fixtureParams l3Fixture p).find? tallyId).isSome

def inventoryNamesTally (p : Program) : Bool :=
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  (inv.find? (.program bundleModule "Holder")).any fun d =>
    d.allFields.any fun f => (f.ty.namedIn.map Prod.fst).contains tallyId

#guard inventoryNamesTally (touching false)
#guard inventoryNamesTally (touching true)

-- Both records name process and vector. Include just those modules and
-- their dependencies in graph order, even without a separate MOD-5 use.
def holderModules : List ModId :=
  [bundleModule, ⟨stdDir, ["time"]⟩, ⟨stdDir, ["io"]⟩, ⟨stdDir, ["text"]⟩,
   ⟨stdDir, ["fs"]⟩, ⟨stdDir, ["process"]⟩, vectorMod]

-- (a) The source inventory already contains the type of Holder's field.
#guard judgedClean (touching false)
#guard (touching false).unitModules == holderModules
#guard ((touching false).typed fixtureParams l3Fixture).unitModules == holderModules
#guard holderFieldTy (touching false) == some (Kernel.Ty.named tallyId [] [] [])
#guard hasTally (touching false)
#guard hasTally ((touching false).typed fixtureParams l3Fixture)

-- With each written path listed as a use, both programs select the module
-- and the inventory holds `Tally`.
#guard judgedClean (touching true)
#guard (touching true).unitModules == ((touching true).typed fixtureParams l3Fixture).unitModules
#guard (touching true).unitModules.contains vectorMod
#guard hasTally (touching true)

/-- `Holder` beside a `main` that only returns: `Tally` is written in the
field alone, no use listing it. -/
def fieldOnly : Program :=
  bundleProgram mvFile
    { items := [.decl (holderType tallyPath),
                .decl (mainView [stdExitWith "0" (vsite 130 175)] (vsite 42 88) stdMainSig)] }
    [(vectorFile, vectorInterface)]

-- The field alone selects vector before and after typing.
#guard judgedClean fieldOnly
#guard fieldOnly.unitModules == holderModules
#guard (fieldOnly.typed fixtureParams l3Fixture).unitModules == holderModules
#guard holderFieldTy fieldOnly == some (Kernel.Ty.named tallyId [] [] [])
#guard hasTally fieldOnly
#guard inventoryNamesTally fieldOnly

/-- A prefilled call can select a module even when no statement calls it. -/
def prefilled : Program :=
  let main := mainView [stdExitWith "0" (vsite 130 175)] (vsite 42 88) stdMainSig
  bundleProgram mvFile
    { items := [.decl { main with typing := [(bundleModule, { calls := [⟨.func touchPath [] [], vsite 90 125⟩] })] }] }
    [(vectorFile, vectorInterface)]

#guard prefilled.unitModules.contains vectorMod
#guard !((prefilled.typed fixtureParams l3Fixture).unitModules.contains vectorMod)

def missingPath : Path := pkgP ["nothere", "Gone"]

/-- `struct Holder { kept: pkg::nothere::Gone; }` beside a `main` that
returns, `arity` the written type's argument count, the path a use of the
record when `listed` holds. -/
def missingIn (listed : Bool) (arity : Nat := 0) : Program :=
  bundleProgram mvFile
    { items := caseAliases (vsite 0 1) (vsite 1 2) ++
        [.decl { holderType missingPath with
                 fields := [{ name := "kept", ty := [Modules.WTok.name missingPath arity], site := vsite 16 38 }] },
         .decl (mainView [exitWith "0" (vsite 130 161)] (vsite 42 88))],
      uses := if listed then [sigUse mvFile missingPath 16 38] else [] }

def holderScope (p : Program) : Option NameScope :=
  ((p.view mvFile).decls.find? (·.name == "Holder")).map fun d =>
    NameScope.of fixtureParams l3Fixture p bundleModule mvFile d

/-- `ArgumentNamesResolved`'s second clause at root 0, token 0: the field's
written type is the first header root, it names no group, and its lookup
fails as a qualified path. -/
def missingLookup (p : Program) : Bool :=
  match holderScope p with
  | none => false
  | some sc =>
    sc.d.constHeader.length == 1 &&
    (sc.d.constRoots[0]?.map (·.2.1)).any (fun w => match w.head? with
      | some (Modules.WTok.name q _) => q == missingPath
      | _ => false) &&
    (match groupTarget sc none (vsite 16 38) missingPath with | none => true | some _ => false) &&
    (match lookup sc (typeNameUse missingPath none (vsite 16 38)) with | .error .qualified => true | _ => false)

-- (b) A qualified type name that resolves to nothing, written where no use
-- lists it: no judgment reports it, and `ArgumentNamesResolved` fails.
#guard judgedClean (missingIn false)
#guard missingLookup (missingIn false)
-- Listed as a use, MOD-5 alone rejects the path.
#guard atUse fixtureParams l3Fixture (missingIn true) (vsite 16 38) == ["MOD-5"]
-- Written with an argument count the tokens cannot fill, no use listed: no
-- report either, FN-2's check never reaching the lookup.
#guard judgedClean (missingIn false 2)
#guard missingLookup (missingIn false 2)

-- A group lookup may fail even though MOD-5 sees the written path and
-- the spelling is declared in the nominal domain.
def bindingPath : Path := pkgP ["Shape"]

def bindingRecord (q : Path) : DeclView :=
  { kind := .binding, name := "B", bindsTo := some (q, []), site := vsite 20 45 }

def bindingToShape (iface : Bool) (q : Path) : Program :=
  let target : DeclView :=
    if iface then ifaceView "Shape" [] (vsite 0 18)
    else { kind := .struct, name := "Shape", site := vsite 0 18 }
  bundleProgram mvFile
    { items := [.decl target, .decl (bindingRecord q)], uses := if q.single?.isSome then [] else [sigUse mvFile q 32 42] }

def bindingResolves (iface : Bool) : Bool :=
  let p := bindingToShape iface bindingPath
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule mvFile (bindingRecord bindingPath)
  match groupTarget sc none (sc.d.sitesAt 0 0 sc.d.site).argument bindingPath with
  | some (.iface r i) => (scopeOf sc r i).isSome
  | _ => false

#guard judgedClean (bindingToShape true bindingPath) && bindingResolves true
#guard !bindingResolves false
#guard atUse fixtureParams l3Fixture (bindingToShape false bindingPath) (vsite 20 45) == ["FN-3"]
#guard atUse fixtureParams l3Fixture (bindingToShape false (here "Shape")) (vsite 20 45) == ["FN-3"]

-- The record view can carry an extra constructor after a complete
-- initializer. CONST-2 takes the first value but initializerCalls lists both
-- the constructor tokens in it and any in the tail.
def extraConstructor : DeclView :=
  constItem "x" (tyP "u8") [.num 0 "u8", .construct missingPath [] none []] (vsite 0 42)

def extraProgram : Program :=
  bundleProgram mvFile { items := [.decl extraConstructor] }

#guard judgedClean extraProgram
#guard
  let sc := NameScope.of fixtureParams l3Fixture extraProgram bundleModule mvFile extraConstructor
  let cx := TCtx.of sc (Inventory.ofProgram fixtureParams l3Fixture extraProgram)
  match sc.d.initializerCalls with
  | [c] => (Id.run ((Kernel.resolveCallee cx none c).run {})).1.isNone
  | _ => false

/-! ## Independent source conditions -/

def unfilled (p : Program) : Bool := p.untyped.records == p.records

def pathsListed (p : Program) : Bool :=
  let r := p.view mvFile
  r.decls.all (Kernel.L3.SourceRecord.paths mvFile r)

def shaped (p : Program) : Bool := (p.view mvFile).decls.all Kernel.L3.SourceRecord.shape

#guard unfilled (touching true) && !unfilled prefilled
#guard !unfilled ((touching true).typed fixtureParams l3Fixture)
#guard pathsListed (touching true) && !pathsListed (touching false) && !pathsListed fieldOnly
#guard !pathsListed (missingIn false) && pathsListed (missingIn true)
#guard unfilled (missingIn true) && shaped (missingIn true) && !shaped (missingIn true 2)
#guard pathsListed (bindingToShape false bindingPath) && shaped (bindingToShape false bindingPath)
#guard !shaped extraProgram

def checkErasure (p : Program) : Bool :=
  let q := p.typed fixtureParams l3Fixture
  q.untyped.records == p.records &&
    (chapter6Judgments fixtureParams l3Fixture).all fun j =>
      q.unitModules.all fun m => j.judge q m == j.judge p m

#guard checkErasure (touching true)
#guard chapter6Probes.all fun pr => pr.program.all checkErasure

def contaminated (d : DeclView) (us : List Use := []) : Program :=
  bundleProgram mvFile { items := [.decl d], uses := us }

#guard !unfilled (contaminated { touchMain with typing := [(bundleModule, { types := [[]] })] })
#guard !unfilled (contaminated { touchMain with typing := [(bundleModule, { written := [([], useSite)] })] })
#guard !unfilled (contaminated touchMain [useAt mvFile (.field (.decl rootMod "S") none "x") 2 3])

def typeUse : Use := sigUse mvFile missingPath 16 38
def fnUse : Use := useAt mvFile (.path .callable touchPath) 90 125

-- Splitting the written uses across the two items must preserve the
-- original record, including the order within the function's uses.
#guard Kernel.L3.SourceRecord.assemble [] == ({} : RecordView)
#guard
  let field := sigUse mvFile tallyPath 16 38
  let result := sigUse mvFile (stdP ["process", "ExitStatus"]) 60 85
  let exitCall := useAt mvFile (.path .callable (stdP ["process", "exit_status"])) 130 175
  Kernel.L3.SourceRecord.assemble
    [(.decl (holderType tallyPath), [field]), (.decl touchMain, [result, fnUse, exitCall])] ==
      (touching true).view mvFile

def missingType : TyW := [.name missingPath 0]
def nestedActual : TyW := [.fnArg touchPath 1, .name missingPath 0]

def covers (d : DeclView) (us : List Use) : Bool :=
  Kernel.L3.SourceRecord.paths mvFile { items := [.decl d], uses := us } d

#guard !covers (holderType missingPath) [useAt mvFile (.path .callable missingPath) 16 38]
#guard !covers (holderType missingPath) [sigUse rootMain missingPath 16 38]
#guard covers (holderType missingPath) [typeUse]

def actualBinding (args : List TyW) : DeclView :=
  { boxBinding with entries := [{ member := "f", fn := touchPath, targs := args, site := useSite }] }

#guard covers (actualBinding [missingType]) [fnUse, typeUse]
#guard !covers (actualBinding [missingType]) [fnUse] && !covers (actualBinding []) [typeUse]
#guard !covers (bindingRecord missingPath) [] && covers (bindingRecord missingPath) [typeUse]
#guard !covers (holderType missingPath) []

def signatureWith (w : TyW) : FnSigW :=
  { unitSigW with params := [{ name := "p", ty := w }] }

def signaturesWith (w : TyW) : List DeclView :=
  [ifaceView "I" [{ name := "f", sig := signatureWith w, site := useSite }] useSite,
   fnView "f" { generics := [{ name := "h", kind := "fn", fnSig := some (signatureWith w) }] } [] useSite]

#guard (signaturesWith missingType).all fun d => covers d [typeUse] && !covers d []

def withStatement (k : StmtKind) : DeclView := mainView [stmt k useSite] useSite

#guard !covers (withStatement (.call (callW touchPath useSite))) []
#guard covers (withStatement (.call (callW touchPath useSite))) [fnUse]
#guard !covers (withStatement (.letDestr missingPath [] [] false (place "x" useSite) false)) []

def ctor (xs : List TyW) : CVTok := .construct missingPath xs none ["x"]
def constant (ts : List CVTok) : DeclView := constItem "x" missingType ts useSite
def nested : DeclView := constItem "x" (tyP "u8") [ctor [nestedActual], .unitLit] useSite

#guard covers nested [typeUse, fnUse] && !covers nested [typeUse] && !covers nested [fnUse]
#guard !covers (constItem "x" (tyP "u8") [ctor [], .unitLit] useSite) []

open Kernel.L3.SourceRecord

-- These two sets of argument streams have identical concatenations.
def splitBad : List TyW := [[.name missingPath 1], [.prim "u8", .prim "unit"]]
def splitGood : List TyW := [[.name missingPath 1, .prim "u8"], [.prim "unit"]]

#guard splitBad.flatten == splitGood.flatten && !items splitBad && items splitGood
#guard !shape (actualBinding splitBad) && shape (actualBinding splitGood)
#guard !shape { boxBinding with bindsTo := some (missingPath, splitBad) }
#guard !shape (withStatement (.call (callW touchPath useSite [] splitBad)))
#guard !shape (withStatement (.letDestr missingPath splitBad [] false (place "x" useSite) false))
#guard !shape (constant [ctor splitBad, .unitLit]) && shape nested
#guard shape (constant [.list 2, .unitLit, ctor [], .ident "other"])
#guard !shape (constant [.list 0]) && !shape (constant [.list 2, .unitLit])
#guard !shape (constant [ctor []]) && !shape (constant [.unitLit, ctor [], .unitLit])
#guard !shape (constant []) && shape (constant [.unitLit])
#guard !typeTokens [.prim "bogus"] && !typeTokens nestedActual && arguments 1 nestedActual
#guard !typeTokens [.const { left := .num 1 }] && typeTokens (tyN "S" [[.const { left := .num 1 }]])
#guard !typeTokens [.run, .prim "u8"] && !arguments 1 [.name missingPath 1, .run, .prim "u8"]
#guard parameter { name := "p", kind := "&", ty := [.run, .prim "u8"] }
#guard !parameter { name := "p", ty := [.run, .prim "u8"] }
#guard (signaturesWith nestedActual).all fun d => !shape d

-- A literal suffix occupies a narrower position than a type. Check
-- coverage separately, even on a hand-built arm with a qualified suffix.
def matchLiteral (suffix : TyW) : DeclView :=
  withStatement (.matchS (.atom (rd "x" useSite))
    [{ head := .lit "0" suffix, inner := 0, site := useSite }])

#guard !covers (matchLiteral missingType) [] && covers (matchLiteral missingType) [typeUse]
#guard !shape (matchLiteral missingType) && shape (matchLiteral (tyN "T"))
#guard !shape (matchLiteral (tyN "T" [tyP "u8"])) && shape (matchLiteral (tyP "u8"))
#guard !shape (withStatement (.give (.atom (.lit "0" missingType useSite))))
#guard shape (withStatement (.ret [.atom (lit "unit" "" useSite), .atom (lit "'a'" "u8" useSite)]))
#guard !shape (withStatement (.give (.atom (.lit "2" (tyN "T") useSite))))
#guard !shape (constant [.num 0 "bogus"]) && shape (constant [.num 0 "u64"])
#guard !shape (constant [.float "1.0" "u8"]) && shape (constant [.float "1.0" "f32"])

-- Bare arguments attach to the type name in a pack_use. An ordinary
-- function writes its arguments after the separator.
def bareCall (q : Path) : DeclView :=
  withStatement (.call { callee := q, bare := [tyP "u8"], site := useSite })

#guard !shape (bareCall touchPath) && shape (bareCall missingPath)
#guard shape (withStatement (.call (callW touchPath useSite [] [tyP "u8"])))
#guard !shape (withStatement (.call (callW touchPath useSite (member := some "f"))))
#guard shape (withStatement (.call (callW missingPath useSite (member := some "f"))))

/-! ## Binding arguments are expanded in their own scope -/

def boxedBinding (generic : Bool) : Program :=
  let i := ifaceView "I" [] (vsite 0 17) [{ name := "A" }]
  let b := bindingView "B" "I" [if generic then tyN "T" else tyP "u8"] [] (vsite 18 39)
  let b := if generic then { b with header := { generics := [{ name := "T" }] } } else b
  let holder : DeclView :=
    { kind := .struct, name := "Holder", site := vsite 40 76,
      fields := [{ name := "kept", ty := tyN "Box" [tyN "B"], site := vsite 56 70 }] }
  bundleProgram mvFile { items := [.decl i, .decl b, .decl holder] }

-- Module checks pass in both cases. The handwritten header introduces
-- a parameter that the receiving field's declaration cannot name.
def boxField (p : Program) (elem : Kernel.Ty) : Bool :=
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  (inv.find? (.program bundleModule "Holder")).any fun d =>
    d.tparams.isEmpty && d.allFields.any fun f =>
      f.ty == .named (.prelude "Box") [elem] [] [] && f.ty.paramsIn == elem.paramsIn

#guard [true, false].all fun g =>
  let p := boxedBinding g
  unfilled p && pathsListed p && judgedClean p
#guard boxField (boxedBinding true) (.param 0)
#guard boxField (boxedBinding false) (.int 8 false)
#guard !shaped (boxedBinding true)
#guard shaped (boxedBinding false)
#guard !shape { constant [.unitLit] with header := { generics := [{ name := "T" }] } }
#guard [DeclKind.func, .struct, .enum, .interface].all fun k =>
  shape { kind := k, name := "D", header := { generics := [{ name := "T" }] }, site := useSite }

/-! ## Single names and operators at their written positions -/

def constArg (c : ConstW) : Bool := arguments 1 [.const c]

#guard constArg { left := .name "unknown_1", op := some ("+", "wrap", .num 1) }
#guard constArg { left := .num 1, op := some ("/", "checked", .name "other") }
#guard !constArg { left := .num 0, op := some ("+", "nearest", .num 1) }
#guard !constArg { left := .num 0, op := some ("/", "wrap", .num 1) }
#guard !constArg { left := .num 0, op := some ("+wrap", "", .num 1) }
#guard !constArg { left := .name "pkg::x" }
#guard !constArg { left := .num 0, op := some ("+", "", .name "const") }
#guard shape (constant [.ident "unknown_1"])
#guard !shape (constant [.ident "pkg::x"])
#guard !shape (constant [.ident "if"])
#guard !shape (constant [.ident "x "])
#guard !shape (constant [.construct missingPath [] none ["pkg::x"], .unitLit])
#guard !shape (constant [.construct missingPath [] (some "A::B") []])
#guard !typeTokens (tyN "A::B") && !typeTokens [.name (pkgP ["if", "T"]) 0]
#guard !arguments 1 [.fnArg (here "pkg::work") 0] && arguments 1 [.fnArg (here "fadd.strict") 0]

def destructure (args : List TyW) : DeclView :=
  withStatement (.letDestr missingPath args [] false (place "x" useSite) false)

#guard shape (destructure []) && covers (destructure []) [typeUse]
#guard !shape (destructure [tyP "u8"])

/-! ## GRAM-2 generic parameters, before lookup -/

def genericShape (g : Generic) : Bool :=
  shape { kind := .struct, name := "D", site := useSite, header := { generics := [g] } }

#guard genericShape { name := "T", bound := some "Unknown" }
#guard genericShape { name := "T", bound := some "copy" }
#guard genericShape { name := "T", bound := some "drop" }
#guard !genericShape { name := "T::U" }
#guard !genericShape { name := "t" }
#guard !genericShape { name := "T", bound := some "pkg::Bound" }
#guard !genericShape { name := "T", bound := some "unknown" }
#guard !genericShape { name := "G", kind := "interface", binders := ["T"] }
#guard genericShape { name := "G", kind := "interface", group := some (here "G"), binders := ["T"] }
#guard genericShape { name := "Gone", kind := "interface", group := some missingPath, binders := ["T", "n"] }
#guard !genericShape { name := "G", kind := "interface", group := some (here "g") }
#guard !genericShape { name := "G", kind := "interface", group := some (here "G"), binders := ["T::U"] }
-- FN-3 judges concrete arguments after the GRAM-2 check.
#guard genericShape { name := "G", kind := "interface", group := some (here "G"), binders := ["u8", "1"] }
#guard genericShape { name := "n", kind := "const", ty := tyN "Unknown" }
#guard !genericShape { name := "N", kind := "const", ty := tyP "u8" }
#guard !genericShape { name := "n", kind := "const", ty := tyP "u8", bound := some "copy" }
#guard genericShape { name := "f", kind := "fn", fnSig := some unitSigW }
#guard !genericShape { name := "F", kind := "fn", fnSig := some unitSigW }
#guard !genericShape { name := "f", kind := "fn" }
#guard !genericShape { name := "f", kind := "fn", fnSig := some {} }
#guard !genericShape { name := "T", group := some (here "G") }
#guard !genericShape { name := "T", kind := "other" }

/-! ## The two resolution conclusions of the module judgment -/

def sourceRecords (p : Program) : Bool :=
  unfilled p && p.records.all fun (f, r) =>
    r.aliases.all aliasClass && r.decls.all fun d => paths f r d && shape d && kindShape d

-- The alias names the parent. The binding also selects its child, whose
-- interface view can be present even when the host lists no file for it.
def childName : Path := ⟨.ident "lib", ["vector", "Shape"]⟩

def childBinding (onDisk : Bool) : Program :=
  let parent := stdDir ++ ["collections"]
  let child : RecordView := { items := [.decl {
    kind := .interface, name := "Shape", isPublic := true, site := ⟨vectorFile, 0, 20⟩ }] }
  let r : RecordView := {
    items := [.aliasItem { name := "lib", upper := false, path := stdP ["collections"], site := vsite 0 16 },
              .decl (bindingRecord childName)]
    uses := [sigUse mvFile childName 32 42] }
  let files := [(stdDir, "modules.wfg"), (parent, "module.wfm")] ++ (if onDisk then [vectorFile] else [])
  { host := { dirs := [stdDir, parent, vectorMod.dir], files }
    stdRoot := stdDir, main := .bundle [mvFile]
    graphs := [(stdDir, { rows := [row ["collections"] [], row ["collections", "vector"] []] })]
    records := [(mvFile, r), (vectorFile, child)] }

def childTarget (p : Program) : Bool :=
  let d := bindingRecord childName
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule mvFile d
  match groupTarget sc none (d.sitesAt 0 0 d.site).argument childName with
  | some (.iface r i) => (scopeOf sc r i).isSome
  | _ => false

#guard sourceRecords (childBinding true) && interfaceRecorded (childBinding true) vectorMod &&
  judgedClean (childBinding true) && childTarget (childBinding true)
#guard
  let p := childBinding false
  (bundleSeeds p [mvFile]).contains vectorMod.path && (p.recordsOf vectorMod).isEmpty &&
    (moduleReports fixtureParams l3Fixture p bundleModule).isEmpty &&
    match groupTarget (NameScope.of fixtureParams l3Fixture p bundleModule mvFile (bindingRecord childName))
        none (vsite 20 45) childName with
    | some (.iface (.decl n name) _) => n == vectorMod && name == "Shape"
    | _ => false
#guard !childTarget (childBinding false)
#guard match boundUnit (childBinding false) with
  | .input why => why == s!"module {vectorMod.text} has no module.wfm"
  | _ => false
#guard sourceRecords (childBinding false) && !judgedClean (childBinding false) &&
  !interfaceRecorded (childBinding false) vectorMod

-- A hand-built const name can coincide with the key of an imported
-- value. Check the constructor in its initializer even in that case.
def variantConst (name : String) : DeclView :=
  constItem name (tyP "u8") [.construct (here "Chosen") [] none []] (mainAt 74 102)

def importedKey : String := (DeclRef.decl dataMod "k").text

def variantProgram (name : String) : Program :=
  let k := constItem "k" (tyP "u8") [.num 0 "u8"] ⟨dataIface, 0, 20⟩
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl { k with isPublic := true }] }), (rootIface, {}),
     (rootMain, { items := [pathAlias "seed" false ["data", "k"] rootMain 0 12,
       pathAlias "Chosen" true ["Signal", "Ready"] rootMain 12 32,
       .decl { kind := .enum, name := "Signal", variants := ["Ready"], site := mainAt 32 50 },
       .decl (constItem "other" (tyP "u8") [.ident "seed"] (mainAt 50 73)),
       .decl (variantConst name)] })]

#guard match reports fixtureParams l3Fixture (variantProgram "local") with
  | some [(.semantic, r)] => r.rule == "CONST-2"
  | _ => false
#guard
  let p := variantProgram importedKey
  let sc := NameScope.of fixtureParams l3Fixture p rootMod rootMain (variantConst importedKey)
  let cx := TCtx.of sc (Inventory.ofProgram fixtureParams l3Fixture p)
  match sc.d.initializerCalls with
  | [c] =>
    match (Id.run ((Kernel.resolveCallee cx none c).run {})).1 with
    | some (.construct (.program m "Signal") (some "Ready")) => m == rootMod
    | _ => false
  | _ => false
#guard
  let p := variantProgram importedKey
  let cp := constProgramOf fixtureParams l3Fixture p (Inventory.ofProgram fixtureParams l3Fixture p) rootMod []
  cp.visible.any (·.1 == importedKey) && cp.items.any (·.name == importedKey)
#guard sourceRecords (variantProgram "local") && !constName importedKey
#guard !sourceRecords (variantProgram importedKey) && judgedClean (variantProgram importedKey)

-- Equal constructor tokens can have different argument sites. Both list
-- elements and both field values must reach the per-occurrence check.
def repeatedItem : DeclView :=
  let value : List CVTok :=
    [.construct (here "Holder") [] none ["kept"], .construct (here "Leaf") [] none []]
  let d := constItem "pairs" (tyN "Array" [tyN "Holder", [.const { left := .num 2 }]])
    (.list 2 :: (value ++ value)) (vsite 64 155)
  { d with argumentSites := [((1,0), { argument := vsite 92 98 }), ((2,0), { argument := vsite 105 109 }),
      ((3,0), { argument := vsite 118 124 }), ((4,0), { argument := vsite 131 135 })] }

def repeatedProgram : Program :=
  bundleProgram mvFile { items := [.decl (holderType (here "Leaf")),
    .decl { kind := .struct, name := "Leaf", site := vsite 42 60 }, .decl repeatedItem] }

#guard sourceRecords repeatedProgram && judgedClean repeatedProgram
#guard
  let sc := NameScope.of fixtureParams l3Fixture repeatedProgram bundleModule mvFile repeatedItem
  let cx := TCtx.of sc (Inventory.ofProgram fixtureParams l3Fixture repeatedProgram)
  let calls := sc.d.initializerCalls
  calls.map (·.site) == [vsite 92 98, vsite 105 109, vsite 118 124, vsite 131 135] &&
    calls.all fun c =>
      match (Id.run ((Kernel.resolveCallee cx none c).run {})).1 with
      | some (.construct (.program m name) none) => m == bundleModule && c.callee == here name
      | _ => false

-- Bool is the nominal. True is a constructor of that nominal.
#guard prelClasses fixtureParams l3Fixture "Bool" == [.nominalType]
#guard
  let sc := NameScope.of fixtureParams strictRows boxProgram rootMod rootMain boxBinding
  let cx := TCtx.of sc (Inventory.ofProgram fixtureParams strictRows boxProgram)
  match (Id.run ((Kernel.resolveCallee cx none (callW (here "True") useSite)).run {})).1 with
  | some (.construct (.prelude "Bool") (some "True")) => true
  | _ => false

-- Here Chosen aliases a package enum whose path also names a host
-- row. Keep CONST-2's evaluation separate from callee resolution.
def instantItem : DeclView :=
  let args : List TyW := [[.const { left := .num 1 }]]
  constItem "stamp" (tyN "Chosen" args)
    [.construct (here "Chosen") args none ["ticks"], .num 0 "u64"] (mainAt 28 75)

def instantProgram : Program :=
  let file : FileId := (["time"], "module.wfm")
  let instant : DeclView :=
    { kind := .enum, name := "Instant", variants := ["Start"], isPublic := true, site := ⟨file, 0, 40⟩,
      header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] } }
  moduleProgram [[], ["time"]] [rootMain, rootIface, graphFile, file]
    { rows := [row ["time"] [], row [] [pkgP ["time"]]] }
    [(file, { items := [.decl instant] }), (rootIface, {}),
     (rootMain, { items := [pathAlias "Chosen" true ["time", "Instant"] rootMain 0 27, .decl instantItem] })]

#guard sourceRecords instantProgram &&
  instantProgram.unitModules.all (interfaceRecorded instantProgram)
#guard
  let sc := NameScope.of fixtureParams strictRows instantProgram rootMod rootMain instantItem
  (moduleCandidates sc .constructor "Chosen").isEmpty
#guard
  let inv := Inventory.ofProgram fixtureParams strictRows instantProgram
  let cp := constProgramOf fixtureParams strictRows instantProgram inv rootMod []
  -- The declared type belongs to the package. An enum name alone
  -- selects no constructor, so its complete item cannot yield a value.
  (cp.items.any fun i => i.name == "stamp" &&
    match i.ty, i.value with
    | .named (.program m "Instant") _ _ _, .unresolved ["ticks"] [.num 0 _] =>
      m == ⟨[], ["time"]⟩
    | _, _ => false) &&
  !(judgeConst2 inv cp).accepts && !(evalConsts inv cp.visible cp.items).any (·.1 == "stamp")
#guard
  let sc := NameScope.of fixtureParams strictRows instantProgram rootMod rootMain instantItem
  let cx := TCtx.of sc (Inventory.ofProgram fixtureParams strictRows instantProgram)
  match sc.d.initializerCalls with
  | [c] => (Id.run ((Kernel.resolveCallee cx none c).run {})).1.isNone
  | _ => false
#guard match reports fixtureParams l3Fixture instantProgram with
  | some [(.resolution, r), (.semantic, v)] =>
    r.rule == "TYPE-6" && v.rule == "CONST-2" && v.site == instantItem.site
  | _ => false
#guard
  let q := instantProgram.typed fixtureParams l3Fixture
  (unitVerdicts fixtureParams (selectFor instantProgram) (chapter6Judgments fixtureParams l3Fixture)
    q q.unitModules []).any fun r => r.rule == "TYPE-6"
#guard instantProgram.unitModules.contains rootMod &&
  instantProgram.unitModules.all fun m =>
    (moduleReports fixtureParams strictRows instantProgram m ==
      moduleReports fixtureParams l3Fixture instantProgram m) &&
    (type6Inventory fixtureParams strictRows instantProgram m).isEmpty
#guard !clean fixtureParams strictRows instantProgram
#guard reports fixtureParams strictRows instantProgram == reports fixtureParams l3Fixture instantProgram

-- TYPE-6 selects the package enum through its alias when a variant is given.
#guard
  let sc := NameScope.of fixtureParams l3Fixture instantProgram rootMod rootMain instantItem
  match typeCallee sc none (here "Chosen") (some "Start") instantItem.site with
  | .ok (some (.construct (.program m "Instant") (some "Start"))) => m == ⟨[], ["time"]⟩
  | _ => false

namespace InventoryBoundaries

-- MOD-7 and TYPE-6 keep two declarations written in different records
-- of one module, even when their nominal names coincide.
private def redeclaration (name : String) : Program :=
  moduleProgram [[]] [graphFile, rootIface, rootMain] { rows := [row [] []] }
    [(rootIface, { items := [.decl { kind := .struct, name := "Shape", site := ⟨rootIface, 0, 15⟩ }] }),
     (rootMain, { items := [.decl { kind := .enum, name, variants := ["Point"], site := mainAt 0 20 }] })]

private def conflicts (p : Program) :=
  ((moduleReports fixtureParams l3Fixture p rootMod).filter (·.1 == .inventory)).map
    fun x => (x.2.rule, x.2.site, x.2.payload.head?)

#guard conflicts (redeclaration "Shape") == [("TYPE-6", mainAt 0 20, some "condition 4")]
#guard (conflicts (redeclaration "Other")).isEmpty

-- TYPE-6 condition 5 sees a later const from inside a paired body.
-- A value can still take the spelling of the function itself.
private def bodyName (name : String) : Program :=
  let s := mainAt 30 43
  let body := [stmt (.letE name (.atom (lit "1" "u8" s))) s,
    retAtom (lit "0" "u8" (mainAt 51 55)) (mainAt 44 56)]
  let sig : DeclView :=
    { kind := .func, name := "run", header := u8Sig, doc := true, site := ⟨rootIface, 0, 44⟩ }
  moduleProgram [[]] [graphFile, rootIface, rootMain] { rows := [row [] []] }
    [(rootIface, { items := [.decl sig] }),
     (rootMain, { items := [.decl (fnDef "run" rootMain 0 29 body),
                            .decl (constItem "limit" (tyP "u8") [.num 0 "u8"] (mainAt 60 82))] })]

#guard conflicts (bodyName "limit") == [("TYPE-6", mainAt 30 43, some "condition 5")]
#guard (conflicts (bodyName "run")).isEmpty

-- MOD-11 distinguishes the host directory "a, b" from its sibling's
-- subdirectory a/b. MOD-15 must compare the resolved parameter types.
private def own : ModId := ⟨["a, b"], []⟩
private def other : ModId := ⟨["a", "b"], []⟩
private def impl : FileId := (own.pkg, "run.wf")
private def foreignType : Path := ⟨.ident "lib", ["T"]⟩

private def signaturePair (q : Path) : Program :=
  let g : GraphRecord :=
    { bindings := [{ name := "lib", location := "../a/b", site := default }],
      rows := [row [] [⟨.ident "lib", []⟩]] }
  let host : Modules.Host :=
    { dirs := [[], own.pkg, ["a"], other.pkg],
      files := [(own.pkg, "modules.wfg"), (other.pkg, "modules.wfg"),
                own.interfaceFile, other.interfaceFile, impl] }
  let shape (m : ModId) : ItemView :=
    .decl { kind := .struct, name := "T", isPublic := true, site := ⟨m.interfaceFile, 0, 18⟩ }
  let header (t : Path) : Sig := { u8Sig with params := [{ name := "x", ty := [.name t 0] }] }
  let decl : DeclView :=
    { kind := .func, name := "run", doc := true, header := header (here "T"), site := ⟨own.interfaceFile, 20, 70⟩ }
  let body := [retAtom (lit "0" "u8" ⟨impl, 50, 54⟩) ⟨impl, 43, 55⟩]
  let defn : RecordView :=
    { items := [.decl (fnDef "run" impl 0 40 body (header q))], uses := [sigUse impl q 10 16] }
  { main := .graph own.pkg, stdRoot := stdDir, host,
    graphs := [(own.pkg, g), (other.pkg, { rows := [row [] []] })],
    records := [(own.interfaceFile, { items := [shape own, .decl decl] }),
                (other.interfaceFile, { items := [shape other] }),
                (impl, defn)] }

#guard
  let p := signaturePair foreignType
  p.unitModules == [own, other] &&
    match resolvePath fixtureParams p own impl .typeName foreignType with
    | some (.decl (.decl m "T") _) => m == other
    | _ => false
#guard (mod15 fixtureParams (signaturePair (pkgP ["T"])) own).isEmpty
#guard
  match mod15 fixtureParams (signaturePair foreignType) own with
  | [r] => r.rule == "MOD-15" && r.site == ⟨impl, 0, 40⟩ && r.payload == ["parameter 1"]
  | _ => false

-- FN-1 puts repeatable there too [REP-1].
#guard [false, true].all fun declares =>
  let sig (b : Bool) := normalize (fun q => q.text) { ({} : Sig) with row := [.lit "pure"], repeatable := b }
  firstDifference (sig declares) (sig declares) == none &&
    firstDifference (sig declares) (sig (!declares)) == some "repeatable"

-- WAIT-1 and FN-1 put waits in the callable boundary independently of
-- the effect row. MOD-15 requires the definition to repeat it.
private def waitingProgram (declares defines : Bool) : Program :=
  let sig : DeclView :=
    { kind := .func, name := "run", header := { u8Sig with waits := declares },
      doc := true, site := ⟨rootIface, 0, 44⟩ }
  let body := [retAtom (lit "0" "u8" (mainAt 50 54)) (mainAt 43 55)]
  let defn := fnDef "run" rootMain 0 40 body { u8Sig with waits := defines }
  moduleProgram [[]] [graphFile, rootIface, rootMain] { rows := [row [] []] }
    [(rootIface, { items := [.decl sig] }), (rootMain, { items := [.decl defn] })]

private def waitingPair (declares defines : Bool) :=
  (mod15 fixtureParams (waitingProgram declares defines) rootMod).map fun r => (r.rule, r.site)

#guard waitingPair false false == [] && waitingPair true true == []
#guard waitingPair false true == [("MOD-15", mainAt 0 40)]
#guard waitingPair true false == [("MOD-15", mainAt 0 40)]
#guard [false, true].all fun declares =>
  clean fixtureParams l3Fixture (waitingProgram declares declares) &&
    match reports fixtureParams l3Fixture (waitingProgram declares (!declares)) with
    | some [(.interfaceCorrespondence, r)] =>
      r.rule == "MOD-15" && r.site == mainAt 0 40 && r.payload == ["waits"]
    | _ => false

end InventoryBoundaries

/-- GRAM-2 takes a full targ at a group introduction. A binder of the view
holds a single name or literal, so the complete spelling of another argument
is no binder. The view keeps such an argument in `others`, with its position.
Keep a failed derivation distinct from a failed format check. -/
private def groupArgumentSpelling (src : String) : Option (String × Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf src) | none
  let arg ← tree.own.find? (·.prod == "targ")
  let s := String.join (arg.tokens.map (·.text))
  return (s, genericShape { name := "G", kind := "interface", group := some (here "G"), binders := [s] })

#guard groupArgumentSpelling "struct D<interface G<T>> {}\n" == some ("T", true)
#guard groupArgumentSpelling "struct D<interface G<u8>> {}\n" == some ("u8", true)
#guard groupArgumentSpelling "struct D<interface G<T<u8>>> {}\n" == some ("T<u8>", false)
#guard groupArgumentSpelling "struct D<interface G<pkg::T>> {}\n" == some ("pkg::T", false)

namespace InventoryInputs

-- MOD-3 counts run once. TYPE-6 still checks both let bindings in its body.
private def paired (second : String) : Program :=
  let bind (s : Site) (x : String) := stmt (.letE x (.atom (lit "1" "u8" s))) s
  let body := [bind (mainAt 30 43) "x", bind (mainAt 44 57) second,
    retAtom (lit "0" "u8" (mainAt 65 69)) (mainAt 58 70)]
  let sig : DeclView :=
    { kind := .func, name := "run", doc := true, header := u8Sig, site := ⟨rootIface, 0, 44⟩ }
  moduleProgram [[]] [graphFile, rootIface, rootMain] { rows := [row [] []] }
    [(rootIface, { items := [.decl sig] }),
     (rootMain, { items := [.decl (fnDef "run" rootMain 0 29 body)] })]

#guard sourceRecords (paired "x") && (inventory (paired "x") rootMod).length == 1
#guard clean fixtureParams l3Fixture (paired "y")
#guard
  let p := paired "x"
  let ds := (inventory p rootMod).map Prod.snd
  let faults := (p.view rootMain).decls.flatMap (recordLocalFaults fixtureParams l3Fixture ds)
  faults.map (fun r => (r.rule, r.site, r.payload.head?)) ==
    [("TYPE-6", mainAt 44 57, some "condition 4")]
#guard
  (reports fixtureParams l3Fixture (paired "x")).map (fun rs =>
    rs.map fun (stage, r) => (stage, r.rule, r.site, r.payload.head?)) ==
    some [(.inventory, "TYPE-6", mainAt 44 57, some "condition 4")]

private def nominal (f : FileId) (name : String) : RecordView :=
  { items := [.decl { kind := .struct, name, site := ⟨f, 0, 11⟩ }] }

-- A hand-built declaration name can contain a path separator.
private def twoNames (name : String) : Program :=
  moduleProgram [[], ["data"]] [graphFile, rootIface, dataIface]
    { rows := [row ["data"] [], row [] []] }
    [(rootIface, nominal rootIface name), (dataIface, nominal dataIface "T")]

private def ids (p : Program) : List DeclId :=
  (Inventory.ofProgram fixtureParams l3Fixture p).decls.map Prod.fst

private def checked (p : Program) : Bool :=
  sourceRecords p && p.unitModules.all (interfaceRecorded p) && clean fixtureParams l3Fixture p

private def readsBack (p : Program) (id : DeclId) : Bool :=
  let t := Kernel.Ty.named id [] [] []
  let r := t.toTyRef 0
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  Kernel.readWhole (Kernel.Ty.ofTyRef inv 0 (r.length + 1) r) == some t

#guard checked (twoNames "T") && readsBack (twoNames "T") (.program rootMod "T")
-- GRAM-2's TYPEID has no separator, so that name is no source record. The
-- chapters still judge the program and its identities read back apart.
#guard
  let p := twoNames "data::T"
  !sourceRecords p && p.unitModules.all (interfaceRecorded p) && clean fixtureParams l3Fixture p &&
    readsBack p (.program dataMod "T")
#guard readsBack (twoNames "data::T") (.program rootMod "data::T")

-- The host can supply directory components containing punctuation.
#guard (DeclId.program ⟨["a, b"], []⟩ "T").text != (DeclId.program ⟨["a", "b"], []⟩ "T").text

-- One package root reached by a binding and selected through std.
private def boundLibrary (listed : Bool) : Program :=
  let lib := ["library"]
  let f : FileId := (lib, "module.wfm")
  let g : GraphRecord :=
    { bindings := [{ name := "other", location := "library", site := default }],
      rows := [row [] (if listed then [stdP []] else [])] }
  let host : Modules.Host :=
    { dirs := [[], lib], files := [graphFile, rootIface, (lib, "modules.wfg"), f] }
  { main := .graph [], stdRoot := lib, host,
    graphs := [([], g), (lib, { rows := [row [] []] })], records := [(f, nominal f "T")] }

private def copies (p : Program) : Nat :=
  (ids p).count (.program ⟨["library"], []⟩ "T")

#guard copies (boundLibrary false) == 1
#guard checked (boundLibrary true)
#guard copies (boundLibrary true) == 1

-- The same module path and type name in the program and in std.
private def processNames : Program :=
  let f : FileId := (["process"], "module.wfm")
  moduleProgram [[], ["process"]] [graphFile, rootIface, f]
    { rows := [row ["process"] [], row [] [stdP ["process"]]] }
    [(rootIface, {}), (f, nominal f "ExitStatus")]

#guard checked processNames
#guard readsBack processNames (.host "std::process::ExitStatus")
#guard (ids processNames).contains (.program ⟨[], ["process"]⟩ "ExitStatus")

-- Both references belong to std. Only the first names a host row.
private def hostRef : DeclRef := .decl ⟨stdDir, ["process"]⟩ "ExitStatus"
private def joinedRef : DeclRef := .decl ⟨stdDir, []⟩ "process::ExitStatus"

#guard DeclId.ofRef stdDir hostRef == .host "std::process::ExitStatus"
#guard (DeclId.ofRef stdDir hostRef).toRef stdDir == hostRef
#guard (DeclId.ofRef stdDir joinedRef).toRef stdDir == joinedRef

end InventoryInputs

end Kernel.Modules.Fixtures.VerdictInputs
