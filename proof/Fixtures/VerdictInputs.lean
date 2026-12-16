import Fixtures.Chapter6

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

def ghostParams : Params := { fixtureParams with prel := ("Ghost", .typeName) :: fixtureParams.prel }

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
      f.ty == .named (.prelude n) [] [] && (f.ty.namedIn.map Prod.fst).contains (.prelude n)

def inInventory (pr : Params) (n : String) : Bool :=
  ((Inventory.ofProgram pr l3Fixture (fieldProgram n)).find? (.prelude n)).isSome

#guard clean fixtureParams l3Fixture (fieldProgram "Bool")
#guard namesField fixtureParams "Bool" && inInventory fixtureParams "Bool"
#guard (atUse ghostParams l3Fixture (fieldProgram "Ghost") (mainAt 16 28)).contains "TYPE-5"
#guard !namesField ghostParams "Ghost" && !inInventory ghostParams "Ghost"

def boxExtra : L3Params := { l3Fixture with prelExtra := ("Box", .interface) :: l3Fixture.prelExtra }

def boxBinding : DeclView := bindingView "B" "Box" [] [] (mainAt 0 18)

def boxProgram : Program := bundleProgram rootMain { items := [.decl boxBinding] }

/-- Exactly the two lookups in L3.BindingTarget, at the binding's own site. -/
def bindingTarget (l3 : L3Params) (p : Program) (d : DeclView) (q : Path) : Bool :=
  let sc := NameScope.of fixtureParams l3 p rootMod rootMain d
  match groupTarget sc none (d.sitesAt 0 0 d.site).argument q with
  | some (.iface r i) => (scopeOf sc r i).isSome
  | _ => false

#guard atUse fixtureParams l3Fixture boxProgram boxBinding.site == ["FN-3"]
#guard atUse fixtureParams boxExtra boxProgram boxBinding.site == ["FN-3"]
#guard !bindingTarget boxExtra boxProgram boxBinding (here "Box")

#guard !bindingTarget l3Fixture boxProgram boxBinding (here "Box")

-- A purported extra type cannot reserve a spelling in the inventory.
def freshExtra : L3Params := { l3Fixture with prelExtra := ("Fresh", .nominalType) :: l3Fixture.prelExtra }

#guard (preludeConflicts fixtureParams freshExtra "Fresh" [.nominalType]).isEmpty
#guard !(preludeConflicts fixtureParams freshExtra "Bool" [.nominalType]).isEmpty

def findsPrelude (name : String) (c : DeclClass) : Bool :=
  let sc := NameScope.of fixtureParams l3Fixture boxProgram rootMod rootMain boxBinding
  match lookup sc { path := here name, domain := c.domain, admits := [c], role := c.text,
                    point := none, site := boxBinding.site } with
  | .ok (.target (.prelude n _) cls) => n == name && cls == c
  | _ => false

#guard findsPrelude "Box" .structCtor && findsPrelude "True" .enumVariant
#guard findsPrelude "Eq" .builtinBound && findsPrelude "Run" .nominalType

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

-- (a) The typed program selects `std::collections::vector` through the call
-- typing fills in; the program itself, whose view lists no use, does not.
-- Every module judgment passes, yet the program's own inventory lacks
-- `Tally`, which `Holder`'s field names: `Declarations` (`Applied`) fails.
#guard judgedClean (touching false)
#guard (touching false).unitModules == [bundleModule]
#guard ((touching false).typed fixtureParams l3Fixture).unitModules.contains vectorMod
#guard holderFieldTy (touching false) == some (Kernel.Ty.named tallyId [] [])
#guard !hasTally (touching false)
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

-- Neither unit includes the module of the field's unlisted path.
#guard judgedClean fieldOnly
#guard !fieldOnly.unitModules.contains vectorMod
#guard !((fieldOnly.typed fixtureParams l3Fixture).unitModules.contains vectorMod)
#guard holderFieldTy fieldOnly == some (Kernel.Ty.named tallyId [] [])
#guard !hasTally fieldOnly
#guard inventoryNamesTally fieldOnly

/-- A prefilled call can select a module even when no statement calls it. -/
def prefilled : Program :=
  let main := mainView [stdExitWith "0" (vsite 130 175)] (vsite 42 88) stdMainSig
  bundleProgram mvFile
    { items := [.decl { main with calls := [⟨.func touchPath [] [], vsite 90 125⟩] }] }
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

end Kernel.Modules.Fixtures.VerdictInputs
