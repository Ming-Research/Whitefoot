import Fixtures.Chapter6

/-! # Module verdict inputs under review (#1269) -/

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

def atResolution (pr : Params) (l3 : L3Params) (p : Program) (s : Site) : List String :=
  match reports pr l3 p with
  | none => ["formation failed"]
  | some rs => rs.filterMap fun (stage, r) =>
    if stage == .resolution && r.site == s then some r.rule else none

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
#guard (atResolution ghostParams l3Fixture (fieldProgram "Ghost") (mainAt 16 28)).contains "TYPE-5"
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

#guard atResolution fixtureParams l3Fixture boxProgram boxBinding.site == ["FN-3"]
#guard atResolution fixtureParams boxExtra boxProgram boxBinding.site == ["FN-3"]
#guard !bindingTarget boxExtra boxProgram boxBinding (here "Box")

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
  atResolution fixtureParams l3Fixture (cross pub iface) useSite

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

#guard atResolution fixtureParams l3Fixture (argProgram false) (cat 62 64) == ["MOD-5"]
#guard clean fixtureParams l3Fixture (argProgram true)

end Kernel.Modules.Fixtures.VerdictInputs
