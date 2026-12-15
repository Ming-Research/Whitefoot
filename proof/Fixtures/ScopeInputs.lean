import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.Sources

/-! # Inputs to the scope proof

Check module acceptance before any entry is chosen. Empty report lists
give the same result for every selector satisfying SelectsByContent.
-/

namespace Kernel.Modules.Fixtures.ScopeInputs

open Kernel
open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Reader (stdDir)

def clean (p : Program) (l3 : L3Params := l3Fixture) : Bool :=
  let t := p.typed fixtureParams l3
  match boundUnit t with
  | .reject _ | .input _ => false
  | .ok u => u.modules.all fun m =>
    (tagged (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3) t m).isEmpty

def values (p : Program) (f : FileId) (d : DeclView) (l3 : L3Params := l3Fixture) : List Ty :=
  let sc := NameScope.of fixtureParams l3 p rootMod f d
  valueTypes (typeDecl sc (Inventory.ofProgram fixtureParams l3 p)).2

def snap : ModId := ⟨stdDir, ["snapshot"]⟩
def snapFile : FileId := (stdDir ++ ["snapshot"], "module.wfm")
def makePath : Path := stdP ["snapshot", "make"]

def bundle (d : DeclView) (items : List ItemView) : Program :=
  bundleProgram constructedFile { items := caseAliases (cat 0 1) (cat 1 2) ++ [.decl d] }
    [(snapFile, { items })]

-- A pre-filled call with no corresponding statement selects snapshot only
-- before typing. Its field violates TYPE-9 (type9-neg-paged-field).
def staleMain : DeclView :=
  { mainView [exitWith "0" (cat 900 930)] (cat 780 790) with
    calls := [{ callee := .func makePath [] [], site := cat 800 820 }] }

def stale : Program :=
  bundle staleMain [.decl {
    kind := .struct, name := "Bad", site := ⟨snapFile, 0, 5⟩,
    fields := [{ name := "items", ty := tyN "Paged" [tyP "u64"], site := ⟨snapFile, 7, 18⟩ }] }]

#guard stale.unitModules.contains snap
#guard !((stale.typed fixtureParams l3Fixture).unitModules.contains snap)
#guard (moduleStaged fixtureParams l3Fixture stale snap).any fun r => r.2.rule == "TYPE-9"
#guard clean stale

-- A written call with no other mention of snapshot selects it only
-- after typing. Its result is absent from the caller's raw inventory.
def callMain : DeclView :=
  mainView [stmt (.letE "x" (.call (callW makePath (cat 800 820)))) (cat 795 821),
    exitWith "0" (cat 900 930)] (cat 780 790)

def direct : Program :=
  bundle callMain [.decl { kind := .struct, name := "Token", isPublic := true, site := ⟨snapFile, 0, 10⟩ },
    .decl {
      kind := .func, name := "make", doc := true, isPublic := true, site := ⟨snapFile, 12, 40⟩,
      header := { results := [{ name := "result", ty := tyN "Token" }], row := [.lit "pure"] } }]

#guard !direct.unitModules.contains snap
#guard (direct.typed fixtureParams l3Fixture).unitModules.contains snap
#guard clean direct
#guard (values direct constructedFile callMain).contains (.named (.program snap "Token") [] [])
#guard ((Inventory.ofProgram fixtureParams l3Fixture direct).find? (.program snap "Token")).isNone

-- The imported constant has type data::Parcel. The reader declares a
-- different Parcel<T>. An alias binds the constant alone (MOD-4, CONST-2).
def reader : DeclView :=
  mainView [stmt (.letE "x" (.atom (rd "item" ⟨rootMain, 82, 86⟩))) ⟨rootMain, 74, 87⟩,
    exitWith "0" ⟨rootMain, 90, 120⟩] ⟨rootMain, 60, 73⟩

def imported : Program :=
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [
       .decl {
         kind := .struct, name := "Parcel", isPublic := true, site := ⟨dataIface, 0, 14⟩,
         fields := [{ name := "size", ty := tyP "u8", site := ⟨dataIface, 15, 23⟩ }] },
       constIn dataIface true "item" (tyN "Parcel")
         [.construct (here "Parcel") [] none ["size"], .num 1 "u8"] 25] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
       [pathAlias "item" false ["data", "item"] rootMain 2 3,
        .decl {
          kind := .struct, name := "Parcel", site := ⟨rootMain, 10, 26⟩,
          header := { generics := [{ name := "T" }] },
          fields := [{ name := "size", ty := tyN "T", site := ⟨rootMain, 27, 34⟩ }] },
        .decl reader] }),
     (rootIface, rootInterface rootIface)]

#guard clean imported
#guard (values imported rootMain reader).contains (.named (.program rootMod "Parcel") [] [])
#guard ((Inventory.ofProgram fixtureParams l3Fixture imported).find? (.program rootMod "Parcel")).any
  fun d => d.tparams.length == 1
#guard (L3.constantSources (NameScope.of fixtureParams l3Fixture imported rootMod rootMain reader)).any
  fun x => x.2.m == dataMod && elabTy! x.2 none x.2.d.constTy == Ty.named (.program dataMod "Parcel") [] []

-- A prelude signature with no argument for Option.
def badPrelude : L3Params :=
  { l3Fixture with prelSig := fun n =>
      if n == "place_back" then some { results := [{ name := "r", ty := tyN "Option" }] }
      else l3Fixture.prelSig n }

def preludeMain : DeclView :=
  mainView [stmt (.letE "x" (.call (callW (here "place_back") (cat 800 820)))) (cat 795 821),
    exitWith "0" (cat 900 930)] (cat 780 790)

def withPrelude : Program := constructed [.decl preludeMain]

#guard clean withPrelude badPrelude
#guard (values withPrelude constructedFile preludeMain badPrelude).contains (.named (.prelude "Option") [] [])

end Kernel.Modules.Fixtures.ScopeInputs
