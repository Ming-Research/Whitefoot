import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.Sources

/-! # Scope checks for const formals and prelude signatures -/

namespace Kernel.Modules.Fixtures.ScopeHeaders

open Kernel
open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

def reports (l3 : L3Params) (p : Program) : Option (List Staged) :=
  let t := p.typed fixtureParams l3
  match boundUnit t with
  | .ok u => some (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3) t))
  | _ => none

def clean (l3 : L3Params) (p : Program) : Bool :=
  (reports l3 p).any List.isEmpty

def fn2 (r : Staged) : Bool :=
  r.1 == .semantic && r.2.rule == "FN-2" && r.2.payload.head? == some "condition 1"

def reading (ty : TyW) : ItemView :=
  unitGeneric "f" [{ kind := "const", name := "n", ty }] 100
    [stmt (.letE "x" (.atom (rd "n" (cat 110 111)))) (cat 102 112)]

def readProgram (ty : TyW) : Program := withMain [reading ty]

def scope (ty : TyW) : NameScope :=
  let d := match reading ty with
    | .decl d => d
    | _ => default
  NameScope.of fixtureParams l3Fixture (readProgram ty) bundleModule constructedFile d

def ctx (sc : NameScope) : TCtx :=
  (typeDecl sc (Inventory.ofProgram sc.pr sc.l3 sc.p)).2

def localX (sc : NameScope) : Option Ty :=
  ((ctx sc).locals.lookup ("x", some 0, .block [])).bind (·.mt.ownedTy?)

def missingArg : TyW := tyN "Option"
def missingTy : Ty := .named (.prelude "Option") [] []

-- Compare an uncalled function's const formal with an ordinary parameter
-- whose type has the same missing argument (FN-2 condition 1).
#guard clean l3Fixture (readProgram (tyP "u64"))
#guard localX (scope (tyP "u64")) == some Ty.u64
#guard clean l3Fixture (readProgram missingArg)
#guard localX (scope missingArg) == some missingTy
#guard (valueTypes (ctx (scope missingArg))).contains missingTy
#guard (L3.argumentFaults (scope missingArg)).isEmpty
#guard (applicationFaults (scope missingArg) (scope missingArg).d).isEmpty
#guard (scope missingArg).d.writtenTypes.any fun x => x.2.1 == missingArg
#guard (reports l3Fixture (withMain [unitGeneric "f" [] 100 [] [{ name := "n", ty := missingArg }]])).any
  fun rs => rs.any fn2

def unknownSig : Sig := { results := [{ name := "r", ty := tyN "Unknown" }] }
def unknownL3 : L3Params :=
  { l3Fixture with prelSig := fun n => if n == "place_back" then some unknownSig else l3Fixture.prelSig n }

def site : Site := cat 800 820
def callMain (c : CallW) : DeclView :=
  mainView [stmt (.letE "x" (.call c)) (cat 795 821), exitWith "0" (cat 900 930)] (cat 780 790)

def unknownMain : DeclView := callMain (callW (here "place_back") site)
def unknownProgram : Program := constructed [.decl unknownMain]

def preludeScope (l3 : L3Params) (p : Program) (n : String) (sig : Sig) : NameScope :=
  NameScope.of fixtureParams l3 p bundleModule constructedFile
    { kind := .func, name := n, header := sig, site }

def resultTy (l3 : L3Params) (p : Program) (n : String) : Option Ty := do
  let sig ← l3.prelSig n
  let r ← sig.results.head?
  (elabTy (preludeScope l3 p n sig) none default r.ty).toOption

#guard clean unknownL3 unknownProgram
#guard resultTy unknownL3 unknownProgram "place_back" == none
#guard localX (NameScope.of fixtureParams unknownL3 unknownProgram bundleModule constructedFile unknownMain) == some Ty.unit

def unknownRef : Param := { name := "r", kind := "&", ty := tyN "Unknown" }
def unknownRefScope : NameScope :=
  preludeScope unknownL3 unknownProgram "place_back" { results := [unknownRef] }

#guard (elabTy unknownRefScope none default unknownRef.ty).toOption.isNone
#guard match paramMT unknownRefScope unknownRef with
  | .ref (.one .unit) => true
  | _ => false

def boxMain : DeclView :=
  callMain (callW (here "box_new") site [("value", lit "1" "u8" (cat 811 814))] [tyP "u8"])

def boxProgram (name : String) : Program :=
  constructed [structOf name [("a", tyP "u8")] 10, .decl boxMain]

def boxLocal (name : String) : Option Ty :=
  localX (NameScope.of fixtureParams l3Fixture (boxProgram name) bundleModule constructedFile boxMain)

#guard clean l3Fixture (boxProgram "S")
#guard resultTy l3Fixture (boxProgram "S") "box_new" == some (.named (.prelude "Box") [.param 0] [])
#guard boxLocal "S" == some (.named (.prelude "Box") [Ty.u8] [])
#guard resultTy l3Fixture (boxProgram "T") "box_new" == none
#guard boxLocal "T" == some Ty.unit
#guard (reports l3Fixture (boxProgram "T")).any fun rs =>
  rs.any fun r => r.2.rule == "TYPE-5" && r.2.payload.head? == some "condition 4"
#guard resultTy l3Fixture { boxProgram "T" with records := [] } "box_new" ==
  some (.named (.prelude "Box") [.param 0] [])

end Kernel.Modules.Fixtures.ScopeHeaders
