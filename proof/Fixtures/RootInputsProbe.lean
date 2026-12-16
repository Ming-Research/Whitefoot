import Whitefoot.TypeProof.Interface
import Whitefoot.OpTable
import Fixtures.Chapter6Testing

/-! # External inputs before successful roots (#1272)

These probes describe the current model with deliberately incorrect
external inputs. Each pair holds the program fixed. The probes check the
module errors before selection, the verdict and the resulting value.
-/

namespace Kernel.Modules.Fixtures.RootInputsProbe

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

def hiddenDecl : ItemView :=
  .decl { kind := .struct, name := "Hidden", site := cat 10 20,
          fields := [{name := "x", ty := tyP "u8", site := cat 21 25}] }

def hiddenTy := Ty.named (.program bundleModule "Hidden") [] []
def key : Inst := ⟨.decl bundleModule "main", [], []⟩

def acceptedWith (l3 : L3Params) (p : Program) : Bool :=
  let typed := p.typed fixtureParams l3
  let js := chapter6Judgments fixtureParams l3
  match boundUnit typed with
  | .input _ | .reject _ => false
  | .ok u =>
    (u.modules.all fun m => (tagged (chapter5Judgments fixtureParams ++ js) typed m).isEmpty) &&
    (check fixtureParams (selectFor p) js
      (perFunction (chapter6InstanceCheck fixtureParams l3)) fixtureSupplied typed == .accept)

def hasValue (l3 : L3Params) (p : Program) (t : Ty) : Bool :=
  match definitionOf p key.fn with
  | none => false
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3 p m f d
    let cx := (typeDecl sc (Inventory.ofProgram fixtureParams l3 p)).2
    cx.bounds.isEmpty && d.header.generics.isEmpty &&
      (valueTypes cx).contains t &&
      (typesOf (p.typed fixtureParams l3) key).contains (t.toTyRef 0)

-- The declaration exists. It is absent from every written type,
-- constructor and generic actual in the program.
def noHiddenUse (p : Program) : Bool :=
  (p.nominals.any fun (m, _, d) => m == bundleModule && d.name == "Hidden") &&
  p.unitModules.all fun m => (moduleDecls p m).all fun (_, d) =>
    (d.writtenCalls.all fun (_, c) => !(c.callee.comps.contains "Hidden")) &&
    (rawItems d).all fun (_, w, _) => w.all fun
      | .name q _ | .fnArg q _ => !(q.comps.contains "Hidden")
      | _ => true

-- A real OP-17 name with two u8 operands. Its result is discarded.
def minProgram : Program :=
  constructed [hiddenDecl, mainWith
    [stmt (.call (callW (here "imin") (cat 800 825)
      [("", lit "1" "u8" (cat 807 811)), ("", lit "2" "u8" (cat 813 817))])) (cat 800 826)]]

def withResult (t : Ty) : L3Params :=
  { l3Fixture with opResult := fun n args ts =>
    if n == "imin" then some t else l3Fixture.opResult n args ts }

#guard opRowType (Inventory.ofProgram fixtureParams l3Fixture minProgram) []
  "imin" [] [Ty.u8, Ty.u8] == some Ty.u8
#guard acceptedWith l3Fixture minProgram
#guard !(hasValue l3Fixture minProgram (.param 0))
#guard acceptedWith (withResult (.param 0)) minProgram
#guard hasValue (withResult (.param 0)) minProgram (.param 0)
#guard (Ty.param 0).paramsIn == [0]
#guard noHiddenUse minProgram
#guard !(hasValue l3Fixture minProgram hiddenTy)
#guard acceptedWith (withResult hiddenTy) minProgram
#guard hasValue (withResult hiddenTy) minProgram hiddenTy
#guard rootNominals hiddenTy == [hiddenTy]

-- A prelude signature can also supply a program nominal on its own.
-- In the genuine signature the only source of Hidden is an actual.
def slotsProgram (t : TyW) : Program :=
  constructed [hiddenDecl, mainWith [callStmt "slots_new" [t, cTerm (.num 4)] 800]]

def withHidden : L3Params :=
  { l3Fixture with prelSig := fun n =>
    (l3Fixture.prelSig n).map fun s =>
      if n == "slots_new" then
        { s with results := [{name := "result", ty := tyN "Hidden"}] }
      else s }

#guard noHiddenUse (slotsProgram (tyP "u8"))
#guard acceptedWith l3Fixture (slotsProgram (tyP "u8"))
#guard !(hasValue l3Fixture (slotsProgram (tyP "u8")) hiddenTy)
#guard acceptedWith withHidden (slotsProgram (tyP "u8"))
#guard hasValue withHidden (slotsProgram (tyP "u8")) hiddenTy
#guard !(noHiddenUse (slotsProgram (tyN "Hidden")))
#guard acceptedWith l3Fixture (slotsProgram (tyN "Hidden"))
#guard hasValue l3Fixture (slotsProgram (tyN "Hidden")) (Ty.prelude "Slots" [hiddenTy] [.lit 4])

end Kernel.Modules.Fixtures.RootInputsProbe
