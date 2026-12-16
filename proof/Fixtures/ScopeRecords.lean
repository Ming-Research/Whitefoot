import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.Sources

/-! # GRAM-2 and the input to the chapter 6 scope theorem -/

namespace Kernel.Modules.Fixtures.ScopeRecords

open Kernel
open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def clean (p : Program) : Bool :=
  let t := p.typed fixtureParams l3Fixture
  match boundUnit t with
  | .ok u => (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++
      chapter6Judgments fixtureParams l3Fixture) t)).isEmpty
  | _ => false

private def scope (p : Program) (d : DeclView) : NameScope :=
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def values (p : Program) (d : DeclView) : List Ty :=
  valueTypes (typeDecl (scope p d) (Inventory.ofProgram fixtureParams l3Fixture p)).2

-- A type position has the empty kind in the record view. The name
-- table and expandParams both read an unknown tag as a type, but
-- groupFaults matches a const binder to it.
private def consumer (binder : String) : DeclView :=
  unitDecl "take" [{ name := "I", kind := "interface", group := some (here "I"), binders := [binder] }]
    100 [stmt (.letE "x" (.call (callW (here "I") (cat 110 115) (member := some "get")))) (cat 102 116)]

private def memberProgram (kind binder : String) : Program :=
  withMain [.decl (ifaceView "I"
    [{ name := "get", site := cat 12 19,
       sig := { results := [{ name := "r", ty := tyN "T" }], row := [.lit "pure"] } }]
    (cat 5 9) [{ name := "T", kind }]), .decl (consumer binder)]

#guard clean (memberProgram "" "U")
#guard !clean (memberProgram "" "n")
#guard clean (memberProgram "type" "n")
#guard (boundsOf (scope (memberProgram "type" "n") (consumer "n")) (consumer "n")).isEmpty
#guard (values (memberProgram "type" "n") (consumer "n")).contains (.param 0)

-- GRAM-2 has no generic list on a binding. If a hand-built record
-- supplies one, the second binding reads the first binding's parameter.
private def width : Generic := { name := "n", kind := "const", ty := tyP "u64" }
private def second : DeclView := bindingView "B" "I" [tyN "A"] [] (cat 60 70)
private def bound (extra : Bool) : Program :=
  let first := bindingView "A" "I" [cTerm (.name "n")] [] (cat 40 45)
  withMain [.decl (ifaceView "I" [] (cat 10 20) [width]),
    .decl { first with header := { generics := if extra then [width] else [] } }, .decl second]

#guard !clean (bound false)
#guard clean (bound true)
#guard (second.constSlots (scope (bound true) second)).any fun a =>
  a.receiver == some Ty.u64 &&
    (elabConst a.source a.point a.sites.argument a.value).toOption == some (.param 0)

-- A const declaration has no generic list either. An empty cvalue is
-- also outside GRAM-2 and supplies no item to the evaluator.
private def reader : DeclView :=
  unitDecl "read" [] 100 [stmt (.letE "x" (.atom (rd "item" (cat 110 114)))) (cat 102 115)]
private def freeConstant (extra : Bool) : Program :=
  withMain [.decl { kind := .constDecl, name := "item", site := cat 10 20, constTy := tyN "T",
                    header := { generics := if extra then [{ name := "T" }] else [] } }, .decl reader]

#guard !clean (freeConstant false)
#guard clean (freeConstant true)
#guard (values (freeConstant true) reader).contains (.param 0)

end Kernel.Modules.Fixtures.ScopeRecords
