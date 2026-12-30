import Fixtures.Chapter6
import Whitefoot.TypeProof.NominalOrigins

/-! # Receiving headers on incomplete records -/

namespace Kernel.Modules.Fixtures.BindingAlias

open Kernel.L3

-- The binding target is selected as an interface even in a partial
-- record with a local type parameter of the same spelling as the alias.
private def context (localType : Bool) : NameScope :=
  let i := ifaceView "Original" [] (mainAt 5 10) [{ name := "T" }]
  let b := { bindingView "B" "Chosen" [] [] (mainAt 20 30) with
    header := { generics := if localType then [{ name := "Chosen" }] else [] } }
  let p := moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := caseAliases (mainAt 0 1) (mainAt 1 2) ++
        [pathAlias "Chosen" true ["Original"] rootMain 2 3, .decl i, .decl b,
         .decl (mainView [exitWith "0" (mainAt 80 110)] (mainAt 70 79))] }),
     (rootIface, rootInterface rootIface)]
  NameScope.of fixtureParams l3Fixture p rootMod rootMain b

#guard [false, true].all fun localType =>
  let src := context localType
  src.p.unitModules.contains rootMod &&
    (moduleDecls src.p src.m).contains (rootMain, src.d) &&
    (type6Inventory src.pr src.l3 src.p src.m).isEmpty &&
    (match groupTarget src none src.d.site (here "Chosen") with
     | some (.iface r i) => (scopeOf src r i).any fun dst => header dst == [.ty]
     | _ => false)

private def reported (localType : Bool) : Bool :=
  let src := context localType
  let bad := (Stage.semantic, condRej "FN-3" 3 (mainAt 20 30)
    ["Chosen", toString ["type"], toString ([] : List String)])
  bindingFaults src src.d == [bad] && (argumentFaults src).contains bad &&
    (moduleReports src.pr src.l3 src.p src.m).contains bad

#guard reported false
#guard reported true

end Kernel.Modules.Fixtures.BindingAlias

namespace Kernel.Modules.Fixtures.HostHeader

open Kernel.L3

-- An incomplete standard interface can advertise an extra parameter.
-- The type selected by the alias is still the host's nullary Clock.
private def clockId := DeclId.host "std::time::Clock"

private def context (advertised : Bool) : NameScope :=
  let clock : DeclView := {
    kind := .struct, name := "Clock", isPublic := true, site := ⟨timeFile, 0, 9⟩
    header := { generics := if advertised then [{ name := "T" }] else [] } }
  let x : Param := { name := "x", ty := tyN "Clock" [tyP "u8"] }
  let d := { fnView "f" { params := [x] } [] (cat 20 50) with
    argumentSites := [((0, 0), { argument := cat 29 38 })] }
  let p := bundleProgram constructedFile
    { items := [.aliasItem { name := "Clock", upper := true,
                              path := stdP ["time", "Clock"], site := cat 0 19 }, .decl d] }
    [(timeFile, { items := [.decl clock] })]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard [false, true].all fun advertised =>
  let sc := context advertised
  let w := tyN "Clock" [tyP "u8"]
  sc.p.unitModules.contains sc.m &&
    (moduleDecls sc.p sc.m).contains (sc.f, sc.d) &&
    (type6Inventory sc.pr sc.l3 sc.p sc.m).isEmpty &&
    sc.d.constRoots[0]? == some (none, w, sc.d.site) &&
    (elabTy sc none (cat 29 38) w).toOption == some (.named clockId [.int 8 false] [] []) &&
    nominalHeader sc clockId == some [] && !fitsNominal sc clockId [.int 8 false]

private def reported (advertised : Bool) : Bool :=
  let sc := context advertised
  let bad := nominalRejection (cat 29 38) clockId [] [.int 8 false]
  typeApplicationFault sc none (cat 29 38) (here "Clock") [tyP "u8"] == some bad &&
    applicationFaults sc sc.d == [bad] && (argumentFaults sc).contains bad &&
    (moduleReports sc.pr sc.l3 sc.p sc.m).contains bad

#guard reported false
#guard reported true

-- With a bound on the advertised parameter, FN-2 still judges only the
-- host header. The kinds already differ, so no bound is judged.
private def bounded : NameScope :=
  let clock : DeclView := {
    kind := .struct, name := "Clock", isPublic := true, site := ⟨timeFile, 0, 9⟩
    header := { generics := [{ name := "T", bound := some "copy" }] } }
  let x : Param := { name := "x", ty := tyN "Clock" [tyN "Clock"] }
  let d := { fnView "f" { params := [x] } [] (cat 20 50) with
    argumentSites := [((0, 0), { argument := cat 29 45 })] }
  let p := bundleProgram constructedFile
    { items := [.aliasItem { name := "Clock", upper := true,
                              path := stdP ["time", "Clock"], site := cat 0 19 }, .decl d] }
    [(timeFile, { items := [.decl clock] })]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def conditionTwo (x : Staged) : Bool :=
  x.2.rule == "FN-2" && x.2.payload.head? == some "condition 2"

#guard
  let sc := bounded
  let bad := nominalRejection (cat 29 45) clockId [] [.nominal clockId []]
  let staged := moduleReports sc.pr sc.l3 sc.p sc.m
  applicationFaults sc sc.d == [bad] && (argumentFaults sc).contains bad &&
    !(argumentFaults sc).any conditionTwo && staged.contains bad && !staged.any conditionTwo

end Kernel.Modules.Fixtures.HostHeader
