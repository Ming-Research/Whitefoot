import Fixtures.Chapter6
import Whitefoot.TypeProof.Domains

/-! # The target of a binding application on incomplete records -/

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
    (moduleStaged src.pr src.l3 src.p src.m).contains bad

#guard reported false
#guard reported true

end Kernel.Modules.Fixtures.BindingAlias
