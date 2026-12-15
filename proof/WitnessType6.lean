import Fixtures.Chapter6

namespace Kernel.Modules.Fixtures

namespace GroupArgument

-- The B in Option<B, u8> has two successful lookups in this scope.
-- FN-3 reads the binding first, even before assuming a clean inventory.
private def iface := ifaceView "I" [] (cat 2 9)
private def binding := bindingView "B" "I" [] [] (cat 10 19)
private def caller := fnView "f"
  { generics := [{ name := "B" }], params := [{ name := "x", ty := tyN "Option" [tyN "B", tyP "u8"] }] }
  [] (cat 20 39)
private def sameModule := bundleProgram constructedFile { items := [.decl iface, .decl binding, .decl caller] }
private def scope (d : DeclView) :=
  NameScope.of fixtureParams l3Fixture sameModule bundleModule constructedFile d

private def aliased : Program :=
  moduleProgram [[], ["data"]] [constructedFile, rootIface, graphFile, dataIface]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl { iface with isPublic := true, site := ⟨dataIface, 2, 9⟩ },
      .decl { binding with isPublic := true, site := ⟨dataIface, 10, 19⟩ }] }),
     (rootIface, rootInterface rootIface),
     (constructedFile, { items := caseAliases (cat 0 1) (cat 1 2) ++
       [pathAlias "B" true ["data", "B"] constructedFile 2 3, .decl caller,
        .decl (mainView [exitWith "0" (cat 50 75)] (cat 40 49))] })]

private def report (p : Program) (m : ModId) :=
  (type6Inventory fixtureParams l3Fixture p m, moduleStaged fixtureParams l3Fixture p m)
private def readings (p : Program) (m : ModId) :=
  let sc := NameScope.of fixtureParams l3Fixture p m constructedFile caller
  let group := match groupTarget sc none caller.site (here "B") with
    | some (.binding r _) => some r
    | _ => none
  (group, (elabTy sc none caller.site (tyN "B")).toOption)

#eval ("same module", readings sameModule bundleModule, report sameModule bundleModule)
#eval ("alias", readings aliased rootMod, report aliased rootMod, report aliased dataMod, runProbe aliased)

end GroupArgument
end Kernel.Modules.Fixtures
