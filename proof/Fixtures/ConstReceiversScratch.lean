import Fixtures.VerdictInputs
import Fixtures.ConstSources

namespace Kernel.Modules.Fixtures.ConstReceiversScratch

open Kernel.Modules
open Kernel.Modules.Fixtures

private def owner (flag : Bool) : DeclView :=
  { kind := .enum, name := "Chosen", generic := flag, site := mainAt 27 49,
    header := { generics := [{ kind := "const", name := "k", ty := tyP "u64" }] },
    variants := ["V"] }

private def aliased (flag : Bool) : Program :=
  let call : CallW :=
    { callW (here "Picked") (mainAt 70 80) with bare := [[.const { left := .num 3 }]] }
  let fn := fnView "f" { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [letCall "x" call (mainAt 62 81), retAtom (lit "unit" "" (mainAt 90 94)) (mainAt 83 95)] (mainAt 50 61)
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootIface, {}), (rootMain, { items := [
      pathAlias "Picked" true ["Chosen", "V"] rootMain 0 26,
      .decl (owner flag), .decl fn] })]

private def noHead (p : Program) : Bool :=
  p.unitModules.any fun m => (Kernel.moduleDecls p m).any fun (f, d) =>
    d.name == "f" &&
      (Kernel.lookup (Kernel.NameScope.of fixtureParams l3Fixture p m f d)
        (Kernel.constNominalUse (here "Picked") (some 0))).toOption.isNone

#guard VerdictInputs.sourceRecords (aliased false)
#guard VerdictInputs.clean fixtureParams l3Fixture (aliased false)
#guard !VerdictInputs.clean fixtureParams l3Fixture (aliased true)
#guard (ConstSources.slotsOf fixtureParams l3Fixture (aliased false) "f").map
  (fun a => (a.head, a.position, a.receiver.isSome)) == [(0, 0, false)]
#guard noHead (aliased false)
#eval (VerdictInputs.reports fixtureParams l3Fixture (aliased false)).map fun rs =>
  rs.map fun (_, r) => (r.rule, r.payload)
#eval (VerdictInputs.reports fixtureParams l3Fixture (aliased true)).map fun rs =>
  rs.map fun (_, r) => (r.rule, r.payload)

end Kernel.Modules.Fixtures.ConstReceiversScratch
