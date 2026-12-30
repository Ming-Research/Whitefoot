import Whitefoot.TypeProof.InputDeclCompose
import Whitefoot.TypeProof.ModuleTableInputs
import Whitefoot.TypeProof.ModuleEnvironments
import Whitefoot.TypeProof.ModuleOperations
import Whitefoot.TypeProof.RecursionSources

/-! # What a module's verdict reads, proved (#1063)

Chapter 6 judges a module on its own records and the interfaces it reaches.
`moduleReportSources` carries a passing verdict back to the reports of the
original program, and `chapter6ReadsOnlyInterfaces` gives MOD-8's and
MOD-9's comparisons of two programs with no premise on either. -/

namespace Kernel

theorem moduleReportSources : ModuleReportSources :=
  moduleReportSources_of moduleLookupSources moduleExpansionSources moduleTableSources
    moduleEnvironmentSources moduleOperationSources moduleTypingSources moduleRecursionSources

theorem inventorySources : InventorySources :=
  inventorySources_of moduleReportSources

theorem chapter6ReadsOnlyInterfaces : Chapter6ReadsOnlyInterfaces :=
  fun pr l3 => ⟨moduleInputReadsOnly pr l3, entryJudgmentsIndependent pr l3⟩

end Kernel
