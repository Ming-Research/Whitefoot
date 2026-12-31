module

public import Whitefoot.TypeProof.InputOrder
public import Whitefoot.TypeProof.CycleSearch
public import Whitefoot.TypeProof.CycleReports

/-! # The source facts of a module's tables (#1619)

The checks, the module's lookups and its expansions give every field of
`ModuleTables.Sources`, so a module's input keeps the whole program's
property tables, placements and TYPE-2 reports. -/

@[expose] public section


namespace Kernel

open L3.ModuleInput (Checked Lookups Expansions)

theorem moduleTableInputs : ModuleTableInputs := by
  intro pr l3 p u checked m hm L expand
  exact
    { agree := L3.ModuleInput.tableAgree checked L expand hm
      input := L3.ModuleInput.input_params checked.source m
      whole := L3.ModuleInput.whole_params checked.source
      items := fun n hn other => L3.ModuleInput.constItems_known checked L expand hn other
      starts := L3.ModuleInput.starts_eq checked L expand hm
      sites := L3.ModuleInput.sites_of checked L expand hm layoutSearchExact }

theorem moduleTableSources : ModuleTableSources :=
  moduleTableSources_of layoutSearchExact layoutReportsExact moduleTableInputs

end Kernel
