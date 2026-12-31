module

public import Whitefoot.TypeProof.InputArgumentCompose
public import Whitefoot.TypeProof.InputConstSlots
public import Whitefoot.TypeProof.InputPlacement

/-! # The declaration reports and CONST-2 of a module's input, proved (#1660)

The argument reports, the const slot reports with CONST-2, and the TYPE-9
questions with their placement verdict give `ModuleDeclarationReports`, and
it gives `ModuleTypingSources`. -/

@[expose] public section


namespace Kernel

/-- The declaration reports and CONST-2 of a module's input carry to the
original program. -/
theorem moduleDeclarationReports : ModuleDeclarationReports :=
  moduleDeclarationReports_of moduleArgumentReports moduleConstantReports modulePlacementReports

/-- The typing of a module's input agrees with the original program's. -/
theorem moduleTypingSources : ModuleTypingSources :=
  moduleTypingSources_of moduleDeclarationReports

end Kernel
