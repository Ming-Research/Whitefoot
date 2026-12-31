module

public import Whitefoot.TypeProof.ArgumentTypes
public import Whitefoot.TypeProof.ConstructionHeaders
public import Whitefoot.TypeProof.BindingCycles
public import Whitefoot.TypeProof.ArgumentChecks
public import Whitefoot.TypeProof.Names

/-! # Kinds and scope of the arguments, and their composition

A declaration of the unit whose module passes the argument checks has
arguments of its headers' kinds whose parameters lie in scope, since each
construction names an identity with a header (`constructionKnown_of`). With
the binding cycle checks, the reports and the expansions, this gives the
expanded arguments. -/

@[expose] public section


namespace Kernel.L3

open ApplicationReports

theorem kindChecks_of_scope {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p) :
    KindChecks sc := by
  have reports := reports_of v pass
  have nominals : UseNominals sc := fun i =>
    useNominals_of v pass (useHeaders_of v i (constructionKnown_of v pass i)) i
  have functions := useFunctions_of v pass
  have params := useParams_of v pass
  exact kindChecks_of reports (clean_of v pass) nominals functions (callFunctions_of v pass)
    (expandParams_of v) params (directKinds_of v pass reports.direct)
    (useTypes_of v params nominals) (bindingItems_of v nominals functions)

end Kernel.L3

namespace Kernel

theorem argumentKindsAndScope : ArgumentKindsAndScope := by
  intro pr l3 p m hm _ f d hd pass
  exact L3.kindChecks_of_scope (L3.ApplicationReports.inRecord hm hd) pass

theorem expandedArguments : ExpandedArguments :=
  have cycles := bindingCycleChecks_of lookupExtendsResolve inventoryConditionsGiveOnce
    Modules.acceptedGraphAcyclic
  expandedArguments_of cycles applicationReportChecks
    (argumentExpansionExists_of cycles applicationReportChecks)
    argumentKindsAndScope argumentNumbering parameterOrigins
    argumentSubstitution instantiationArity argumentEncoding

end Kernel
