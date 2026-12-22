import Whitefoot.TypeProof.ArgumentTypes
import Whitefoot.TypeProof.ArgumentHeaders
import Whitefoot.TypeProof.BindingCycles
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.Names

/-! # Kinds and scope of the arguments, and their composition

A declaration of the unit whose module passes the argument checks has
arguments of its headers' kinds whose parameters lie in scope, once each
construction names an identity with a header (`ConstructionKnown`). With
the binding cycle checks, the reports and the expansions, this gives the
expanded arguments from the accepted module graph's acyclicity and that
statement. -/

namespace Kernel.L3

open ApplicationReports

theorem kindChecks_of_scope {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (constructions : ConstructionKnown sc) : KindChecks sc := by
  have reports := reports_of v pass
  have nominals : UseNominals sc := fun i =>
    useNominals_of v pass (useHeaders_of v i constructions) i
  have functions := useFunctions_of v pass
  have params := useParams_of v pass
  exact kindChecks_of reports (clean_of v pass) nominals functions (callFunctions_of v pass)
    (expandParams_of v) params (directKinds_of v pass reports.direct)
    (useTypes_of v params nominals) (bindingItems_of v nominals functions)

end Kernel.L3

namespace Kernel

theorem argumentKindsAndScope_of (constructions : ConstructionHeaders) : ArgumentKindsAndScope := by
  intro pr l3 p m hm clean f d hd pass
  exact L3.kindChecks_of_scope (L3.ApplicationReports.inRecord hm hd) pass
    (constructions pr l3 p m hm clean f d hd pass)

theorem expandedArguments_of_graph (acyclic : Modules.AcceptedGraphAcyclic)
    (constructions : ConstructionHeaders) : ExpandedArguments :=
  have cycles := bindingCycleChecks_of lookupExtendsResolve inventoryConditionsGiveOnce acyclic
  expandedArguments_of cycles applicationReportChecks
    (argumentExpansionExists_of cycles applicationReportChecks)
    (argumentKindsAndScope_of constructions) argumentNumbering parameterOrigins
    argumentSubstitution instantiationArity argumentEncoding

end Kernel
