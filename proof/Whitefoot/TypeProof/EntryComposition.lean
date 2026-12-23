import Whitefoot.Modules.Acyclic
import Whitefoot.TypeProof.ConstNames
import Whitefoot.TypeProof.ConstReceivers
import Whitefoot.TypeProof.EntryReports
import Whitefoot.TypeProof.EntryRequestTransport
import Whitefoot.TypeProof.EntryVisits
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.FunctionChecks
import Whitefoot.TypeProof.ModuleVerdicts
import Whitefoot.TypeProof.RequestCoverage
import Whitefoot.TypeProof.ViewSources
import Whitefoot.TypeProof.WrittenConsts

/-! # The instance checks of an entry, composed (L3, piece 14.4) -/

namespace Kernel

/-- Every reachable function and requested nominal is checked once, each
report names a real requesting call, and no report means success. The one
premise is the declaration header of each construction. -/
theorem entryChecksExact_of (constructions : ConstructionHeaders) : EntryChecksExact :=
  have arguments := expandedArguments_of_graph Modules.acceptedGraphAcyclic constructions
  have verdicts := moduleVerdictSources_of_parts inventorySources moduleReportSources
    (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce)
    (moduleFieldSources_of arguments lookupByRoleOnly)
  have views := viewSources_of arguments
  have sources := constApplicationSources_of_headers constructions
  have consts := entryConstChecks_of sources verdicts inventoryConditionsGiveOnce
    (writtenConstsEvaluate_of sources constNameValues)
  entryChecksExact_of_parts views consts (entryFunctionChecks_of verdicts) fullArgumentsRead
    entryRequestsEnumerated (entryRowsRecovered_of_viewSources views) (requestsCovered_of verdicts)
    entryVisitsScheduled entryReportsExact

end Kernel
