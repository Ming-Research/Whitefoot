import Whitefoot.TypeProof.ArgumentComposition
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
report names a real requesting call, and no report means success. -/
theorem entryChecksExact : EntryChecksExact :=
  have verdicts := moduleVerdictSources_of_parts inventorySources moduleReportSources
    (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce)
    (moduleFieldSources_of expandedArguments lookupByRoleOnly)
  have consts := entryConstChecks_of constApplicationSources verdicts inventoryConditionsGiveOnce
    (writtenConstsEvaluate_of constApplicationSources constNameValues)
  entryChecksExact_of_parts viewSources consts (entryFunctionChecks_of verdicts) fullArgumentsRead
    entryRequestsEnumerated (entryRowsRecovered_of_viewSources viewSources) (requestsCovered_of verdicts)
    entryVisitsScheduled entryReportsExact

end Kernel
