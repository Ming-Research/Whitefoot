import Fixtures.OverlapCaseTrees

/-!
# Probe for item #1230: the premises' forms walked by the kernel on the first case

A temporary probe of the research before the plan: whether the kernel walks
every interleaving of the case under the choice that takes its site with the
premises' forms as the test at each machine, and at what cost.
-/

namespace OverlapCaseTrees

open Kernel Probe.ConcurrencyPremises

/-- The forms that read no judgment: rows stay local, handles are counted,
cells hold values, and every access of a member is covered by its view. -/
theorem probe_local_taken :
    walk overlapCaseCode overlapTaken.unordered
      (fun m => rowsStayLocalAt overlapCaseCode overlapTaken.unordered m && handlesCountedAt m &&
        cellsHoldAt overlapCaseCode m && coveredInB caseSites m)
      (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start overlapCaseCode) = true := by
  decide +kernel

/-- The site checks, which read the judgment's views of the source. -/
theorem probe_sites_taken :
    walk overlapCaseCode overlapTaken.unordered
      (fun m => sitesAtChoice overlapTaken.unordered overlapCaseCode.judges caseSites overlapCaseCode m)
      (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start overlapCaseCode) = true := by
  decide +kernel

end OverlapCaseTrees
