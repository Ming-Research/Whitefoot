import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.HostRunSource

namespace Kernel.ReadProgram.Fixtures.HostSiteStages

-- Keep the same selection as programSites. The clock never selects a site.
private def check (id text : String) : IO Unit := do
  let src := HostRunSource.fromCase text
  let b := builtOf given src
  let o := outerOf b
  unless (unreadSource given src ++ o.unread).isEmpty do
    throw (IO.userError s!"{id} unread source")
  let start ← IO.monoMsNow
  let sel := selectedOf b
  unless sel.unread.isEmpty do throw (IO.userError s!"{id} unread selections")
  let selected ← IO.monoMsNow
  let graph := BoundaryGraph.read b o
  let boundaries ← IO.monoMsNow
  let prm := rowInputsWith b o sel graph
  let rows ← IO.monoMsNow
  unless prm.boundaries.isSome do throw (IO.userError s!"{id} missing boundary graph")
  let checked ← IO.monoMsNow
  let sites := sitesOf prm b.source
  let chosen ← IO.monoMsNow
  IO.println s!"{id} ms selectedOf {selected-start}, BoundaryGraph.read {boundaries-selected}, rowInputsWith {rows-boundaries}, boundary check {checked-rows}, sitesOf {chosen-checked} ({sites.length} sites)"
  let _ ← IO.ofExcept ((readPointsChecked b o sites).mapError fun errors =>
    s!"{id} unread bodies {reprStr errors}")
  pure ()

#eval check "systime-run-reads-and-sleep" (include_str "../../tests/conformance/cases/systime-run-reads-and-sleep.wf")
#eval check "cancel-run-fired-before-wait" (include_str "../../tests/conformance/cases/cancel-run-fired-before-wait.wf")
#eval check "cancel-run-never-is-independent" (include_str "../../tests/conformance/cases/cancel-run-never-is-independent.wf")

end Kernel.ReadProgram.Fixtures.HostSiteStages
