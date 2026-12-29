import Fixtures.GraphReader
import Fixtures.ProgramStates

namespace Kernel.ReadProgram.Fixtures
open Kernel.Modules.Reader

#eval show IO Unit from do
  let root : System.FilePath := "../lib/std"
  let host ← readTree root stdDir
  let files := host.files.filter fun f => f.2.endsWith ".wf" || f.2.endsWith ".wfm" || f.2 == "modules.wfg"
  let records ← files.mapM fun f => do return (f, (if f.2 == "modules.wfg" then RecordKind.graph else .source), ← readBytes (hostPath root stdDir f))
  let src : SourceProgram := { host, stdRoot := stdDir, main := .graph stdDir, records }
  let g : Given := { given with entry := none }
  let line (u : ReadRecords.Unread) : String := s!"COUNT {u.site.file.1}/{u.site.file.2} {reprStr u.form} {lineAt src u.site}"
  IO.println s!"COUNT records {records.length} instances {(unitInstances g src).length} without {(uninstantiated g src).length}"
  for u in ReadRecords.unreadProgram src do IO.println s!"COUNT record {line u}"
  let b := builtOf g src
  IO.println s!"COUNT source {(unreadSource g src).length}"
  for u in unreadSource g src do IO.println s!"COUNT source {line u}"
  for u in b.clauseAccess do IO.println s!"COUNT access {line u}"
  let o := outerOf b
  let left := b.unreadCallables ++ o.unread ++ (selectedOf b).unread ++ b.unreadInvariants ++ b.unreadClauses
  for u in left do IO.println (line u)
  unless (unreadSource g src).map (·.form) == [.unselectedEntry] && b.clauseAccess.isEmpty &&
      left.isEmpty && (ReadRecords.unreadProgram src).isEmpty && records.length == 19 &&
      (unitInstances g src).length == 9 && (uninstantiated g src).length == 127 do
    throw (IO.userError "unexpected library reading")

end Kernel.ReadProgram.Fixtures
