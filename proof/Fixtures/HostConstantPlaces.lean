import Fixtures.HostRunSource
import Fixtures.SourceInvocation

namespace Kernel.ReadProgram.Fixtures.HostConstantPlaces

private def src := HostRunSource.fromCase
  (include_str "../../tests/conformance/cases/sysappend-run-append-sync-read-back.wf")

#eval show IO Unit from do
  let g := ReadProgram.inputs src none 64
  let unread := unreadSource g src
  unless unread.isEmpty do throw (IO.userError s!"constant source {reprStr unread}")
  let r ← IO.ofExcept ((readParallel g src).mapError fun es => s!"constant bodies {reprStr es}")
  unless r.unread.isEmpty do throw (IO.userError s!"constant reading {reprStr r.unread}")
  let roots := Code.consts r.code
  for name in ["name", "text"] do
    let key := constantName (.named (.decl (bundleModuleOf src) name))
    unless (roots.lookup key).isSome do throw (IO.userError s!"missing constant {name}")

end Kernel.ReadProgram.Fixtures.HostConstantPlaces
