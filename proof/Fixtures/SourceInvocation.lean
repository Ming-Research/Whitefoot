import Fixtures.HostInvocation
import Whitefoot.ReadProgram.Parallel.Defs

namespace Kernel.HostReplay
open ReadProgram Prelude

/-- Project an invocation from the reading used for the source checks.
The caller is responsible for establishing acceptance before execution.
The ID identifies the result and never selects the entry or library. -/
def Invocation.ofReading (id : String) (r : Parallel) (arrange : Conformance.Arrangement) :
    Except String Invocation := do
  unless r.unread.isEmpty do throw s!"{id}: incomplete source reading {reprStr r.unread}"
  let fn := r.code.base.source.entryPt.fn
  unless (r.code.base.source.fn? fn).isSome && (r.built.callable? fn).any (·.bodied) do
    throw s!"{id}: missing executable entry"
  let apps := r.outer.apps.map Prod.fst
  let prepare : Inputs → Except String LinkedSites := fun inputs => do
    let some c := Reader.linkSites r.code r.built.inv apps inputs | throw "cannot link supplied definitions"
    return c
  return ⟨id, r.built, prepare, arrange⟩

end Kernel.HostReplay
