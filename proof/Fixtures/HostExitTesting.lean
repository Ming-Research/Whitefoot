import Fixtures.HostSamples

namespace Kernel.ReadProgram.Fixtures.HostExitTesting
open HostReplay

private def inspect (inv : HostReplay.Invocation) (f : Frozen) : IO Unit := do
  let some last := f.observed.calls.getLast? | throw (IO.userError "no exit call")
  unless last.ends && !f.observed.byHost && f.observed.calls.countP (·.ends) == 1 do
    throw (IO.userError "expected one ending call")
  unless f.observed.returned == (last.args.map (·.value)).filterMap (fun
      | .owned v => some (Held.owned v)
      | _ => none) do throw (IO.userError "wrong status source")
  if f.answers.any (fun a => a.origin == last.origin && a.call == last.call) then
    throw (IO.userError "reply to exit_now")
  let first :: rest := f.observed.calls | throw (IO.userError "no calls")
  unless first.destination.isSome do throw (IO.userError "no result place")
  let changed := { f.observed with calls := { first with destination := none } :: rest }
  HostArguments.refuses inv { f with observed := changed } "request mismatch"
  HostArguments.refuses inv { f with schedule := f.schedule.push (.strand last.strand) } "unconsumed history"
  let some a := f.answers[0]? | throw (IO.userError "no replies")
  let extra := { a with origin := last.origin, call := last.call }
  HostArguments.refuses inv { f with answers := f.answers.push extra } "unconsumed history"

#eval HostSamples.samples ["wait2-run-exit-from-entry", "wait2-run-exit-from-nested-call",
  "wait2-run-exit-status-zero", "wait2-run-exit-status-max", "wait2-run-exit-beside-false-guard"] inspect

end Kernel.ReadProgram.Fixtures.HostExitTesting
