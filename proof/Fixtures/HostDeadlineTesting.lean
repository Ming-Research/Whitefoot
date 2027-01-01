import Fixtures.HostSamples

namespace Kernel.ReadProgram.Fixtures.HostDeadlineTesting
open HostReplay Prelude

private def ticks (a : Answer) : Except String Int := do
  let .agg false 0 (.full (.int 64 false n) .nil) := a.result.value | throw "missing instant"
  return n

private def checkWait (bound outcome after : Answer) : Except String Unit := do
  unless outcome.result.value == pack [pack [] 12] errTag do throw "expected DeadlinePassed"
  if (← ticks after) < (← ticks bound) then throw "early clock reading"

#eval HostSamples.samples ["systime-run-deadline-ends-accept"] fun _ f => do
  let [_, _, _, _, start, bound, outcome, after, _, _] := f.answers.toList
    | throw (IO.userError "unexpected host reply sequence")
  let [accept] := f.observed.calls.filter (·.cancellation.isSome)
    | throw (IO.userError "expected one watched accept")
  unless accept.waits && accept.origin == outcome.origin && accept.call == outcome.call &&
      accept.args.any (fun a => a.name == "deadline" && a.value == .owned (pack [bound.result.value] 1)) do
    throw (IO.userError "wrong accept deadline or reply")
  let limit ← IO.ofExcept (ticks bound)
  unless limit == (← IO.ofExcept (ticks start)) + 20000000 do
    throw (IO.userError "wrong deadline interval")
  IO.ofExcept (checkWait bound outcome after)
  let early := { after with result := ⟨pack [.int 64 false (limit - 1)], []⟩ }
  let cancelled := { outcome with result := ⟨pack [pack [] 13] errTag, []⟩ }
  let .error "early clock reading" := checkWait bound outcome early
    | throw (IO.userError "missed early clock reading")
  let .error "expected DeadlinePassed" := checkWait bound cancelled after
    | throw (IO.userError "missed wrong wait result")

end Kernel.ReadProgram.Fixtures.HostDeadlineTesting
