import Fixtures.HostTracking
import Fixtures.HostReplay

namespace HostReplayProbe
open Kernel Probe Kernel.HostReplay

private def compareSteps (code : Script) (sources : List StepSource)
    (rs : List Reply) (stop : Option (Nat × Held)) (repeated : Nat) : Except String Unit := do
  let marked := environment { termination := stop } rs
  let plain := environment { termination := stop.map fun (n, v) => (n, eraseHeld v) } (rs.map Reply.erase)
  let start := Machine.start code
  let mut eager ← Tracking.beginRun start (some start)
  let mut delayed ← Tracking.beginRun start none
  let mut remaining := rs
  for source in sources do
    let mut introduces := false
    if let some d := delivery code delayed.actual source then
      let r ← (d.check remaining).mapError reprStr
      introduces := r != r.erase
      remaining := remaining.tail
    if source == .terminate then introduces := stop != plain.inputs.termination
    delayed ← delayed.advance code source plain marked introduces
    eager ← eager.advance code source plain marked introduces
    unless eager.current.trace == delayed.current.trace && eager.current.ended == delayed.current.ended &&
        eager.current.store.roots == delayed.current.store.roots do throw "different transport"
  unless delayed.actual.ended.isSome && remaining.isEmpty && delayed.steps == sources.length &&
      eager.repeated == sources.length && delayed.repeated == repeated do
    throw s!"expected {repeated} repeated steps, got {delayed.repeated}"

private def checks : Except String Unit := do
  let h := Held.owned (labelled 1)
  compareSteps steps schedule [first, second] none 0
  compareSteps steps schedule [{ first with outcome := h }, second] none 5
  compareSteps steps schedule [first, { second with writes := [h] }] none 3
  compareSteps steps (schedule.take 2 ++ [.terminate]) [first] (some (2, h)) 1
  compareSteps HostSteps.hostWhileRoot
    [.strand [], .strand [0], .strand [0], .strand [], .host [0], .terminate]
    [⟨[0], 0, h, []⟩] (some (2, status 9)) 2

#eval show IO Unit from do
  if let .error e := checks then throw (IO.userError e)

end HostReplayProbe

namespace HostReplayProbe
open Kernel Probe Kernel.HostReplay

private def projectionChecks : Except String Unit := do
  let m := Machine.start steps
  let [s] := m.strands | throw "expected root"
  let f :: _ := s.frames | throw "missing root frame"
  let x := v f.act "x"
  let y := v f.act "y"
  let release := fun p => { m with strands := [{ s with pending := [.release p (fun _ => [])] }] }
  let waiting := fun p value => { m with strands := [{ s with mode := .host 0 p [x] f.point value }] }
  let plain := waiting x (some (.owned (.agg false 0 .nil)))
  let marked := some (Held.owned (labelled 1))
  unless Tracking.agrees plain (waiting x marked) 0 do throw "lost projected result"
  if Tracking.agrees (release x) (release y) 0 then throw "missed changed release"
  if Tracking.agrees plain (waiting y marked) 0 then throw "missed changed destination"
  if Tracking.agrees plain (waiting x none) 0 then throw "missed missing production"
  if Tracking.agrees m { m with origins := [([], { hostCalls := 1 })] } 0 then
    throw "missed input count"

#eval show IO Unit from do
  if let .error e := projectionChecks then throw (IO.userError e)

end HostReplayProbe
