import Fixtures.HostSteps
import Fixtures.HostReplayDriver
namespace HostReplayProbe
open Kernel Probe

def steps : Script := ⟨[[
  fun a => .write (v a "slot") (.owned (u8 0)) (.finish (.host "first" [] false (v a "x") [v a "slot"] (0,1))),
  fun a => .finish (.host "second" [] true (v a "y") [v a "slot"] (0,2)),
  fun a => .read (v a "slot") fun h => match h with
    | .owned x => .finish (.ret [x])
    | _ => .outside "slot"
]]⟩

def schedule : List StepSource := [.strand [], .strand [], .host [], .strand [], .strand []]
def order : List StrandId := List.replicate 5 []

open Kernel.HostReplay

def first : Reply := ⟨[], 0, .owned .unit, [.owned (u8 65)]⟩
def second : Reply := ⟨[], 1, .owned .unit, [.owned (u8 66)]⟩

def run (rs : List Reply) (os : List StrandId := order) (ss : List StepSource := schedule) (stop : Option Nat := none) :=
  HostReplay.replay steps (Machine.start steps)
    { hostOrder := os, termination := stop.map (·, status 9) } ss rs

def failure (result : Except HostReplay.Failure (Machine Pt)) : Option HostReplay.Failure :=
  match result with
  | .error e => some e
  | .ok _ => none

#guard match run [first, second] with
  | .ok m => m.ended == some [.owned (u8 66)] && m.hostDone == 5
  | _ => false

#guard failure (run []) == some (.missing [] 0)
#guard failure (run [first]) == some (.missing [] 1)
#guard failure (run [{first with origin := [1]}, second]) == some (.wrongOrigin [] [1])
#guard failure (run [second, first]) == some (.wrongCall 0 1)
#guard failure (run [first, first]) == some (.wrongCall 1 0)
#guard failure (run [first, second, second]) == some .extraReplies
#guard failure (run [first, second] order.tail) == some .order
#guard failure (run [first, second] order (schedule ++ [.strand []])) == some .afterEnd
#guard failure (run [first, second] order (schedule.take 3)) == some .unfinished
#guard failure (run [first] order [.strand [], .host []]) == some (.stopped (.host []))

def tooMany (r : Reply) := { r with writes := r.writes ++ [Held.owned (u8 88)] }
#guard failure (run [tooMany first, second]) == some (.excessWrites 2 1)
#guard failure (run [first, tooMany second]) == some (.excessWrites 2 1)

-- Termination can preempt production or resume.
#guard match run [first] (order.take 3) (schedule.take 2 ++ [.terminate]) (some 2),
    run [first, second] (order.take 4) (schedule.take 3 ++ [.terminate]) (some 3) with
  | .ok m, .ok n => m.endedByHost && n.endedByHost && m.ended == some [status 9] && n.ended == m.ended
  | _, _ => false

-- Neither the total functions nor the trace alone reveal the unused tail.
def unchecked (rs : List Reply) (os : List StrandId) : Option (Machine Pt) := do
  let env : Env := { inputs := { hostOrder := os, hostWrites := fun o k =>
    ((rs.find? fun r => r.origin == o && r.call == k).map (·.writes)).getD [] } }
  let ms ← HostSteps.alongFrom steps env schedule [Machine.start steps]
  ms.head?

#guard match unchecked [first, second] order, unchecked [tooMany first, tooMany second] order.tail with
  | some a, some b => a.trace == b.trace && a.ended == b.ended
  | _, _ => false

def ending : Script := ⟨[[fun _ =>
  .finish (.endExecution "exit_now" [statusOwned 7] (status 7) none)]]⟩

#guard match replay ending (Machine.start ending) { hostOrder := [[], []] } [.strand []] [] with
  | .ok m => !m.endedByHost && m.ended == some [status 7]
  | _ => false

-- The root advances while the child's reply is outstanding.
def interleaved (rs : List Reply) :=
  replay HostSteps.hostWhileRoot (Machine.start HostSteps.hostWhileRoot)
    { hostOrder := [[0], [0], []], termination := some (2, status 9) }
    [.strand [], .strand [0], .strand [0], .strand [], .host [0], .terminate] rs

#guard match interleaved [⟨[0], 0, .owned (u8 3), []⟩] with
  | .ok m => m.endedByHost && m.hostDone == 3
  | _ => false
#guard failure (interleaved []) == some (.missing [0] 0)

end HostReplayProbe
