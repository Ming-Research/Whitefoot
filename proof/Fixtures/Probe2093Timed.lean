import Lean

/-! `#timed` stands in for `#guard` while #2093 is written: it prints a check that fails, is slow
or does not end, and goes on. Removed before the change is handed in. -/

namespace Probe2093

/-- The answer of a check within a time, in milliseconds, with the time it took. -/
def within (limit : Nat) (f : Unit → Bool) : IO (Option Bool × Nat) := do
  let t0 ← IO.monoMsNow
  let task ← IO.asTask (IO.lazyPure f) .dedicated
  let mut spent := 0
  while spent < limit do
    if ← IO.hasFinished task then break
    IO.sleep 5
    spent := (← IO.monoMsNow) - t0
  if ← IO.hasFinished task then
    match task.get with
    | .ok b => return (some b, (← IO.monoMsNow) - t0)
    | .error e => throw e
  else return (none, spent)

def report (text : String) (f : Unit → Bool) : IO Unit := do
  let (r, ms) ← within 20000 f
  let text := String.ofList ((text.toList.map fun c => if c == '\n' then ' ' else c).take 300)
  match r with
  | some true => if ms > 4000 then IO.println s!"SLOW {ms} ms: {text}"
  | some false => IO.println s!"FALSE {ms} ms: {text}"
  | none => IO.println s!"OPEN after {ms} ms: {text}"

end Probe2093

open Lean in
syntax "#timed " term : command
open Lean in
macro_rules
  | `(#timed $t) => do
    let text := t.raw.reprint.getD ""
    `(#eval Probe2093.report $(quote text) (fun _ => decide ($t)))
