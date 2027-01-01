import Fixtures.CaseSources
import Fixtures.HostProcess
import Fixtures.SourceInvocation

/-! # One run case, from its bytes to its exit status

The source, the library and the reading are those of the source comparison.
The expected exit reaches the last comparison alone. -/

namespace Kernel.HostReplay.Cases
open ReadProgram

inductive Stage where
  | source | reading | linking | execution | replay | exit
  deriving BEq, Repr

def Stage.name : Stage → String
  | .source => "source" | .reading => "reading" | .linking => "linking"
  | .execution => "execution" | .replay => "replay" | .exit => "exit"

/-- The record replays without the host by `verify` on the invocation. -/
structure Result where
  id : String
  source : String
  failure : Option (Stage × String) := none
  run : Option (Invocation × Frozen) := none
  reading : Nat := 0
  running : Nat := 0

/-- A bundle starts at its `main`, a graph at the entry it names `main`, as
the native comparison builds it. -/
def entry (p : SourceProgram) : Except String (Option Modules.DeclRef) := do
  let .graph root := p.main | return none
  let graphs ← CaseSources.graphs p
  let some e := (graphs.graphAt root).entries.find? (·.name == "main") | throw "no entry named main"
  return some (Modules.entryFunction root e)

def read (id : String) (p : SourceProgram) (arrange : Conformance.Arrangement) :
    Except String Invocation := do
  let fn ← entry p
  let reading ← (readParallel (ReadProgram.inputs p fn 64) p).mapError fun errors =>
    s!"{errors.length} unread bodies: {reprStr (errors.take 4)}"
  unless reading.unread.isEmpty do
    throw s!"{reading.unread.length} unread: {reprStr (reading.unread.take 4)}"
  Invocation.ofReading id reading arrange

/-- Run and replay a case. Nothing here reads what the case expects. -/
def observe (host : String) (library : CaseSources.Files) (id source : String)
    (arrange : Conformance.Arrangement) (limit : Nat) : IO Result := do
  let result : Result := { id, source }
  let start ← IO.monoMsNow
  let failed := fun (r : Result) stage (e : IO.Error) => { r with failure := some (stage, e.toString) }
  match ← (CaseSources.read s!"../{source}").toBaseIO with
  | .error e => return failed result .source e
  | .ok files =>
    match read id (CaseSources.program files library) arrange with
    | .error why => return { result with failure := some (.reading, why), reading := (← IO.monoMsNow) - start }
    | .ok inv =>
      let middle ← IO.monoMsNow
      let result := { result with reading := middle - start }
      if let .error why := inv.prepare inv.inputs then
        return { result with failure := some (.linking, why) }
      match ← (Native.run host inv limit).toBaseIO with
      | .error e => return failed result .execution e
      | .ok record =>
        let result := { result with run := some (inv, record) }
        let replayed ← (verify inv record).toBaseIO
        let result := { result with running := (← IO.monoMsNow) - middle }
        match replayed with
        | .error e => return failed result .replay e
        | .ok _ => return result

def compare (c : Conformance.Case) (r : Result) : Result :=
  match r.failure, r.run, c.exit with
  | none, some (_, record), some expected =>
    match compareExit c.id expected record with
    | .ok _ => r
    | .error why => { r with failure := some (.exit, why) }
  | none, _, _ => { r with failure := some (.exit, "nothing to compare") }
  | some _, _, _ => r

def Result.json (r : Result) : Lean.Json :=
  let counts := match r.run with
    | none => []
    | some (_, f) => [("exit", Lean.toJson f.exit.toNat), ("steps", Lean.toJson f.steps),
        ("repeated", Lean.toJson f.repeated), ("calls", Lean.toJson f.observed.calls.length),
        ("replies", Lean.toJson f.answers.size)]
  Lean.Json.mkObj ([("id", Lean.toJson r.id), ("source", Lean.toJson r.source),
    ("result", Lean.toJson ((r.failure.map (·.1.name)).getD "passed"))] ++
    (r.failure.toList.map fun f => ("why", Lean.toJson f.2)) ++ counts ++
    [("reading_ms", Lean.toJson r.reading), ("running_ms", Lean.toJson r.running)])

end Kernel.HostReplay.Cases
