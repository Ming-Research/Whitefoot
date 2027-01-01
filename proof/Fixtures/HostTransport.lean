import Fixtures.HostTracking
import Fixtures.HostRunSource

namespace Kernel.ReadProgram.Fixtures.HostTransport
open Prelude HostReplay
def statuses := "fn main() -> status: std::process::ExitStatus pure {
  let a = std::process::exit_status(code: 3_u8);
  let b = std::process::exit_status(code: 7_u8);
  return move a;
}
"

def strings := "fn main(args: std::text::Args) -> n: u64 pure {
  match std::text::arg_get(args: &args, position: 1_u64) {
    Ok(value: a) => {
      match std::text::arg_get(args: &args, position: 2_u64) {
        Ok(value: b) => {
          let x = move a;
          let y = std::text::host_bytes_len(value: &b);
          let z = std::text::host_bytes_len(value: &x);
          return z;
        }
        Err(error: e) => {
          return 0_u64;
        }
      }
    }
    Err(error: e) => {
      return 0_u64;
    }
  }
}
"

def mark (k : Nat) : Owned := .agg false k .nil

abbrev Pt := CallPoint SourcePt

def nameOf : Pt → Option String
  | .source p => some p.fn
  | _ => none

def prepare (src : SourceProgram) (inputs : Inputs) :
    Except String (Built × LinkedCode SourcePt × LinkedCode SourcePt) := do
  let b := builtOf given src
  let o := outerOf b
  let sel := selectedOf b
  let left := (unreadSource given src ++ o.unread ++ sel.unread).map (·.form)
  unless left.isEmpty do throw s!"unread {reprStr (left.take 6)}"
  let prm := rowInputs b o sel
  let some c := LinkedCode.ofSource b.inv inputs prm b.source posInfo [] (o.names b)
    | throw "missing linked code"
  return (b, c, { c with source := sourceRowWith linkPoint (captureParams prm) b.source posInfo })

def observe (text : String) (start : EntryStart) (outcomes : List Owned) :
    Except String (List (Request Pt) × List Held × Nat) := do
  let env : Env := { inputs := { hostOutcome := fun _ k => .owned (outcomes[k]?.getD .unit) } }
  let (b, c, probe) ← prepare (HostRunSource.fromCase text) env.inputs
  let mut m := Machine.startAt (Code.entry c) (Code.consts c) start
  let mut requests := []
  for i in [:100] do
    if let some result := m.ended then
      unless requests.length == outcomes.length do throw "unused outcomes"
      return (requests.reverse, result, i)
    if let some r ← request b c probe nameOf m (.strand []) then
      unless r.origin == [] && r.call == requests.length && !r.waits && r.call < outcomes.length do
        throw "unexpected call"
      requests := r :: requests
    let some next := stepAt c env m (.strand []) | throw "stopped"
    m := next
  throw "unfinished"

private def frozen (src : SourceProgram) (start : EntryStart) (marked : Option EntryStart)
    (answers : List Owned) (steps : Nat) (saved : Option (Observed Pt)) :
    Except String (Recorded Pt) := do
  let inputs : Inputs := { hostOrder := List.replicate (answers.length + 1) [] }
  let (b, c, probe) ← prepare src inputs
  let beginAt := fun s => Machine.startAt (Code.entry c) (Code.consts c) s
  let replies := answers.zipIdx.map fun (v, k) => Reply.mk [] k (.owned v) []
  traceRun b c probe nameOf (beginAt start) (marked.map beginAt) inputs
    (List.replicate steps (.strand [])) replies saved

private def expectError (result : Except String (Recorded Pt)) (why : String) : Except String Unit := do
  match result with
  | .error e => unless e == why do throw s!"expected {why}, got {e}"
  | .ok _ => throw s!"missed {why}"

def check : Except String Unit := do
  let (calls, value, n) ← observe statuses {} [mark 1, mark 2]
  unless value == [.owned (mark 1)] &&
      calls.map (fun r => r.args.map (·.value)) ==
        [[.owned (.int 8 false 3)], [.owned (.int 8 false 7)]] do throw "status arguments or return"
  let statusRun := frozen (HostRunSource.fromCase statuses) {} none [labelled 1, labelled 2] n
  let run ← statusRun none
  let again ← statusRun (some run.observed)
  unless again.observed.returned == [.owned (labelled 1)] && run.steps == n &&
      again.repeated == run.repeated && run.repeated > 0 && run.repeated ≤ n do
    throw "status replay"
  expectError (statusRun (some { run.observed with returned := [.owned (labelled 2)] }))
    "returned source mismatch"
  let str := fun k => Owned.agg false okTag (.full (mark k) .nil)
  let len := Owned.int 64 false 4
  let (calls, result, steps) ← observe strings { args := [("args", .owned (mark 3))] }
    [str 1, str 2, len, len]
  let reads := (calls.drop 2).map fun r =>
    r.args.flatMap fun a => a.contents.map Prod.snd
  unless reads == [[some (.owned (mark 2))], [some (.owned (mark 1))]] &&
      result == [.owned len] do throw "borrow order"

  let arg := fun v => EntryStart.mk [("args", .owned v)] [] []
  let answer := fun k => Owned.agg false okTag (.full (labelled k) .nil)
  let textRun := frozen (HostRunSource.fromCase strings) (arg (mark 0)) (some (arg (labelled 3)))
    [answer 1, answer 2, len, len] steps
  let seen ← textRun none
  let verified ← textRun (some seen.observed)
  unless verified.repeated == steps && seen.repeated == steps do throw "entry tracking"
  let [a,b,x,y] := seen.observed.calls | throw "expected four calls"
  let swapped := [a,b,{ x with args := y.args },{ y with args := x.args }]
  expectError (textRun (some { seen.observed with calls := swapped })) "request mismatch at [] call 2"

#eval show IO Unit from do
  if let .error e := check then throw (IO.userError e)

end Kernel.ReadProgram.Fixtures.HostTransport
