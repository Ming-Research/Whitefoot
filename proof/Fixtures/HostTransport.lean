import Fixtures.HostIdentities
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

private def statusLeaf : Leaf := ⟨[], "std::process::ExitStatus"⟩
private def statusInput (k : Nat) (code : UInt8) : Identity :=
  ⟨.result [] k, statusLeaf, k + 1, some (.status code)⟩

private def statusReplay (src : SourceProgram) (n : Nat) (records : Identities)
    (saved : Option (Observed Pt)) (reported : UInt8) : Except String (Recorded Pt) := do
  let mut ids := []
  let mut answers := #[]
  for item in records, k in [:records.length] do
    let (v, next) ← restore ids (.result [] k) (mark 0) [statusLeaf] [item]
    answers := answers.push v
    ids := next
  let run ← frozen src {} none answers.toList n saved
  let actual ← statusCode ids run.observed.returned
  unless actual == reported do throw "reported exit mismatch"
  return run

private def identityChecks : Except String Unit := do
  let a := statusInput 0 3
  let b := statusInput 1 7
  let bad : Identities → Identities → String → Except String Unit := fun prior records why => do
    match restore prior (.result [] 1) (mark 0) [statusLeaf] records with
    | .error e => unless e == why do throw s!"expected {why}, got {e}"
    | .ok _ => throw s!"missed {why}"
  bad [] [] "missing or extra identity"
  bad [a] [{ b with id := a.id }] "duplicate identity definition"
  bad [] [{ b with definition := none }] "identity used before definition"
  bad [] [{ b with leaf := ⟨[0], statusLeaf.typeName⟩ }] "wrong identity location"
  bad [] [{ b with leaf := ⟨[], "std::text::HostString"⟩ }] "wrong identity type"
  let (v, _) ← restore [a] b.source (mark 0) [statusLeaf] [{ b with id := a.id, definition := none }]
  unless v == labelled a.id do throw "lost prior identity"

def check : Except String Unit := do
  let (calls, value, n) ← observe statuses {} [mark 1, mark 2]
  unless value == [.owned (mark 1)] &&
      calls.map (fun r => r.args.map (·.value)) ==
        [[.owned (.int 8 false 3)], [.owned (.int 8 false 7)]] do throw "status arguments or return"
  identityChecks
  let statusRun := statusReplay (HostRunSource.fromCase statuses) n [statusInput 0 3, statusInput 1 7]
  let run ← statusRun none 3
  let again ← statusRun (some run.observed) 3
  unless again.observed.returned == [.owned (labelled 1)] && run.steps == n &&
      again.repeated == run.repeated && run.repeated > 0 && run.repeated ≤ n do
    throw "status replay"
  expectError (statusRun (some { run.observed with returned := [.owned (labelled 2)] }) 7)
    "returned source mismatch"
  expectError (statusRun (some run.observed) 7) "reported exit mismatch"
  let str := fun k => Owned.agg false okTag (.full (mark k) .nil)
  let len := Owned.int 64 false 4
  let (calls, result, steps) ← observe strings { args := [("args", .owned (mark 3))] }
    [str 1, str 2, len, len]
  let reads := (calls.drop 2).map fun r =>
    r.args.flatMap fun a => a.contents.map Prod.snd
  unless reads == [[some (.owned (mark 2))], [some (.owned (mark 1))]] &&
      result == [.owned len] do throw "borrow order"

  let arg := fun v => EntryStart.mk [("args", .owned v)] [] []
  let leaf : Leaf := ⟨[0], "std::text::HostString"⟩
  let item := fun k bytes => Identity.mk (.result [] k) leaf (k + 1) (some (.bytes bytes))
  let (one, ids) ← restore [] (.result [] 0) (str 0) [leaf] [item 0 [97,98,99,100]]
  let (two, _) ← restore ids (.result [] 1) (str 0) [leaf] [item 1 [101,102,103,104]]
  let textRun := frozen (HostRunSource.fromCase strings) (arg (mark 0)) (some (arg (labelled 3)))
    [one, two, len, len] steps
  let seen ← textRun none
  let verified ← textRun (some seen.observed)
  unless verified.repeated == steps && seen.repeated == steps do throw "entry tracking"
  let [a,b,x,y] := seen.observed.calls | throw "expected four calls"
  let swapped := [a,b,{ x with args := y.args },{ y with args := x.args }]
  expectError (textRun (some { seen.observed with calls := swapped })) "request mismatch at [] call 2"

#eval show IO Unit from do
  if let .error e := check then throw (IO.userError e)

end Kernel.ReadProgram.Fixtures.HostTransport
