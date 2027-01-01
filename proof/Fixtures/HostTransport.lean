import Fixtures.HostIdentities
import Whitefoot.Prelude.LinkedSites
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

abbrev Pt := SourcePt

def nameOf (p : Pt) : Option String := some p.fn

def prepare (src : SourceProgram) (inputs : Inputs) :
    Except String (Built × LinkedSites × LinkedSites) := do
  let b := builtOf given src
  let o := outerOf b
  let sel := selectedOf b
  let left := (unreadSource given src ++ o.unread ++ sel.unread).map (·.form)
  unless left.isEmpty do throw s!"unread {reprStr (left.take 6)}"
  let prm := rowInputs b o sel
  let some c := LinkedSites.ofSource b.inv inputs prm b.source (o.apps.map Prod.fst) (o.names b)
    | throw "missing linked code"
  let base := c.sites.base
  let probe := { c with sites := { c.sites with base := { base with params := captureParams base.params } } }
  return (b, c, probe)

def observe (text : String) (start : EntryStart) (outcomes : List Owned) :
    Except String (List (Request Pt) × List Held × Nat) := do
  let (b, c, probe) ← prepare (HostRunSource.fromCase text) {}
  let mut m := Machine.startAt (Code.entry c) (Code.consts c) start
  let mut requests := []
  for i in [:100] do
    if let some result := m.ended then
      unless requests.length == outcomes.length do throw "unused outcomes"
      return (requests.reverse, result, i)
    let mut env : Env := {}
    if let some r ← request b c probe nameOf m (.strand []) then
      let some v := outcomes[requests.length]? | throw "unexpected call"
      if r.waits then throw "unexpected wait"
      env := environment {} [⟨r.origin, r.call, .owned v, []⟩]
      requests := r :: requests
    let some next := stepAt c env m (.strand []) | throw "stopped"
    m := next
  throw "unfinished"

abbrev Keys := List (StrandId × Nat)

private def frozen (src : SourceProgram) (keys : Keys) (start : EntryStart) (marked : Option EntryStart)
    (answers : List Owned) (steps : Nat) (saved : Option (Observed Pt)) :
    Except String (Recorded Pt) := do
  unless answers.length == keys.length do throw "wrong reply count"
  let inputs : Inputs := { hostOrder := keys.map Prod.fst ++ [[]] }
  let (b, c, probe) ← prepare src inputs
  let beginAt := fun s => Machine.startAt (Code.entry c) (Code.consts c) s
  let replies := (answers.zip keys).map fun (v, o, k) => Reply.mk o k (.owned v) []
  traceRun b c probe nameOf (beginAt start) (marked.map beginAt) inputs
    (List.replicate steps (.strand [])) replies saved

private def expectError (result : Except String (Recorded Pt)) (why : String) : Except String Unit := do
  match result with
  | .error e => unless e == why do throw s!"expected {why}, got {e}"
  | .ok _ => throw s!"missed {why}"

private def statusLeaf : HostReplay.Leaf := ⟨[], "std::process::ExitStatus"⟩
private def statusInput (k : Nat) (code : UInt8) : Identity :=
  ⟨.result [] k, statusLeaf, k + 1, some (.status code)⟩

private def statusReplay (src : SourceProgram) (keys : Keys) (n : Nat) (records : Identities)
    (saved : Option (Observed Pt)) (reported : UInt8) : Except String (Recorded Pt) := do
  let (b, _, _) ← prepare src {}
  let tc := executionCells b.inv {}
  let mut ids := []
  let mut answers : Array Owned := #[]
  unless records.length == keys.length do throw "wrong status count"
  for item in records, (o, k) in keys do
    let ty := Ty.named (.host "std::process::ExitStatus") [] [] []
    let (v, next) ← restoreTyped tc ids (.result o k) ty (mark 0) [item]
    answers := answers.push v
    ids := next
  let run ← frozen src keys {} none answers.toList n saved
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
  let keys := calls.map fun r => (r.origin, r.call)
  let records := (keys.zip [statusInput 0 3, statusInput 1 7]).map fun ((o, k), i) =>
    { i with source := .result o k }
  let statusRun := statusReplay (HostRunSource.fromCase statuses) keys n records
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
  let leaf : HostReplay.Leaf := ⟨[0], "std::text::HostString"⟩
  let item := fun site id bytes => Identity.mk site leaf id (some (.bytes bytes))
  let keys := calls.map fun r => (r.origin, r.call)
  let (o, k) :: (p, j) :: _ := keys | throw "missing string calls"
  let firstSite := DeliverySite.result o k
  let secondSite := DeliverySite.result p j
  let (built, _, _) ← prepare (HostRunSource.fromCase strings) {}
  let some call := calls.head? | throw "no arg_get"
  let some [ty] := built.resultTypes call.fn | throw "missing arg_get result"
  let tc := executionCells built.inv {}
  let (one, ids) ← restoreTyped tc [] firstSite ty (str 0) [item firstSite 1 [97,98,99,100]]
  let (two, _) ← restoreTyped tc ids secondSite ty (str 0) [item secondSite 2 [101,102,103,104]]
  let textRun := frozen (HostRunSource.fromCase strings) keys (arg (mark 0)) (some (arg (labelled 3)))
    [one, two, len, len] steps
  let seen ← textRun none
  let verified ← textRun (some seen.observed)
  unless verified.repeated == steps && seen.repeated == steps do throw "entry tracking"
  let [a,b,x,y] := seen.observed.calls | throw "expected four calls"
  let swapped := [a,b,{ x with args := y.args },{ y with args := x.args }]
  expectError (textRun (some { seen.observed with calls := swapped })) s!"request mismatch at {x.origin} call {x.call}"

#eval show IO Unit from do
  if let .error e := check then throw (IO.userError e)

end Kernel.ReadProgram.Fixtures.HostTransport
