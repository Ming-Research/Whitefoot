import Fixtures.ProgramSource
import Whitefoot.Interpreter
import Whitefoot.ReadProgram.RowInputs

namespace Kernel.ReadProgram.Fixtures.HostProbe

open Modules.Fixtures.Forms (inputOf mainFile libFile)
open Prelude

def sample (body : String) : SourceProgram :=
  let std := Modules.Reader.stdDir
  let face := (include_str "../../lib/std/process/module.wfm").splitOn "\n"
  let decls := face.filter fun l => l.startsWith "public fn exit_status(" ||
    l.startsWith "public opaque nocopy struct ExitStatus "
  inputOf (.bundle [mainFile]) [[], std, std ++ ["process"], std ++ ["text"]]
    [(mainFile, body), ((std, "modules.wfg"), "pkg::text: [];\npkg::process: [];\n"),
     (libFile "text" "module.wfm", include_str "../../lib/std/text/module.wfm"),
     (libFile "process" "module.wfm", String.intercalate "\n}\n" decls ++ "\n")]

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

def showValue : Held → Nat
  | .owned (.agg false k .nil) => k
  | .owned (.int _ _ x) => x.toNat
  | _ => 99

abbrev Pt := CallPoint SourcePt

def walk (c : LinkedCode SourcePt) (probe : LinkedCode SourcePt) (env : Env) :
    Nat → Machine Pt → List Nat → String
  | 0, _, _ => "fuel"
  | n+1, m, seen => Id.run do
    if let some [h] := m.ended then return s!"{seen} -> {showValue h}"
    let some st := m.strands.head? | return "strand"
    let some f := st.frames.head? | return "frame"
    let mut observations := seen
    if st.pending.isEmpty then
      if let .ok _ _ (.host _ vs _ _ _ _) := execRow st.reach (Code.rowAt c f.point f.act) m.store [] then
        let .ok s _ (.call _ args _ _) := execRow st.reach (Code.rowAt probe f.point f.act) m.store []
          | return "capture"
        let some (_, h) := args.head? | return "missing"
        let v := match h with
          | .ref p _ => ((s.get? (st.reached p)).map showValue).getD 98
          | _ => showValue h
        observations := seen ++ [vs.length, v]
    let some next := Kernel.pick c env m | return s!"stop {reprStr (stopsOf c env m)} after {observations}"
    return walk c probe env n next observations

def attempt (isText tag : Bool) : String := Id.run do
  let src := sample (if isText then strings else statuses)
  let b := builtOf given src
  let o := outerOf b
  let sel := selectedOf b
  let left := (unreadSource given src ++ o.unread ++ sel.unread).map (·.form)
  if left != [] then return s!"unread {reprStr left}"
  let prm := rowInputs b o sel
  let capture := { prm with target := fun caller i => (prm.target caller i).map fun t =>
    { t with kind := .supplied { fn := t.name, pos := [] } } }
  let answer := fun (k : Nat) =>
    let a := mark (if tag then k + 1 else 0)
    if !isText then a else if k < 2 then Owned.agg false okTag (.full a .nil)
    else .int 64 false (if k == 2 then 4 else 5)
  let env : Env := { inputs := { hostOutcome := fun _ k => .owned (answer k) } }
  let some c := LinkedCode.ofSource b.inv env.inputs prm b.source posInfo [] (o.names b)
    | return "no link"
  let probe := { c with source := sourceRowWith linkPoint capture b.source posInfo }
  let start : EntryStart := { args := if isText then [("args", .owned (mark 0))] else [] }
  return walk c probe env 100 (Machine.startAt (Code.entry c) [] start) []

#eval show IO Unit from do
  let results := [(false, false), (false, true), (true, false), (true, true)].map fun x => attempt x.1 x.2
  unless results == ["[1, 3, 1, 7] -> 0", "[1, 3, 1, 7] -> 1", "[1, 0, 1, 0, 0, 0, 0, 0] -> 5", "[1, 0, 1, 0, 0, 2, 0, 1] -> 5"] do
    throw <| IO.userError (reprStr results)

end Kernel.ReadProgram.Fixtures.HostProbe
