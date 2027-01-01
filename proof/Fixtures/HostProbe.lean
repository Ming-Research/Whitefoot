import Fixtures.HostSteps
import Whitefoot.Host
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

namespace Kernel.ReadProgram.Fixtures.HostProbe

open Modules.Fixtures.Forms (inputOf mainFile libFile)
open Prelude

def fromCase (text : String) : SourceProgram :=
  let std := Modules.Reader.stdDir
  let faces := [("time", include_str "../../lib/std/time/module.wfm"),
                ("io", include_str "../../lib/std/io/module.wfm"),
                ("text", include_str "../../lib/std/text/module.wfm"),
                ("fs", include_str "../../lib/std/fs/module.wfm"),
                ("net", include_str "../../lib/std/net/module.wfm"),
                ("process", include_str "../../lib/std/process/module.wfm")]
  let graph := String.intercalate "\n" (((include_str "../../lib/std/modules.wfg").splitOn "\n").take 6) ++ "\n"
  inputOf (.bundle [mainFile]) ([[], std] ++ faces.map fun p => std ++ [p.1])
    ([(mainFile, text),
      ((std, "modules.wfg"), graph)] ++ faces.map fun p => (libFile p.1 "module.wfm", p.2))

def caseSrc := fromCase (include_str "../../tests/conformance/cases/run-sysarg-count-and-get.wf")

def pack (xs : List Owned) (k : Nat := 0) := Owned.agg false k (Parts.ofList (xs.map some))

def inputs (tag : Bool) : EntryStart :=
  let h (k : Nat) := mark (if tag then k else 0)
  let a := pack [h 1, .int 64 false 1, pack [h 2, h 3], h 4, h 5, h 6, h 7, h 8, h 9,
    h 10, h 11, pack [h 12] 1, pack [.int 64 false 100] 1, h 13]
  { args := [("inputs", .owned a)] }

def reply (tag : Bool) (argv : List String) (name : String) (vs : List Owned) : Option Held := do
  let h (k : Nat) := mark (if tag then k else 0)
  match name, vs with
  | "close_directory_write", [d] => guard (d == h 3); return .owned (pack [.unit] okTag)
  | "close_directory", [d] => guard (d == h 2); return .owned (pack [.unit] okTag)
  | "args_count", [] => return .owned (.int 64 false argv.length)
  | "arg_get", [.int 64 false i] =>
    if argv[i.toNat]?.isSome then return .owned (pack [h (20+i.toNat)] okTag)
    else return .owned (pack [mark 0] errTag)
  | "exit_status", [.int 8 false i] => return .owned (h (100+i.toNat))
  | _, _ => none

def drive (c obs : LinkedCode SourcePt) (b : Built) (argv : List String) :
    Nat → Machine Pt → Machine Pt → List (String × Nat) → String
  | 0, _, _, _ => "fuel"
  | n+1, m, r, seen => Id.run do
    if let some [h] := m.ended then
      if r.ended != some [.owned (mark 0)] then return "not erased"
      return s!"{seen} -> {showValue h} effects {m.hostDone}"
    let some st := m.strands.head? | return "strand"
    let some f := st.frames.head? | return "frame"
    let mut observed := seen
    let mut x := Held.owned .unit
    let mut y := Held.owned .unit
    let mut idx := 0
    if st.pending.isEmpty then
      if let .run := st.mode then
        if let .ok _ _ (.host fn vs _ _ _ _) := execRow st.reach (Code.rowAt c f.point f.act) m.store [] then
          let some callee := b.callable? fn | return s!"unknown {fn}"
          let name := callee.inst.fn.name
          let .ok s _ (.call _ args _ _) := execRow st.reach (Code.rowAt obs f.point f.act) m.store []
            | return "capture"
          let arg := match args.head? with
            | some (_, .ref p _) => ((s.get? (st.reached p)).map showValue).getD 98
            | some (_, h) => showValue h
            | _ => 99
          observed := seen ++ [(name, arg)]
          let some z := reply true argv name vs | return s!"response {observed}"
          x := z
          let some sr := r.strands.head? | return "lost"
          let .ok _ _ (.host fn' vs' _ _ _ _) := execRow sr.reach (Code.rowAt c f.point f.act) r.store []
            | return "no host"
          if fn != fn' then return "different functions"
          let some z' := reply false argv name vs' | return "projection"
          y := z'
          idx := (m.counts st.origin).hostCalls
    if let .host k _ _ _ none := st.mode then
      idx := k
      x := .owned (pack [.unit] okTag)
      y := x
    let env (v : Held) : Env := { inputs := { hostOutcome := fun o k => if o == [] && k == idx then v else .owned .unit } }
    let some next := Kernel.pick c (env x) m | return s!"stop {reprStr (stopsOf c (env x) m)} after {observed}"
    let some again := Kernel.pick c (env y) r | return "erased stop"
    if next.hostDone != again.hostDone || next.trace.size != again.trace.size then return "different steps"
    return drive c obs b argv n next again observed

def actual : String := Id.run do
  let b := builtOf given caseSrc
  let o := outerOf b
  let sel := selectedOf b
  let left := (unreadSource given caseSrc ++ o.unread ++ sel.unread).map (·.form)
  if left != [] then return s!"unread {reprStr (left.take 6)}"
  let prm := rowInputs b o sel
  let capture := { prm with target := fun caller i => (prm.target caller i).map fun t =>
    { t with kind := .supplied { fn := t.name, pos := [] } } }
  let some c := LinkedCode.ofSource b.inv {} prm b.source posInfo [] (o.names b) | return "no link"
  let probe := { c with source := sourceRowWith linkPoint capture b.source posInfo }
  let start := fun tag => Machine.startAt (Code.entry c) [] (inputs tag)
  return String.intercalate " / " ([["case","alpha","beta"],["case","alpha"]].map fun args =>
    drive c probe b args 180 (start true) (start false) [])

#eval show IO Unit from do
  let s := actual
  unless s.endsWith "-> 110 effects 9" && s.contains "-> 100 effects 12" do
    throw <| IO.userError s

end Kernel.ReadProgram.Fixtures.HostProbe

namespace Kernel.ReadProgram.Fixtures.HostProbe
open Prelude

def costCheck : Bool := Id.run do
  let some m := (Owned.emptyMap 1).setAt [Layout.slots, Sparse.index [97]]
    (some (.agg false 1 (.full (.int 8 false 42) .nil))) | return false
  let base : MapInputs := {}
  let paid := { base with cost := fun _ fresh =>
    if fresh.isEmpty then {} else { required := [8], moves := [.acquire 8] } }
  let some (a, .next 0) := base.scan m 0 (2^64) (some 0) {} | return false
  let some (b, .needs 8) := paid.scan m 0 (2^64) (some 0) {} | return false
  let some (z, .next 0) := paid.scan m 0 (2^64) (some 8) {} | return false
  return a.keys == [[97]] && a.bytes == 0 && b.keys.isEmpty && z.keys == a.keys && z.bytes == 8

#guard costCheck

def gap (s : String) : String :=
  let src := fromCase s
  let b := builtOf given src
  let o := outerOf b
  let unread := (unreadSource given src ++ o.unread ++ (selectedOf b).unread).map (·.form)
  let cancels := o.calls.filterMap fun call => call.called.getRight?.map (·.inst.fn.name)
  s!"unread {reprStr (unread.take 6)} host {reprStr (cancels.filter fun n => n.contains "cancel")}"



def gapRead := gap (include_str "../../tests/conformance/cases/run-sysout-redirect-same-sink-order.wf")
def gapTime := gap (include_str "../../tests/conformance/cases/systime-run-deadline-ends-accept.wf")

#eval show IO Unit from do
  let tc := executionCells (builtOf given caseSrc).inv {}
  let t := fun name => Ty.named (.host name) [] [] []
  for name in ["std::process::ExitStatus", "std::text::HostString"] do
    unless fitsTy tc (t name) (mark 0) && !fitsTy tc (t name) (mark 1) &&
        !fitsTy tc (t name) (pack [.int 8 false 1]) do throw <| IO.userError ("fit " ++ name)
  IO.println ("WF2466 redirect " ++ gapRead ++ " deadline " ++ gapTime)
  unless gapRead.contains "cancel_never" && gapTime.contains "cancel_never" do
    throw <| IO.userError (gapRead ++ " / " ++ gapTime)

end Kernel.ReadProgram.Fixtures.HostProbe

namespace HostReplayProbe
open Kernel Probe

def steps : Script := ⟨[[
  fun a => .write (v a "slot") (.owned (u8 0)) (.finish (.host "first" [] false (v a "x") [v a "slot"] (0,1))),
  fun a => .finish (.host "second" [] true (v a "y") [v a "slot"] (0,2)),
  fun a => .read (v a "slot") fun h => match h with
    | .owned x => .finish (.ret [x])
    | _ => .outside "slot"
]]⟩

abbrev Answer := StrandId × Nat × List Held
def replies : List Answer := [([],0,[.owned (u8 65)]), ([],1,[.owned (u8 66)])]
def schedule : List StepSource := [.strand [], .strand [], .host [], .strand [], .strand []]
def order : List StrandId := List.replicate 5 []

def replay (rows : List Answer) (origins : List StrandId) : Option (Machine Pt) := do
  let env : Env := { inputs := { hostOrder := origins, hostWrites := fun o k =>
    ((rows.find? fun r => r.1 == o && r.2.1 == k).map (·.2.2)).getD [] } }
  let ms ← HostSteps.alongFrom steps env schedule [Machine.start steps]
  ms.head?

def consumed (rows : List Answer) (origins : List StrandId) : Bool := Id.run do
  let some m := replay rows origins | return false
  let es := history m.trace
  let used := es.filterMap fun e => match e.kind with
    | .hostNow _ _ k _ ws _ | .hostProduce k _ ws => some (e.origin, k, ws)
    | _ => none
  return m.ended == some [.owned (u8 66)] && wellFormedFrom [] [] [] false es &&
    es.map (·.origin) == origins && used == rows

def extra := replies.map fun r => (r.1, r.2.1, r.2.2 ++ [.owned (u8 88)])
#guard consumed replies order
#guard !consumed replies.reverse order
#guard !consumed replies.tail order
#guard !consumed (([1],0,[.owned (u8 65)]) :: replies.tail) order
#guard !consumed (([],2,[.owned (u8 65)]) :: replies.tail) order
#guard !consumed replies order.tail
#guard !consumed extra order
#guard match replay replies order, replay extra order.tail with
  | some a, some b => a.trace == b.trace && a.ended == b.ended
  | _, _ => false

end HostReplayProbe
