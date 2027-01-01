import Whitefoot.SafetyProof.SourceFirst
import Fixtures.ParallelRuntime
import Fixtures.EntryArguments

namespace Probe.Review2358Ordinary
open Kernel Kernel.MemberEntry Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def twoCalls := modules
  "fn run() -> result: u64 pure {\n  let x = pkg::a::probe();\n  let y = pkg::a::probe();\n  return y;\n}\n"
  "public fn probe() -> result: u64 pure doc \"Asks.\";\n" "" "" ""

def division (n : String) := ParallelRuntime.prog ("  let x = " ++ n ++ "_u64;\n  let y = 12_u64 / x;\n")
def independent (n : String) := ParallelRuntime.prog ("  let x = 7_u64;\n  let y = 12_u64 / " ++ n ++ "_u64;\n")

def par : Env := {overlap := fun _ _ => true}
def trial (src : SourceProgram) := do
  let (r : Parallel) ← (readParallel given src).toOption
  let code : Started SiteCode := ⟨r.code, {}, EntryStart.formed_empty⟩
  let m := Machine.start code
  let view := r.views (Code.entry code)
  let b ← stepBy code par m []
  let first : Nat → String := fun (i : Nat) => Id.run do
    let some child := b.strand? [i] | return "absent"
    let [f] := child.frames | return "frames"
    match execRow child.reach (Code.rowAt code f.point f.act) b.store [] with
    | .ok _ _ (.host _ _ false _ _ _) =>
       let some fn := r.code.base.source.fn? f.point.fn | return "caller"
       let some pi := posInfo fn f.point.pos | return "position"
       let some e := hostExpression r.code.base.params r.code.base.source f.point pi | return "expression"
       let some (t,_) := instanceOf? r.code.base.params r.code.base.source f.point.fn none e | return "instance"
       let [.node "call" ck] := e.kids | return "call"
       let some tok := (ck.find? (fun (c : Tree) => c.prod == "callee")).bind (fun c => c.tokens.head?) | return "token"
       let .host _ _ false := t.kind | return "kind"
       return "host " ++ toString tok.start
    | .ok .. => return "ok"
    | .stuck why => return why
  return (r.unread.length, r.code.sites.map (fun (s : SourceSite) => (s.fn,s.first,s.count)),
    view.permits r.judges, [0,1].map (fun i => r.judges.obligations (view.member i) matches .proved),
    [0,1].map first, [0,1].map fun i => (stepBy code par.solo b [i]).isSome)

def twoLiteralCalls := modules
  "fn run() -> result: u64 pure {\n  let x = pkg::a::probe(p: 1_u64);\n  let y = pkg::a::probe(p: 2_u64);\n  return y;\n}\n"
  "public fn probe(p: u64) -> result: u64 pure doc \"Asks.\";\n" "" "" ""

def inspectCalls (src : SourceProgram) := do
  let (r : Parallel) ← (readParallel given src).toOption
  let prm := r.code.base.params
  let fs := r.code.base.source
  let name := (Code.entry r.code).fn
  let fn ← fs.fn? name
  let find := fun (i : Nat) => do
    let pt : SourcePt := {fn := name, pos := [i]}
    let pi ← posInfo fn pt.pos
    let e ← hostExpression prm fs pt pi
    let [.node "call" ck] := e.kids | none
    let (target,_) ← instanceOf? prm fs name none e
    let tok ← (ck.find? (fun (k : Tree) => k.prod == "callee")).bind (fun c => c.tokens.head?)
    let .host host _ false := target.kind | none
    let .ok _ _ (.host actual _ false _ _ _) := execRow {} (Code.rowAt r.code.base pt ([],0)) {} [] | none
    return (tok.start, host == actual, (prm.target name tok.start).any (fun (t : CallTarget) => t.name == target.name),
      (prm.target "another" tok.start).isNone)
  return (name, r.unread.length, r.outer.calls.length, [0,1].map find)


def nested (src : SourceProgram) := do
  let (r : Parallel) ← (readParallel given src).toOption
  let code : Started SiteCode := ⟨r.code, {}, EntryStart.formed_empty⟩
  let mut m := Machine.start code
  let mut ls := []
  for _ in [:18] do
    let some st := m.strands.find? (fun (st : Strand SourcePt) => st.pending.isEmpty && (st.mode matches .run) && !st.frames.isEmpty) | break
    let some n := stepBy code par m st.id | break
    for child in n.strands do
      if (m.strand? child.id).isNone then
        if let [f] := child.frames then
          ls := (child.id, f.point.pos, (stepBy code par.solo n child.id).isSome) :: ls
    m := n
  return ls.reverse

end Probe.Review2358Ordinary
namespace Probe.Review2358Ordinary
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard inspectCalls twoCalls == some ("main", 0, 2, [some (1202, true, true, true), some (1992, true, true, true)])
#guard inspectCalls twoLiteralCalls == some ("main", 0, 2, [some (1448, true, true, true), some (2683, true, true, true)])
#guard [division "0",division "3",independent "0"].all fun p =>
  (trial p).any fun (unread,sites,_,_,states,steps) =>
    unread == 0 && sites.isEmpty && states == ["absent","absent"] && steps == [false,false]
#guard trial (independent "3") == some (0,[("main",[0],2)],true,[true,true],["ok","ok"],[true,true])

def statements := modules
  "fn run() -> result: unit pure {\n  pkg::a::probe();\n  pkg::a::probe();\n  return unit;\n}\n"
  "public fn probe() -> result: unit pure doc \"Asks.\";\n" "" "" ""
end Probe.Review2358Ordinary
namespace Probe.Review2358Ordinary
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
#guard inspectCalls statements == some ("main", 0, 2, [some (792, true, true, true), some (1233, true, true, true)])
-- Two calls of a function the program only declares overlap by its declared row.
#guard [twoCalls,twoLiteralCalls,statements].map trial ==
  [["host 1202","host 1992"],["host 1448","host 2683"],["host 792","host 1233"]].map fun calls =>
    some (0,[("main",[0],2)],true,[true,true],calls,[true,true])
#guard (nested ParallelLaws.times).any fun xs =>
  xs.length == 6 && xs.all (fun (_,_,ok) => ok) && xs.contains ([0,1],[0,0,1],true)
#guard (nested ParallelRuntime.inner).any fun xs =>
  xs.length == 14 && xs.all (fun (_,_,ok) => ok) && xs.contains ([1,1,1],[0,0,0,0,1],true)
end Probe.Review2358Ordinary

namespace Probe.Review2358Ordinary
open Kernel Kernel.MemberEntry Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def rowCheck (n : String) := do
  let (r : Parallel) ← (readParallel given (independent n)).toOption
  let f ← r.code.base.source.fn? "main"
  let s : SourceSite := {fn := "main", first := [0], count := 2}
  let m : SoloMember := .statement [0] [1]
  let ctx := MemberEntry.context r.code s f m
  let code := soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])
  let derive := siteDerivationFor ctx.src code
  let mut rows := []
  for (p, st, acts) in siteEdges code (siteStatesOf code derive) do
    if !m.holds f.name p then continue
    let some entry := st | continue
    for (here, a) in siteInputsFor entry acts (fun a =>
        (a matches .row .. | .formRange .. | .slice ..) || a.place?.any (fun (x : ActPath) => !x.path.subscripts.isEmpty)) do
      if let .row _ op args _ := a then
        let occ := readOccurrence (σ := siteStateSetting ctx.src) MT.ownedTy? here op args
        rows := (p.pos,(rowKeyParts op).1,args.length,occ.isSome,here.WellFormed,
          (siteFaults (siteStateParams ctx.src ctx.prm) derive st acts).isEmpty) :: rows
  return (ctx.proved,ctx.owesNothing,rows)

end Probe.Review2358Ordinary

namespace Probe.Review2358Ordinary
#guard rowCheck "3" == some (true, false, [([1], "/", 2, true, true, true)])
#guard rowCheck "0" == some (false, false, [([1], "/", 2, true, true, false)])
end Probe.Review2358Ordinary

namespace Probe.Review2358Ordinary
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures OwnFixture.EntryArguments

def refs (second : String) := bundle ("fn main(a: &u64, b: &u64) -> result: unit reads(a), reads(b) {\n  let x = a^;\n  let y = " ++ second ++ "^;\n  return unit;\n}\n")

def received : EntryStart := {
  args := passes "a" (lent "i") ++ passes "b" (lent "j"),
  caller := [("i",.int 64 false 11), ("j",.int 64 false 23)]}

theorem formed : received.Formed := formed_of_check (by decide +kernel)

def saved (second : String) := do
  let (r : Parallel) ← (readParallel given (refs second)).toOption
  let code : Started SiteCode := ⟨r.code, received, formed⟩
  let m := Machine.start code
  let before ← stepBy code par m []
  let st ← before.strand? []
  let f ← st.frames.head?
  let after ← stepBy code par before []
  let mut results := []
  for i in [0,1] do
    let child ← after.strand? [i]
    let top ← child.frames.head?
    let .ok t events _ := execRow child.reach (Code.rowAt code top.point top.act) after.store [] | none
    let accesses := RowEvent.accesses events
    let a ← accesses.getLast?
    let some (.owned (.int _ _ n)) := t.get? a.place | none
    results := (n, (stepBy code par.solo after [i]).isSome) :: results
  return (r.unread.length,f.point.refs.map (fun (x : String × Held) => x.1),
    (r.views f.point).permits r.judges,results.reverse)

#guard saved "b" == some (0, ["a","b"], true, [(11,true),(23,true)])
#guard saved "a" == some (0, ["a"], true, [(11,true),(11,true)])
end Probe.Review2358Ordinary
