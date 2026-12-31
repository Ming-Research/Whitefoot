

/-! W2173. Two questions about the assembled reader. Run after the
declarations of Fixtures.ProgramHosts.

1. Is a signed argument compared with an argument used as a position?
2. What does a member read of a direct host call before and after the
   real declarations are linked into the reader's source? -/

namespace Probe2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)
local instance : DecidableEq Ty := Ty.decEq

def mixed (row : String) := bundle ("fn pick(x: i64, y: u64, a: &Array<u64, 4>) -> result: u64 reads(a[y]) contract {
  requires y < 4_u64;
} {
  return a^[y];
}

fn main(a: &Array<u64, 4>) -> result: u64 " ++ row ++ " {
  let n = pick(x: -1_i64, y: 0_u64, a: a);
  return n;
}
")

/-- At each mapped node of a function: the final answer to `<` for a
negative literal argument and the literal zero, and whether the second
symbol is the offset of a path the node contributes. -/
def mixedRows (p : SourceProgram) : List (Nat × Nat × Bool × Bool) := Id.run do
  let r := project (inputs p none 64) p
  let ps := r.calls.points
  let mut out := []
  for ((name,part),i) in ps.bodies.parts.zipIdx do
    let some part := part | continue
    let some f := r.built.source.fn? name | continue
    let some written := recordBody r.built f | continue
    let some bd := r.built.boundary? written.caller | continue
    let ins := ps.inputs r.built r.outer r.input written part bd i
    for j in [:part.body.nodes.length] do
      unless mapped p i j do continue
      let ints := (ins.facts j).terms.filterMap fun (k,t) => match t with
        | .lit _ _ z => some (k,z)
        | _ => none
      let o := r.calls.nodeStates name j
      let used := ((r.calls.readings.lookup name).map (·.view.contributes j)).getD [] |>.flatMap fun a =>
        match o.resolve a.path with
        | some (.path ⟨_,steps⟩) => steps.flatMap StepR.syms
        | _ => []
      for (x,m) in ints do
        for (y,n) in ints do
          if m < 0 && n == 0 then
            out := (i,j,r.proves i j (.lt x y),used.contains y) :: out
  return out

#eval ["reads(a)","reads(a[0_u64])"].map fun row => (checksPass (R (mixed row)) (mixed row), mixedRows (mixed row))

def shown : Term → String
  | .lit _ _ z => toString z
  | .name x => x
  | _ => "other"

/-- The symbols at which the first call's own accesses select a slot,
beside the terms of its value arguments. A call contributes its accesses
through its site, apart from `contributes`. -/
def callSymbols (p : SourceProgram) : List (String × List String × List (String × String)) := Id.run do
  let r := project (inputs p none 64) p
  let ps := r.calls.points
  let mut out := []
  for ((name,part),i) in ps.bodies.parts.zipIdx do
    let some part := part | continue
    let some f := r.built.source.fn? name | continue
    let some written := recordBody r.built f | continue
    let some bd := r.built.boundary? written.caller | continue
    let some rd := r.calls.readings.lookup name | continue
    let ins := ps.inputs r.built r.outer r.input written part bd i
    for j in [:part.body.nodes.length] do
      let .call site _ := rd.view.node j | continue
      let some callee := r.calls.functions.fn? site.callee | continue
      let syms := (callAccesses callee.boundary site.args).flatMap fun a =>
        match (r.calls.nodeStates name j).resolve a.access.path with
        | some (.path ⟨_,steps⟩) => steps.flatMap StepR.syms
        | _ => []
      out := (s!"{i},{j}", syms.map reprStr, (ins.facts j).terms.map fun (k,t) => (reprStr k,shown t)) :: out
  return out

#eval callSymbols (mixed "reads(a)")

/-- The declarations of the calls with no body, from the same outer
calls and the same signatures the reader gives to the machine. -/
def linkedSource (b : Built) (o : Outer) : Source :=
  let I := chapterInput b o (rowInputs b o (selectedOf b))
  let supplied := o.apps.filterMap fun (app,s) =>
    (Prelude.linkedDecl s.fn s.contract (some app.name)
      (app.consts.flatMap fun a => (Prelude.constTerm a).names)).map fun d => (s.fn.name,d)
  let hosts := (o.names b).filterMap fun (_,called) => match called with
    | .host fn _ => do
      let (sig,_,_) ← declarationOf? b o I.chapterSetting some fn.name
      let d ← Prelude.linkedDecl fn sig.contract none
      return (fn.name,d)
    | _ => none
  { b.source with linked := supplied ++ hosts }

/-- `readParallel` on the same program with the declarations linked. -/
def readLinked (g : ReadProgram.Given) (p : SourceProgram) : Except (List ReadBodies.UnreadForm) Parallel := do
  let plain := builtOf g p
  let o := outerOf plain
  let b := { plain with source := linkedSource plain o }
  let sites := programSites b o
  let calls ← readCallsChecked b o sites
  let prm := calls.points.code.base.params
  let loops := certificates g p prm
  return ⟨b, o, calls, loops, unreadSource g p ++ b.unread o (selectedOf b) ++ loops.unread ++ unreadMembers b o calls⟩

def twoClocks (second : String) :=
  let text := "fn main(clock: &std::time::Clock, other: &std::time::Clock) -> result: std::time::Instant writes(clock)" ++
    (if second == "other" then ", writes(other)" else "") ++ " {
  let x = std::time::now(clock: clock);
  let y = " ++ (if second == "" then "1_u64" else "std::time::now(clock: " ++ second ++ ")") ++ ";
  return x;
}
"
  inputOf (.bundle [mainFile])
    [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["time"]]
    [(mainFile,text),((Modules.Reader.stdDir,"modules.wfg"),"pkg::time: [];\n"),
      (libFile "time" "module.wfm",clockFace)]

/-- Linked declarations, unread forms, sites as first and count, and for
each of the first two statements whether its member is barred and how many
of its accesses have no place. -/
def member (r : Parallel) :=
  (r.code.base.source.linked.map (·.1), r.unread.map (fun u => reprStr u.form), r.code.sites.map fun s => (s.first,s.count),
    (r.code.base.source.fn? "main").toList.flatMap fun f => [0,1].map fun n =>
      let v := (MemberCtx.of r.code.base.params r.code.base.source f [] (.statement [0] [n])).view
      (v.barred r.judges, (v.accesses.filter (·.place.isNone)).length))

def before (p : SourceProgram) := (readParallel (inputs p none 64) p).toOption.map member
def after (p : SourceProgram) := (readLinked (inputs p none 64) p).toOption.map member


def kind (t : MT) : String :=
  match t with
  | .unread _ => "unread"
  | _ => (t.referent?.map reprStr).getD "no referent"

/-- Why the pair of the first two statements is or is no site. -/
def why (r : Parallel) :=
  let src := r.code.base.source
  let prm := r.code.base.params
  let d := SiteTypes.read src
  let pair : SourceSite := { fn := "main", first := [0], count := 2 }
  (d.table.isSome, d.ready "main", d.signatures.map (fun (e : String × SiteSignature) => (e.1, e.2.params.map fun (x : String × MT) => (x.1,kind x.2))),
    prm.boundaries.isSome, pair.direct src, sitePermitted prm src pair,
    (src.fn? "main").toList.flatMap fun f => [0,1].map fun n =>
      let m : SoloMember := .statement [0] [n]
      let c := MemberCtx.of prm src f [] m
      (c.proved, c.bindsReference, m.unproved prm src f (soloCode prm src f [m])))

def whyBefore (p : SourceProgram) := (readParallel (inputs p none 64) p).toOption.map why
def whyAfter (p : SourceProgram) := (readLinked (inputs p none 64) p).toOption.map why
/-- The same two statements with no call, and with no reference parameter. -/
def noCall (params : String) := bundle ("fn main(" ++ params ++ ") -> result: unit pure {
  let x = 1_u64;
  let y = 2_u64;
  return unit;
}
")
/-- A direct host call in a function whose parameters are both clocks,
returning unit, beside a source call in the place of each. -/
def unitClocks :=
  inputOf (.bundle [mainFile])
    [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["time"]]
    [(mainFile,"fn main(clock: &std::time::Clock, other: &std::time::Clock) -> result: unit writes(clock), writes(other) {
  let x = std::time::now(clock: clock);
  let y = std::time::now(clock: other);
  return unit;
}
"),((Modules.Reader.stdDir,"modules.wfg"),"pkg::time: [];\n"),
      (libFile "time" "module.wfm",clockFace)]

#eval [noCall "",noCall "a: &u64"].map fun p => (before p, whyBefore p)
#eval (whyAfter unitClocks, after unitClocks)
#eval (whyAfter (twoClocks "other"))
#eval (whyAfter (twoClocks "clock"))
#eval (whyAfter (twoClocks ""))
#eval (whyBefore (twoClocks ""))

#eval ["","other","clock"].map fun s => checksPass (R (twoClocks s)) (twoClocks s)
#eval ["","other","clock"].map fun s => before (twoClocks s)
#eval ["","other","clock"].map fun s => after (twoClocks s)

end Probe2173
