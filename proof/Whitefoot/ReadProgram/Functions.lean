module

public import Whitefoot.ReadProgram.Control
public import Whitefoot.ReadProgram.Unread

/-! # Chapter 9 functions and the answers at their nodes -/

@[expose] public section


namespace Kernel.ReadProgram

local instance : DecidableEq Ty := Ty.decEq

structure FunctionReading where
  view : BodyView Ty
  states : List (OverlapAt Ty)
  sites : List (Nat × Modules.Site)
  analysis : Analysis Ty

structure CallReading where
  points : Points
  functions : Prog Ty RelClause
  readings : List (String × FunctionReading)
  cells : TypeCells Ty

/-- The default is used only outside a read body. Every numbered
node receives its own state, including a node without a call. -/
def CallReading.nodeStates (c : CallReading) (name : String) (j : Nat) : OverlapAt Ty :=
  ((c.readings.lookup name).bind fun r => r.states[j]?).getD
    { tc := c.cells, opened := [], resolve := fun _ => none, pr := fun _ => false }

def RecordBody.boundaryCalls (r : RecordBody) (i : Nat) (stmt : Modules.StmtW) :
    Option (List Modules.CallW) := do
  let kinds ← stmt.calls.mapM (r.callKind i)
  return (stmt.calls.zip kinds).filterMap fun (c, k) => if k == .boundary then some c else none

/-- The call marker, the result list and the row that discards unused
results determine how many bindings the call establishes. -/
def destinations (ps : Points) (pt : SourcePt) (stmt : Modules.StmtW)
    (site : CallSite) : Nat :=
  match stmt.kind with
  | .letList xs _ => xs.length
  | .call _ =>
    if site.starts then 0 else
    match ps.code.base.source.fn? site.callee with
    | some g => if (ps.code.base.params.discarded pt g).isSome then g.results.length else 0
    | none => 1
  | _ => 1

def RecordBody.callNode (r : RecordBody) (ps : Points) (o : Outer)
    (prog : Prog Ty RelClause) (I : ChapterInput) (flow : ReferenceFacts)
    (pt : SourcePt) (i : Nat) (stmt : Modules.StmtW) (tree : Tree) (c : Modules.CallW)
    (use : CallUse) : Option (NodeView Ty) := do
  let target ← callTarget r.built o r.caller.inst c
  let callee ← boundaryOf prog target
  let site ← callAt I.cells (concreteInstance r.caller.inst) target callee c use.places.read use.places.value
  let site := { site with starts := (spawnBinding? tree).isSome || (spawnStatement? tree).isSome }
  let (tail, sole, direct) ← r.transferShape i c
  if tail then
    return .tail site (← tailAt I.cells I.partDepth flow.body use.state sole direct)
  return .call site (destinations ps pt stmt site)

/-- Data common to the statements of one source function. -/
structure FunctionReader where
  ps : Points
  b : Built
  o : Outer
  input : ChapterInput
  prog : Prog Ty RelClause
  f : SourceFn
  r : RecordBody
  part : ReadBodies.ReadBody Ty
  points : PointInputs

structure NodeReading where
  nodes : List (NodeView Ty)
  effects : List (Nat × List PathAccess) := []
  aliases : List (Nat × List (String × String)) := []
  answers : List (Nat × OverlapAt Ty) := []
  sites : List (Nat × Modules.Site) := []

structure StatementReader where
  reader : FunctionReader
  pos : SPos
  i : Nat
  stmt : Modules.StmtW
  tree : Tree
  delayed : Bool

structure CallCursor where
  out : NodeReading
  remaining : List Modules.CallW
  pending : Bool
  began : Bool := false
  last : Option Nat := none

/-- A statement's subnodes in execution order, retaining the phase even
when two return items call the same function. -/
def FunctionReader.subnodes (d : FunctionReader) (pos : SPos) : Option (List (Nat × Nat)) := do
  let phases := d.part.points.filterMap fun ((p, ph), _) => if p == pos then some ph else none
  let groups ← phases.mapM fun ph => do
    let (_, js) ← d.ps.bodies.nodesOf { fn := d.f.name, pos, phase := ph }
    return js.map (ph, ·)
  return groups.flatten

def StatementReader.point (s : StatementReader) (phase : Nat) : SourcePt :=
  { fn := s.reader.f.name, pos := s.pos, phase }

def StatementReader.prior (s : StatementReader) (j : Nat) : Option (Option Nat) := do
  let node ← s.reader.part.body.nodes[j]?
  return node.evs.findIdx? fun
    | .call .. | .update .. | .start .. => true
    | _ => false

def StatementReader.useAt (s : StatementReader) (j prior : Nat) : Option CallUse :=
  let d := s.reader
  let facts := d.points.facts j
  d.r.atUse d.input d.points.flow s.pos s.i j prior facts.positions facts.captures (d.points.raw j)

/-- Contributions of the first subnode and of a delayed assignment.
An in-place call takes its destination at transfer. -/
def StatementReader.accesses (s : StatementReader) (cur : CallCursor) (phase j : Nat)
    (use : CallUse) : Option (List (Nat × List PathAccess)) := do
  let mut effects := cur.out.effects
  if phase == 0 && !cur.began then
    let a ← s.reader.r.contributions use.places s.i s.stmt (!s.delayed) true
    effects := (j, a) :: effects
  if phase == 1 && cur.pending then
    let a ← s.reader.r.contributions use.places s.i s.stmt true false
    effects := (j, a) :: effects
  return effects

/-- Only an event-bearing subnode consumes a written boundary call. -/
def StatementReader.visit (s : StatementReader) (cur : CallCursor) (atNode : Nat × Nat) :
    Option CallCursor := do
  let (phase, j) := atNode
  let prior ← s.prior j
  let some use := s.useAt j (prior.getD 0) | none
  let effects ← s.accesses cur phase j use
  let aliases := if use.env.aliases.isEmpty then cur.out.aliases else (j, use.env.aliases) :: cur.out.aliases
  let out := { cur.out with effects, aliases, answers := (j, use.node) :: cur.out.answers }
  let next := { cur with
    out
    last := some j
    began := cur.began || phase == 0
    pending := cur.pending && phase != 1 }
  match prior with
  | none => return { next with out := { out with sites := (j, s.stmt.site) :: out.sites } }
  | some _ =>
    let c :: rest := cur.remaining | none
    let d := s.reader
    let kind ← d.r.callNode d.ps d.o d.prog d.input d.points.flow (s.point phase) s.i s.stmt s.tree c use
    return { next with
      remaining := rest
      out := { out with nodes := out.nodes.set j kind, sites := (j, c.site) :: out.sites } }

def NodeReading.finish (out : NodeReading) (j : Nat) (finish : NodeView Ty) : Option NodeReading :=
  match finish, out.nodes[j]? with
  | .other, _ | .ret _, some (.tail ..) => some out
  | _, some .other => some { out with nodes := out.nodes.set j finish }
  | _, _ => none

def FunctionReader.statement (d : FunctionReader) (out : NodeReading) (pos : SPos) : Option NodeReading := do
  let (i, stmt) ← d.r.statement pos
  let tree ← stmtAt d.f.body pos
  let calls ← d.r.boundaryCalls i stmt
  let delayed := match stmt.kind with
    | .assign .. => !calls.isEmpty &&
        (updateOf d.ps.code.base.params d.b.source tree.stmt).isNone &&
        (targetUpdateOf? d.ps.code.base.params d.b.source d.f.name tree.stmt).isNone
    | _ => false
  let s : StatementReader := ⟨d, pos, i, stmt, tree, delayed⟩
  let js ← d.subnodes pos
  let cur ← js.foldlM s.visit { out, remaining := calls, pending := delayed }
  guard (cur.remaining.isEmpty && !cur.pending)
  let j ← cur.last
  let finish ← d.r.finishNode pos tree i stmt
  cur.out.finish j finish

/-- A call's ordinal in the record selects the corresponding occurrence
in the shared numbering. Only its location and event offset come from
the ownership pass. A missing occurrence cannot erase a recorded call. -/
def readFunction (ps : Points) (b : Built) (o : Outer) (I : ChapterInput)
    (inputs : RecordBody → ReadBodies.ReadBody Ty → Boundary Ty RelClause → Nat → PointInputs) (prog : Prog Ty RelClause)
    (f : SourceFn) : Option FunctionReading := do
  let r ← recordBody b f
  let self ← b.boundary? r.caller
  let part ← (ps.bodies.parts.lookup f.name).join
  let fn ← ps.bodies.parts.findIdx? (·.1 == f.name)
  let points := inputs r part self fn
  let flow := points.flow
  guard flow.analysis.converged
  let reader : FunctionReader := ⟨ps, b, o, I, prog, f, r, part, points⟩
  let positions := (part.points.map fun p => p.1.1).eraseDups
  let out ← positions.foldlM reader.statement { nodes := List.replicate part.body.nodes.length .other }
  let states ← (List.range out.nodes.length).mapM fun j => out.answers.lookup j
  let (view, written) ← ps.control r out.nodes fun j => (out.effects.lookup j).getD []
  return ⟨{ view with aliases := out.aliases }, states, out.sites ++ written, flow.analysis⟩

/-- Number source bodies once. Supplied functions have boundaries and
no source nodes. The preliminary program is used for signatures only. -/
def readCallsChecked (b : Built) (o : Outer) (sites : List SourceSite) :
    Except (List ReadBodies.UnreadForm) CallReading := do
  let ps ← readPointsChecked b o sites
  let I := chapterInput b o ps.code.base.params
  let inputs := ps.inputs b o I
  let prog := functionsOf b o (fun _ => none)
  let results := b.source.fns.map fun f => (f.name, readFunction ps b o I inputs prog f)
  let bad := results.filterMap fun (name, body) =>
    if body.isSome then none else
      some ({ fn := name, site := (b.callable? name).map (·.site)
              form := .form "unread call body" } : ReadBodies.UnreadForm)
  if !bad.isEmpty then throw bad
  let readings := results.filterMap fun (name, body) => body.map (name, ·)
  let functions := functionsOf b o fun name => (readings.lookup name).map FunctionReading.view
  return ⟨ps, functions, readings, I.cells⟩

def readCalls (b : Built) (o : Outer) (sites : List SourceSite) : Option CallReading :=
  (readCallsChecked b o sites).toOption

/-- Keep the declaration diagnostics and the body diagnostics, including
when both readings encounter an unsupported form in the same function. -/
structure ProgramReading where
  built : Built
  outer : Outer
  unread : List ReadRecords.Unread
  calls : Except (List ReadBodies.UnreadForm) CallReading

def readChapters (g : Given) (src : SourceProgram) (sites : List SourceSite) : ProgramReading :=
  let b := builtOf g src
  let o := outerOf b
  ⟨b, o, unreadSource g src ++ b.unread o (selectedOf b), readCallsChecked b o sites⟩

end Kernel.ReadProgram
