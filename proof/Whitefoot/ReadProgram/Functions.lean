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

/-- The handle places are formed in the outer scope. Only the guard
sees the new state roots. It has its own record but runs at the begin
node, before the first statement of the block. -/
def RecordBody.beginAccesses (r : RecordBody) (use : CallUse) (pos : SPos)
    (tree : Tree) (i : Nat) (stmt : Modules.StmtW) (destination : Bool) :
    Option (List PathAccess) := do
  let own ← r.contributions use.places i stmt destination true
  let .atomicS hs inner := stmt.kind | return own
  -- The borrow already contributes formation and offset reads.
  let handles ← hs.mapM fun h => do
    let places ← use.places.read h.source
    return readsOf places.paths
  let accesses := own ++ handles.flatten
  let some g := atomicGuard? tree | return accesses
  let test ← r.scope.d.stmts[i+1]?
  guard (test.scope == stmt.scope ++ [inner] && test.site == (← r.built.siteOf g))
  let .guardS _ := test.kind | none
  guard (← r.boundaryCalls (i+1) test).isEmpty
  let outer := r.places pos (i+1) (use.env.targets use.state) use.places.value
  let blk := pos ++ [0]
  let opened := fun x => hs.any (·.name == x)
  let scope : PlaceScope := { outer with
    mode := fun x => if opened x then some .ref else outer.mode x
    binding := fun x => do
      if !opened x then outer.binding x else
        let (t, .ref) ← r.types.binding blk x | none
        return (t, .ref, { paths := [⟨.state (binderName x blk), []⟩] }) }
  return accesses ++ (← r.contributions scope (i+1) test)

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
  let mut nodes := List.replicate part.body.nodes.length (NodeView.other : NodeView Ty)
  let mut effects : List (Nat × List PathAccess) := []
  let mut aliases : List (Nat × List (String × String)) := []
  let mut answers : List (Nat × OverlapAt Ty) := []
  let mut sites : List (Nat × Modules.Site) := []
  for pos in (part.points.map fun p => p.1.1).eraseDups do
    let (i, stmt) ← r.statement pos
    let tree ← stmtAt f.body pos
    let calls ← r.boundaryCalls i stmt
    -- An ordinary assignment locates its destination on resumption.
    -- An in-place call already takes the destination at the transfer.
    let delayed := match stmt.kind with
      | .assign .. => !calls.isEmpty &&
          (updateOf ps.code.base.params b.source tree.stmt).isNone &&
          (targetUpdateOf? ps.code.base.params b.source f.name tree.stmt).isNone
      | _ => false
    let mut pending := delayed
    let mut remaining := calls
    let mut first : Option Nat := none
    let mut last : Option Nat := none
    for ((p, phase), _) in part.points do
      if p != pos then continue
      let pt : SourcePt := { fn := f.name, pos, phase }
      let (_, js) ← ps.bodies.nodesOf pt
      for j in js do
        let node ← part.body.nodes[j]?
        let prior := node.evs.findIdx? fun
          | .call .. | .update .. | .start .. => true
          | _ => false
        let facts := points.facts j
        let some use := r.atUse I flow pos i j (prior.getD 0) facts.positions facts.captures (points.raw j) | none
        if !use.env.aliases.isEmpty then aliases := (j, use.env.aliases) :: aliases
        answers := (j, use.node) :: answers
        if phase == 0 && first.isNone then
          first := some j
          let accesses ← r.beginAccesses use pos tree.stmt i stmt (!delayed)
          effects := (j, accesses) :: effects
        if phase == 1 && pending then
          pending := false
          let accesses ← r.contributions use.places i stmt true false
          effects := (j, accesses) :: effects
        last := some j
        if prior.isSome then
          let c :: rest := remaining | none
          remaining := rest
          let kind ← r.callNode ps o prog I flow pt i stmt tree c use
          nodes := nodes.set j kind
          sites := (j, c.site) :: sites
        else
          sites := (j, stmt.site) :: sites
    guard (remaining.isEmpty && !pending)
    let j ← last
    let finish ← r.finishNode pos tree i stmt
    match finish, nodes[j]? with
    | .other, _ | .ret _, some (.tail ..) => pure ()
    | _, some .other => nodes := nodes.set j finish
    | _, _ => none
  let states ← (List.range nodes.length).mapM fun j => answers.lookup j
  let (view, written) ← ps.control r nodes fun j => (effects.lookup j).getD []
  return ⟨{ view with aliases }, states, sites ++ written, flow.analysis⟩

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
