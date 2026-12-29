import Whitefoot.ReadProgram.Occurrences

/-! # Structural control over the shared point numbering (FN-11) -/

namespace Kernel.ReadProgram

/-- The starter goes past all members of a run, or to the update
that ends a launched counted loop. Both endpoints use the numbering
of the same function instance. -/
def Points.starterEdge (ps : Points) (s : SourceSite) : Option (Nat × Nat) := do
  let phase := if s.form == .run then ReadBodies.runLaunchPoint else loopLaunchPhase
  let (fn, start) ← ps.bodies.nodeAt s.fn (s.first, phase)
  let (other, resume) ← match s.form with
    | .run => do
      let last ← s.positions.getLast?
      ps.code.afterNode ps.bodies (s.entry ([], 0) last)
    | _ => ps.bodies.nodeAt s.fn (s.first, 3)
  guard (fn == other)
  return (start, resume)

private def controlTargets (ss : List Modules.StmtW) : List RecordTarget :=
  let children := (Modules.indexed ss).flatMap fun (i, s) =>
    let block := fun k => RecordTarget.block (s.scope ++ [k])
    match s.kind with
    | .loop _ k | .letValue _ k => [block k]
    | .forLoop _ _ _ _ k => [.header i, .update i, block k]
    | .ifS _ a b => [block a, block b]
    | .matchS _ arms => arms.map fun a => block a.inner
    | _ => []
  let blocks := RecordTarget.block [] :: children
  [.sink] ++ (List.range ss.length).map RecordTarget.stmt ++ blocks ++ blocks.filterMap fun
    | .block scope => some (.exit scope)
    | _ => none

/-- A statement can occupy several nodes. Keep the counted header and
update apart so an iteration cannot repeat the preheader. -/
def RecordBody.controlPoint (r : RecordBody) (pt : ReadBodies.BodyPt) : Option (RecordTarget × Option Nat) := do
  let (i, s) ← r.statement pt.1
  let phase := pt.2
  let branch := if phase ≥ leavePhase 0 then some (phase - leavePhase 0) else none
  match s.kind with
  | .forLoop .. =>
    if phase == loopLaunchPhase then return (.header i, some 0)
    if phase == 2 || branch.isSome then return (.header i, branch)
    if phase == 3 then return (.update i, none)
    return (.stmt i, none)
  | .ifS .. | .matchS .. => return (.stmt i, branch)
  | _ => return (.stmt i, none)

/-- Give each structural vertex without an execution point a number
above the body nodes. In particular an unreachable statement must remain
in the traversal even when the machine has no point for it. -/
def Points.control (ps : Points) (r : RecordBody) (nodes : List (NodeView Ty))
    (contributes : Nat → List PathAccess) : Option (BodyView Ty) := do
  let ss := r.scope.d.stmts
  let name := r.fn.name
  let part ← (ps.bodies.parts.lookup name).join
  guard (nodes.length == part.body.nodes.length)
  let mut groups : List ((RecordTarget × Option Nat) × List Nat) := []
  for (pt, _) in part.points do
    let t ← r.controlPoint pt
    let (_, js) ← ps.bodies.nodesOf { fn := name, pos := pt.1, phase := pt.2 }
    groups := groups ++ [(t, js)]
  let chain := fun key => groups.flatMap fun (u, ns) => if u == key then ns else []
  let mut vertices := nodes.length
  let mut chains : List (RecordTarget × List Nat) := []
  for t in controlTargets ss do
    let js := chain (t, none)
    if js.isEmpty then
      chains := chains ++ [(t, [vertices])]
      vertices := vertices + 1
    else
      chains := chains ++ [(t, js)]
  let first := fun t => (chains.lookup t).bind List.head?
  let mut edges : List (Nat × Nat) := []
  for (t, js) in chains do
    let last ← js.getLast?
    let dests ← (← recordEdges ss t).mapM first
    edges := edges ++ js.zip (js.drop 1)
    for (k, dest) in Modules.indexed dests do
      let path := last :: (chain (t, some k) ++ [dest])
      edges := edges ++ path.zip (path.drop 1)
  let sites := ps.code.sites.filter (·.fn == name)
  let all := edges ++ (← sites.mapM ps.starterEdge)
  let statements ← (List.range ss.length).mapM fun i => first (.stmt i)
  let entry ← first (.block [])
  let normalExit ← first (.exit [])
  let returnSink ← first .sink
  let succ := fun j => all.filterMap fun (a, b) => if a == j then some b else none
  let view : BodyView Ty := { nodes, statements, entry, normalExit, returnSink, vertices, succ, contributes }
  guard view.numbered
  return view

end Kernel.ReadProgram
