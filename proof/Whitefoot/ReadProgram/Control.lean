module

public import Whitefoot.ReadProgram.Occurrences

/-! # Structural control over the shared point numbering (FN-11) -/

@[expose] public section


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

def controlTargets (ss : List Modules.StmtW) : List RecordTarget :=
  let children := (Modules.indexed ss).flatMap fun (i, s) =>
    let block := fun k => RecordTarget.block (s.scope ++ [k])
    match s.kind with
    | .loop _ k | .letValue _ k | .atomicS _ k => [block k]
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
  | .atomicS _ k =>
    -- The atomic end and its continuation follow the contents of the
    -- block. Grouping them with the begin would end the binding too soon.
    if phase == 7 || phase == 8 then return (.exit (s.scope ++ [k]), none)
    return (.stmt i, none)
  | .ifS .. | .matchS .. => return (.stmt i, branch)
  | _ => return (.stmt i, none)

/-- Local invariants have no execution node. Insert them before the next
statement of their own block, or before its exit for a trailing group. -/
def RecordBody.afterInvariant (r : RecordBody) (pos : SPos) : Option RecordTarget := do
  let block := pos.dropLast
  let ss ← blockAt r.fn.body block
  let next := (← pos.getLast?) + 1
  if let some j := firstRunnable (ss.drop next) next then
    return .stmt (← r.statement (block ++ [j])).1
  if block.isEmpty then return .exit []
  let branch ← block.getLast?
  let (_, parent) ← r.statement block.dropLast
  let child ← match parent.kind with
    | .loop _ k | .letValue _ k | .forLoop _ _ _ _ k | .atomicS _ k => some k
    | .ifS _ a b => [a, b][branch]?
    | .matchS _ arms => arms[branch]?.map (·.inner)
    | _ => none
  return .exit (parent.scope ++ [child])

/-- Give each structural vertex without an execution point a number
above the body nodes. In particular an unreachable statement must remain
in the traversal even when the machine has no point for it. -/
def Points.control (ps : Points) (r : RecordBody) (nodes : List (NodeView Ty))
    (contributes : Nat → List PathAccess) : Option (BodyView Ty × List (Nat × Modules.Site)) := do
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
  let original := fun t => (chains.lookup t).bind List.head?
  let mut written : List (Nat × Modules.Site) := []
  for (i, s) in Modules.indexed ss do
    written := (← original (.stmt i), s.site) :: written
  let mut inserted : List (RecordTarget × Nat) := []
  for pos in fnPositions r.fn do
    let s ← stmtAt r.fn.body pos
    if s.stmt.prod == "invariant_stmt" then
      let target ← r.afterInvariant pos
      inserted := inserted ++ [(target, vertices)]
      written := (vertices, ← r.built.siteOf s.stmt) :: written
      vertices := vertices + 1
  let first := fun t => inserted.lookup t <|> original t
  let mut edges : List (Nat × Nat) := []
  for (t, execution) in chains do
    let before := inserted.filterMap fun (u, j) => if u == t then some j else none
    let js := before ++ execution
    let last ← js.getLast?
    let targets ← recordEdges ss t
    -- An else containing only invariants is empty in the record.
    let targets : List RecordTarget := match t with
      | .stmt i => match ss[i]? with
        | some s => match s.kind with
          | .ifS _ a b =>
            if (inserted.lookup (RecordTarget.exit (s.scope ++ [b]))).isSome then
              [.block (s.scope ++ [a]), .block (s.scope ++ [b])]
            else targets
          | _ => targets
        | _ => targets
      | _ => targets
    let dests ← targets.mapM first
    edges := edges ++ js.zip (js.drop 1)
    for (k, dest) in Modules.indexed dests do
      let path := last :: (chain (t, some k) ++ [dest])
      edges := edges ++ path.zip (path.drop 1)
  let sites := ps.code.sites.filter (·.fn == name)
  let all := edges ++ (← sites.mapM ps.starterEdge)
  let statements := (written.mergeSort fun a b => a.2.start <= b.2.start).map (·.1)
  let entry ← first (.block [])
  let normalExit ← original (.exit [])
  let returnSink ← first .sink
  let succ := fun j => all.filterMap fun (a, b) => if a == j then some b else none
  let view : BodyView Ty := { nodes, statements, entry, normalExit, returnSink, vertices, succ, contributes }
  guard view.numbered
  return (view, written)

/-- Follow the block entry and any leading invariants up to the first
executable node. No choice of branch or execution step is allowed. -/
inductive EntryPath (b : BodyView Ty) : Nat → Nat → Prop where
  | here {j} : j < b.nodes.length → EntryPath b j j
  | step {v w j} : b.nodes.length ≤ v → v < b.vertices → b.succ v = [w] →
      EntryPath b w j → EntryPath b v j

def firstExecution (b : BodyView Ty) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, v =>
    if v < b.nodes.length then some v
    else if v < b.vertices then
      match b.succ v with
      | [w] => firstExecution b n w
      | _ => none
    else none

theorem entryPath {b : BodyView Ty} {j : Nat}
    (found : firstExecution b b.vertices b.entry = some j) : EntryPath b b.entry j := by
  suffices ∀ n v, firstExecution b n v = some j → EntryPath b v j from this _ _ found
  intro n
  induction n with
  | zero => intro v h; cases h
  | succ n ih =>
    intro v h
    rw [firstExecution] at h
    split at h
    · cases h
      exact .here (by assumption)
    · split at h
      · split at h
        · exact .step (by omega) (by assumption) (by assumption) (ih _ h)
        · cases h
      · cases h

end Kernel.ReadProgram
