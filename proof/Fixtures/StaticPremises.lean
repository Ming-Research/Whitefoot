import Fixtures.ProgramCalls
import Fixtures.Review2428
import Whitefoot.DescribeStatements.Premises

/-!
# The static correspondences on whole programs

Each premise about the readings of one source, evaluated on its own reading.
-/

namespace Kernel.ReadProgram.Fixtures.StaticPremises

local instance : DecidableEq Ty := Ty.decEq

def views (r : Parallel) : ViewMap :=
  ⟨fun k => (r.calls.points.bodies.parts[k]?.map Prod.fst).getD "", fun _ j => j⟩

def nodeOf (r : Parallel) (pt : SourcePt) : Option (Nat × Nat) :=
  r.calls.points.code.nodeOf r.calls.points.bodies pt

/-- The points that stand at a node, each with it. -/
def points (r : Parallel) : List (SPt × Nat × Nat) :=
  r.calls.points.bodies.prog.zipIdx.flatMap fun (b, i) => (List.range b.nodes.length).filterMap fun j =>
    (r.calls.points.sourcePoint i j).bind fun pt => (nodeOf r pt).map (SPt.of pt, ·)

def proves (r : Parallel) (i j : Nat) (q : Query Ty) : Bool :=
  letI := r.built.typeSys
  (r.calls.functions.fn? ((views r).name i)).any fun f =>
    ((r.calls.nodeStates ((views r).name i) j).withRow f.boundary).pr q

def derive (r : Parallel) : State r.input.chapterSetting → Obligation → Bool := ObligationProblem.derives

def atWindow (r : RowRegion) : Bool :=
  r.path.isEmpty && r.suffix.isEmpty && match r.selection with
    | .whole | .window _ => true
    | _ => false

/-- The names of the premises that do not hold of a reading. -/
def broken (r : Parallel) : List String :=
  letI := r.built.typeSys
  letI : DecidableEq r.input.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  Id.run do
  let tc := r.calls.cells
  let bs := r.calls.points.bodies.prog
  let fs := r.calls.functions
  let st := r.calls.nodeStates
  let vm := views r
  let pr := proves r
  let σ := r.input.chapterSetting
  let mut out : List String := []
  let named := [("functions", functionsAgree bs fs vm), ("signatures", signaturesAgree bs fs vm),
    ("bodies", bodiesAgree bs fs st vm), ("rows", rowsAgree bs fs st vm), ("nodes", nodesAgree bs fs vm),
    ("accesses", accessesAgree tc pr bs fs st vm), ("arguments", argumentsAgree tc pr bs fs st vm),
    ("writesFromRows", writesFromRows bs), ("formations", formationsAgree tc pr bs fs st vm)]
  for (n, ok) in named do
    if !ok then out := n :: out
  let transfers := r.symbolic.transfers (derive r)
  let calls := r.symbolic.calls (derive r)
  let pts := points r
  for (p, s, acts) in transfers do
    let some s := s | continue
    for (q, i, j) in pts do
      if q == p then
        let ok := ((bs[i]?).bind (·.nodes[j]?)).any fun node =>
          writesListed node.evs (writtenPaths fs st vm i j) s acts
        if !ok then out := s!"writeActs {p.fn} {p.pos} {p.phase}" :: out
    let mut before := []
    for act in acts do
      if !act.partsListed (derive r) s before then out := s!"parts {p.fn} {p.pos} {p.phase}" :: out
      before := before ++ [act]
  for (p, s, info) in calls do
    let some s := s | continue
    if (pts.filter (·.1 == p)).isEmpty then out := s!"no node {p.fn} {p.pos} {p.phase}" :: out
    for (q, i, j) in pts do
      if q == p then
        if !info.writesListed s (contributedPaths fs st vm i j) then
          out := s!"callWrites {p.fn} {p.pos} {p.phase} {info.callee}" :: out
    if (σ.rowOp info.callee).isSome then
      for (x, i) in info.contract.params.zipIdx do
        let some ref := info.refs.lookup x | continue
        for t in s.targetsOf s.nodes.length (s.canon ref) do
          let rows := (σ.rowWrites info.callee).filter fun w => w.1 == x && atWindow w.2
          if !t.capture.isRun && rows.isEmpty then out := s!"tableOperands {p.fn} {p.pos} {info.callee}" :: out
          let some d := s.formal? t.root | continue
          for (_, row) in rows do
            let ok := pts.any fun (q, fn, j) => q == p && match viewAt fs st vm fn j with
              | some (_, b, n, _) => match b.node n with
                | .call site _ => (boundaryOf fs site.callee).any fun bd => match site.args[i]? with
                  | some (.ref paths) => (paths.any fun path => decide (path.root = .refParam d.parameter) &&
                      (staticSteps path.steps).isPrefixOf (t.path.map SStep.code)) &&
                    bd.row.any fun e => e.cat == .writes && bd.params.findIdx? (·.name == e.root) == some i &&
                      (e.steps.isEmpty || match e.steps with
                        | [.part w] => row.code == some [.part w]
                        | _ => false)
                  | _ => false
                | _ => false
              | none => false
            if !ok then out := s!"tablePaths {p.fn} {p.pos} {info.callee}" :: out
  for f in r.built.source.fns do
    let some sig := r.params.entry f | out := s!"no entry {f.name}" :: out
    let some d := r.params.declared f.name | out := s!"no declaration {f.name}" :: out
    if sig.ctx.written != d.ctx.written then out := s!"written {f.name}" :: out
  if !callReading r.built.source r.params MT.owned fs then out := "callReading" :: out
  return out.reverse.eraseDups

/-- The accepted cases of one file. -/
def cases : IO (List String) := do
  let text ← IO.FS.readFile "../tests/conformance/manifest.jsonl"
  return (text.splitOn "\n").filterMap fun l =>
    if (l.splitOn "\"kind\":\"accept\"").length < 2 then none else
      match l.splitOn "\"id\":\"" with
      | _ :: rest :: _ => (rest.splitOn "\"").head?
      | _ => none

def report : IO String := do
  let ids := (← cases).toArray
  let start ← IO.monoMsNow
  let mut lines : Array String := #[]
  let mut seen := 0
  let mut absent := 0
  let mut failed := 0
  let mut unread := 0
  let mut good := 0
  for k in [:ids.size] do
    if (← IO.monoMsNow) - start > 480000 then break
    let id := ids[(k * 997) % ids.size]!
    let path := s!"../tests/conformance/cases/{id}.wf"
    if !(← System.FilePath.pathExists path) then
      absent := absent + 1
      continue
    seen := seen + 1
    let src := processBundle (← IO.FS.readFile path)
    match readParallel (Review2428.choose src) src with
    | .error _ => failed := failed + 1
    | .ok r =>
      if !r.unread.isEmpty then
        unread := unread + 1
        continue
      let t ← IO.monoMsNow
      let bad := broken r
      if bad.isEmpty then good := good + 1
      else lines := lines.push s!"{id}: {bad.take 12} judged {Review2428.judge r}"
      let spent := (← IO.monoMsNow) - t
      if spent > 20000 then lines := lines.push s!"{id} took {spent} ms"
  return s!"of {ids.size}: seen {seen}, absent {absent}, not read {failed}, unread {unread}, hold {good}\n" ++
    "\n".intercalate lines.toList

#eval show IO Unit from do throw (IO.userError (← report))

end Kernel.ReadProgram.Fixtures.StaticPremises
