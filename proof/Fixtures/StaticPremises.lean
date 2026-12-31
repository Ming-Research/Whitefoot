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

/-- What the evaluation has found so far. -/
structure Found where
  next : Nat := 0
  absent : Nat := 0
  failed : Nat := 0
  unread : Nat := 0
  good : Nat := 0
  lines : Array String := #[]
  running : List String := []

/-- One worker: it takes the next case until none is left. -/
partial def work (ids : Array String) (found : IO.Ref Found) : IO Unit := do
  let k ← found.modifyGet fun f => (f.next, { f with next := f.next + 1 })
  if h : k < ids.size then
    let id := ids[k]
    found.modify fun f => { f with running := id :: f.running }
    let start ← IO.monoMsNow
    let src := processBundle (← IO.FS.readFile s!"../tests/conformance/cases/{id}.wf")
    match readParallel (Review2428.choose src) src with
    | .error _ => found.modify fun f => { f with failed := f.failed + 1 }
    | .ok r =>
      if !r.unread.isEmpty then found.modify fun f => { f with unread := f.unread + 1 }
      else
        let read ← IO.monoMsNow
        let bad := broken r
        if bad.isEmpty then found.modify fun f => { f with good := f.good + 1 }
        else
          let line := s!"{id}: {bad.take 12} judged {Review2428.judge r}"
          found.modify fun f => { f with lines := f.lines.push line }
        let done ← IO.monoMsNow
        if done - start > 20000 then
          found.modify fun f => { f with lines := f.lines.push s!"{id} read {read - start} ms, all {done - start} ms" }
    found.modify fun f => { f with running := f.running.erase id }
    work ids found

def report : IO Unit := do
  let mut sized : Array (Nat × String) := #[]
  let mut absent := 0
  for id in ← cases do
    let path := s!"../tests/conformance/cases/{id}.wf"
    if ← System.FilePath.pathExists path then
      sized := sized.push ((← IO.FS.readFile path).length, id)
    else absent := absent + 1
  let ids := (sized.qsort fun a b => a.1 < b.1).map (·.2)
  let found ← IO.mkRef ({ absent := absent } : Found)
  let workers ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) (work ids found)
  let start ← IO.monoMsNow
  while (← IO.monoMsNow) - start < 600000 && !(← workers.allM fun w => IO.hasFinished w) do
    IO.sleep 500
  let f ← found.get
  let text := s!"of {ids.size}: taken {f.next}, absent {f.absent}, not read {f.failed}, unread {f.unread}, hold {f.good}\n" ++
    s!"running {f.running}\n" ++ "\n".intercalate f.lines.toList
  let printed ← IO.asTask (prio := .dedicated) (do
    IO.eprintln text
    IO.Process.exit 1 : IO Unit)
  discard <| IO.wait printed

#eval report

end Kernel.ReadProgram.Fixtures.StaticPremises
