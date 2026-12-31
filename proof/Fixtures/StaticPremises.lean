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

/-- Chapter 7's program, the clause about a body's entry left out: its entry
is node 0 only where no erased statement stands before it. -/
def bodiesNumbered (r : Parallel) : Bool :=
  let vm := views r
  functionsAll r.calls.points.bodies.prog r.calls.functions vm fun k b f =>
    match f.body with
    | none => b.nodes.isEmpty
    | some v => v.numbered && (List.range b.nodes.length).all fun j =>
        let st := r.calls.nodeStates (vm.name k) j
        decide (j < v.nodes.length) && decide (st.openedNames = b.atomicBinders) &&
          st.opened.all fun (x, t) => decide (b.decl? x = some (t, .ref))

def shownPath (p : CodePath) : String := s!"{reprStr p.root}{p.steps.map (reprStr ·)}"

/-- What the two rows are, where they differ. -/
def rowDetails (r : Parallel) : List String :=
  let vm := views r
  letI := r.built.typeSys
  (List.range r.calls.points.bodies.prog.length).filterMap fun k =>
    match r.calls.points.bodies.prog[k]?, r.calls.functions.fn? (vm.name k) with
    | some b, some f =>
      let bad := (if f.body.isSome then List.range b.nodes.length else [0]).filter fun j =>
        !(r.calls.nodeStates (vm.name k) j).sameRow f.boundary.row b.row
      if bad.isEmpty then none else
        let o := r.calls.nodeStates (vm.name k) (bad.headD 0)
        some s!"row {vm.name k} at {bad} body {f.body.isSome} 9 {f.boundary.row.map fun e =>
          (e.cat == .writes, e.root, reprStr e.steps, o.stepwise { root := .refParam e.root, steps := e.steps },
            b.row.any (o.sameEntry e))} 7 {b.row.map fun e => (e.cat == .writes, e.path.param, reprStr e.path.steps)}"
    | _, _ => none

/-- The kind of an event. -/
def kindOf : Ev Ty → String
  | .init x _ => s!"init {x}" | .assign .. => "assign" | .update _ f .. => s!"update {f}" | .swap .. => "swap"
  | .read .. => "read" | .formRef x _ => s!"formRef {x}" | .formRange x .. => s!"formRange {x}"
  | .formEntries .. => "formEntries" | .test .. => "test" | .selectRef .. => "selectRef" | .select .. => "select"
  | .destructure .. => "destructure" | .call f a _ d t => s!"call {f} {a.length} {d} {t}" | .ret s _ => s!"ret {s.length}"
  | .start f .. => s!"start {f}" | _ => "other"

def nodeKind : NodeView Ty → String
  | .call site d => s!"call {site.callee} {site.starts} {d}"
  | .tail site facts => s!"tail {site.callee} {facts.directSelf}"
  | .ret w => s!"ret {w.length}"
  | .propagate .. => "propagate"
  | _ => "other"

def nodeDetails (r : Parallel) : List String :=
  let vm := views r
  let bs := r.calls.points.bodies.prog
  (List.range bs.length).flatMap fun k =>
    match bs[k]?, (r.calls.functions.fn? (vm.name k)).bind (·.body) with
    | some b, some v => (List.range b.nodes.length).flatMap fun j =>
      ((b.nodes[j]?).map (·.evs)).getD [] |>.filterMap fun e =>
        if sameNode vm k (v.node j) e && e.callee?.all (· < bs.length) then none
        else some s!"node {vm.name k} {j} {kindOf e} at {nodeKind (v.node j)}"
    | _, _ => []

def accessDetails (r : Parallel) : List String :=
  letI := r.built.typeSys
  let vm := views r
  let bs := r.calls.points.bodies.prog
  let fs := r.calls.functions
  let st := r.calls.nodeStates
  let fails := (List.range bs.length).flatMap fun k => ((bs[k]?.map fun b => List.range b.nodes.length).getD []).filterMap fun j =>
    let ok := programEvsAll r.calls.cells (proves r) bs fun fn _ c s e =>
      !(fn == k && c.node == j) || accessesAt fs st vm fn c s e
    if ok then none else
      let v := viewAt fs st vm k j
      some s!"access {vm.name k} {j} events {(((bs[k]?).bind (·.nodes[j]?)).map fun n => n.evs.map kindOf)} at {
        v.map fun (_, (b : BodyView Ty), n, _) => (nodeKind (b.node n), (nodeContributes fs b n).map fun (a : PathAccess) => (a.write, shownPath a.path))}"
  fails.take 3

def contractDetails (r : Parallel) : List String :=
  letI := r.built.typeSys
  r.built.source.decls.flatMap fun d =>
    match r.params.entry (readFn d), boundaryOf r.calls.functions (readFn d).name with
    | some sig, some b => (readFn d).refParams.filterMap fun x =>
      let s := (writtenSig d sig).contractPaths x
      let c := b.contractPaths x
      if d.prod != "fn_decl" || samePaths s c then none else some s!"contract {(readFn d).name} {x} states {s} footprint {c}"
    | _, _ => []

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
    ("bodies", bodiesNumbered r), ("rows", rowsAgree bs fs st vm), ("nodes", nodesAgree bs fs vm),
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
        if !ok then out := s!"writeActs {p.fn} {p.pos} {p.phase} node {i} {j} events {
          ((bs[i]?).bind (·.nodes[j]?)).map fun n => n.evs.map kindOf} paths {(writtenPaths fs st vm i j).map shownPath}" :: out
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
          out := s!"callWrites {p.fn} {p.pos} {p.phase} {info.callee} paths {(contributedPaths fs st vm i j).map shownPath} targets {
            (callWrites σ info s.canon).map fun (ref, _) => (s.targetsOf s.nodes.length ref).map fun (t : RefTarget) => (t.root, reprStr t.path)}" :: out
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
  if out.contains "callReading" then out := contractDetails r ++ out
  if out.contains "rows" then out := rowDetails r ++ out
  if out.contains "nodes" then out := nodeDetails r ++ out
  if out.contains "accesses" then out := accessDetails r ++ out
  return out.reverse.eraseDups

/-- The accepted cases of one file. -/
def cases : IO (List String) := do
  let text ← IO.FS.readFile "../tests/conformance/manifest.jsonl"
  return (text.splitOn "\n").filterMap fun l =>
    if (l.splitOn "\"kind\":\"accept\"").length < 2 then none else
      match l.splitOn "\"id\":\"" with
      | _ :: rest :: _ => (rest.splitOn "\"").head?
      | _ => none

/-- Cases that failed a premise before. -/
def failedBefore : List String :=
  ["type12-pos-first-page-after-one-append", "range2-pos-place-back-value", "eff5-pos-window-operation-through-all",
   "ref2-pos-first-element-reference-formed-again-after-take-back", "ref2-pos-split-keeps-an-element-before-the-split",
   "ref2-pos-before-map-operations", "eff2-pos-match-reference-tag-read", "eff2-pos-match-reference-projected-tag-read",
   "ref2-pos-loop-rebinding-replaced-before-the-backedge", "eff5-pos-a-call-in-each-arm-names-its-own-places",
   "state3-pos-a-subscript-below-a-reference-payload", "ent2-pos-placement-page-writable-field",
   "state3-pos-a-parameter-reference-read-before-it-is-rebound", "op2-pos-product-of-elements-each-stated-by-an-invariant",
   "ent3-pos-s7-interval-survives-operand-write", "der1-pos-a-guarded-range-fact-after-one-arm-writes",
   "eff5-pos-contract-invariant-of-a-part-passed-on", "eff5-pos-contract-type-invariant-separate"]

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
          let line := s!"{id}: {bad.take 24} judged {Review2428.judge r}"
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
  let ids := failedBefore.toArray ++ ((sized.qsort fun a b => a.1 < b.1).map (·.2)).drop 720
  let found ← IO.mkRef ({ absent := absent } : Found)
  let workers ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) (work ids found)
  let start ← IO.monoMsNow
  while (← IO.monoMsNow) - start < 1000000 && !(← workers.allM fun w => IO.hasFinished w) do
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
