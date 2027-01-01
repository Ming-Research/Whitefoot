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
  /-- The places a row names in a declaration without a source body. -/
  headers : String → CodePath → Option (Loc Ty)

/-- The places a row of a declaration names: its reference parameters and the
steps below them, a position being the value parameter it names [EFF-1]. A
function with a body is read at its nodes and has none here. -/
def headerPlaces (I : ChapterInput) (prog : Prog Ty RelClause) (name : String) : CodePath → Option (Loc Ty) :=
  match prog.fn? name with
  | some ⟨_, d, none, _⟩ =>
    resolvePath I
      (fun
        | .refParam x => (d.params.find? fun p => p.name == x && p.mode != .owned).map (·.type)
        | _ => none)
      (fun x => (indexIn x d.valueParams).map Sym.at) (fun _ _ _ => none)
  | _ => fun _ => none

/-- The default is used only outside a read body, where nothing is proved and
only the places of a declaration's row are known. Every numbered node receives
its own state, including a node without a call. -/
def CallReading.nodeStates (c : CallReading) (name : String) (j : Nat) : OverlapAt Ty :=
  ((c.readings.lookup name).bind fun r => r.states[j]?).getD
    { tc := c.cells, opened := [], resolve := c.headers name, pr := fun _ => false }

def RecordBody.boundaryCalls (r : RecordBody) (i : Nat) (stmt : Modules.StmtW) :
    Option (List Modules.CallW) := do
  let kinds ← stmt.calls.mapM (r.callKind i)
  return (stmt.calls.zip kinds).filterMap fun (c, k) => if k == .boundary then some c else none

/-- The call marker, the result list and the row that discards unused
results determine how many bindings the call establishes. A call that is a
member of a run ends with its return and establishes none. -/
def destinations (ps : Points) (pt : SourcePt) (stmt : Modules.StmtW)
    (site : CallSite) : Nat :=
  match stmt.kind with
  | .letList xs _ => xs.length
  | .call _ =>
    if site.starts then 0 else
    match ps.code.base.source.fn? site.callee with
    | some g =>
      if ReadBodies.callMember ps.code.sites pt then 0 else
      if (ps.code.base.params.discarded pt g).isSome then g.results.length else 0
    | none => 1
  | _ => 1

def RecordBody.callNode (r : RecordBody) (ps : Points) (o : Outer)
    (prog : Prog Ty RelClause) (I : ChapterInput) (flow : ReferenceFacts)
    (pt : SourcePt) (i : Nat) (stmt : Modules.StmtW) (tree : Tree) (c : Modules.CallW)
    (use : CallUse) : Option (NodeView Ty) := do
  let target ← callTarget r.built o r.caller.inst c
  let callee ← boundaryOf prog target
  let site ← callAt I.cells (concreteInstance r.caller.inst) target callee c use.places.read use.places.value
  let updates := (updateOf ps.code.base.params r.built.source tree.stmt).isSome ||
    (targetUpdateOf? ps.code.base.params r.built.source pt.fn tree.stmt).isSome
  let site := { site with starts := (spawnBinding? tree).isSome || (spawnStatement? tree).isSome, updates }
  let (tail, sole, direct) ← r.transferShape i c
  if tail then
    return .tail site (← tailAt I.cells I.partDepth flow.body use.state sole direct)
  return .call site (destinations ps pt stmt site)

def NodeInput (tc : TypeCells Ty) (o : OverlapAt Ty) : Prop :=
  o.tc = tc ∧ ∀ x y, o.pr (.apart x y) = false

private theorem positionInput (r : RecordBody) (I : ChapterInput) (body : Body Ty)
    (st : AState Ty) (pos : SPos) (i : Nat) (positions : List (String × Sym))
    (captures : List (Modules.Site × Sym)) :
    (r.positionEnv I body st pos i positions captures).input = I := by
  unfold RecordBody.positionEnv
  dsimp only [Id.run, pure, bind]
  split <;> first | rfl | split <;> rfl

def openedBy (body : Body Ty) : List (String × Ty) :=
  body.atomicBinders.filterMap fun x => (body.decl? x).map fun d => (x,d.1)

def nodeUse (r : RecordBody) (I : ChapterInput) (flow : ReferenceFacts)
    (pos : SPos) (i j prior : Nat) (positions : List (String × Sym))
    (captures : List (Modules.Site × Sym)) (raw : Query Ty → Bool) :
    Option { u : CallUse // NodeInput I.cells u.node ∧ u.node.opened = openedBy flow.body ∧ ∀ q, u.node.pr q = (!q.isApart && raw q) } :=
  match eq : r.atUse I flow pos i j prior positions captures raw with
  | none => none
  | some u => some ⟨u, by
      unfold RecordBody.atUse at eq
      split at eq
      · contradiction
      · cases eq
        exact ⟨⟨congrArg ChapterInput.cells (positionInput _ _ _ _ _ _ _ _), fun _ _ => rfl⟩, rfl, fun _ => rfl⟩⟩

def recorded {α : Type} (o : Option α) : Option { x // o = some x } :=
  match o with
  | some x => some ⟨x,rfl⟩
  | none => none

abbrev InputAt := RecordBody → ReadBodies.ReadBody Ty → Boundary Ty RelClause → Nat → PointInputs

def ReadAt (tc : TypeCells Ty) (b : Built) (ps : Points) (inputs : InputAt) (name : String)
    (j : Nat) (s : OverlapAt Ty) : Prop :=
  NodeInput tc s ∧ ∃ f r part self i, f.name = name ∧ recordBody b f = some r ∧
    b.boundary? r.caller = some self ∧ ps.bodies.parts.findIdx? (·.1 == name) = some i ∧
    (ps.bodies.parts.lookup name).join = some part ∧
    s.opened = openedBy (inputs r part self i).flow.body ∧
    ∀ q, s.pr q = (!q.isApart && (inputs r part self i).raw j q)

def ViewRead (ps : Points) (name : String) (f : FunctionReading) : Prop :=
  let v := f.view
  v.numbered = true ∧ ∃ part, (ps.bodies.parts.lookup name).join = some part ∧
    v.nodes.length = part.body.nodes.length ∧ f.states.length = v.nodes.length

private theorem record_name {b : Built} {f : SourceFn} {r : RecordBody}
    (h : recordBody b f = some r) : r.fn = f := by
  unfold recordBody at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rfl

abbrev CheckedBody (tc : TypeCells Ty) (b : Built) (ps : Points) (inputs : InputAt) (name : String) :=
  { f : FunctionReading // ViewRead ps name f ∧ ∀ j s, f.states[j]? = some s → ReadAt tc b ps inputs name j s }

private theorem mapped_index {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (read : xs.mapM f = some ys) {i : Nat} {y : β} (get : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = some y := by
  induction xs generalizing ys i with
  | nil => cases read; simp at get
  | cons a xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨b, first, tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨bs, rest, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    cases i with
    | zero => cases get; exact ⟨a,rfl,first⟩
    | succ i => exact ih rest get

private theorem size_mapM {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact congrArg Nat.succ (ih rest)

abbrev AnswerAt (tc : TypeCells Ty) (points : PointInputs) :=
  { x : Nat × OverlapAt Ty // NodeInput tc x.2 ∧ x.2.opened = openedBy points.flow.body ∧ ∀ q, x.2.pr q = (!q.isApart && points.raw x.1 q) }

private theorem answerAt {tc : TypeCells Ty} {points : PointInputs} {n : Nat}
    {answers : List (AnswerAt tc points)} {states : List (AnswerAt tc points)}
    (read : (List.range n).mapM (fun j => answers.find? (·.val.1 == j)) = some states)
    {j : Nat} {s : OverlapAt Ty} (get : (states.map (·.val.2))[j]? = some s) :
    NodeInput tc s ∧ s.opened = openedBy points.flow.body ∧ ∀ q, s.pr q = (!q.isApart && points.raw j q) := by
  rw [List.getElem?_map] at get
  obtain ⟨a, hit, rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨i, key, here⟩ := mapped_index read hit
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp key
  have eq : a.val.1 = j := by simpa using List.find?_some here
  rw [← eq]
  exact a.property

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

structure NodeReading (d : FunctionReader) where
  exchanges : List (Nat × ExchangeOperands) := []
  nodes : List (NodeView Ty)
  effects : List (Nat × List PathAccess) := []
  aliases : List (Nat × List (String × String)) := []
  answers : List (AnswerAt d.input.cells d.points) := []
  sites : List (Nat × Modules.Site) := []

structure StatementReader where
  reader : FunctionReader
  pos : SPos
  i : Nat
  stmt : Modules.StmtW
  tree : Tree
  delayed : Bool

structure CallCursor (d : FunctionReader) where
  out : NodeReading d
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
def StatementReader.accesses (s : StatementReader) (cur : CallCursor s.reader) (phase j : Nat)
    (use : CallUse) : Option (List (Nat × List PathAccess)) := do
  let mut effects := cur.out.effects
  if phase == 0 && !cur.began then
    let a ← s.reader.r.contributions use.places s.i s.stmt (!s.delayed) true
    effects := (j, a) :: effects
  if phase == 1 && cur.pending then
    let a ← s.reader.r.contributions use.places s.i s.stmt true false
    effects := (j, a) :: effects
  return effects

/-- Exchange operands contribute accesses without consuming a boundary call. -/
def StatementReader.exchangesAt (s : StatementReader) (cur : CallCursor s.reader)
    (j : Nat) (exchange : Option Nat) (use : CallUse) : Option (List (Nat × ExchangeOperands)) := do
  let d := s.reader
  let mut exchanges := cur.out.exchanges
  if exchange.isSome then
    let [c] ← s.stmt.calls.filterM (fun c => (· == .exchange) <$> d.r.callKind s.i c) | none
    let args ← c.args.mapM fun (_, a) => do
      match a with
      | .borrow p =>
        let places ← use.places.read p
        return (places.paths, places.offsets)
      | .read p =>
        let places ← use.places.read p
        return (places.paths, [])
      | _ => none
    let offsets := args.zipIdx.flatMap fun ((_, reads), arg) => reads.map (arg, ·)
    exchanges := (j, ⟨args.map (·.1), offsets⟩) :: exchanges
  return exchanges

/-- Only an event-bearing subnode consumes a written boundary call. -/
def StatementReader.visit (s : StatementReader) (cur : CallCursor s.reader) (atNode : Nat × Nat) :
    Option (CallCursor s.reader) := do
  let (phase, j) := atNode
  let prior ← s.prior j
  let d := s.reader
  let node ← d.part.body.nodes[j]?
  let exchange := node.evs.findIdx? fun
    | .swap .. => true
    | _ => false
  let facts := d.points.facts j
  let some checked := nodeUse d.r d.input d.points.flow s.pos s.i j ((prior <|> exchange).getD 0)
    facts.positions facts.captures (d.points.raw j) | none
  let use := checked.val
  let exchanges ← s.exchangesAt cur j exchange use
  let effects ← s.accesses cur phase j use
  let aliases := if use.env.aliases.isEmpty then cur.out.aliases else (j, use.env.aliases) :: cur.out.aliases
  let out := { cur.out with effects, aliases, exchanges, answers := ⟨(j, use.node), checked.property⟩ :: cur.out.answers }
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

def NodeReading.finish {d : FunctionReader} (out : NodeReading d) (j : Nat) (finish : NodeView Ty) : Option (NodeReading d) :=
  match finish, out.nodes[j]? with
  | .other, _ | .ret _, some (.tail ..) => some out
  | _, some .other => some { out with nodes := out.nodes.set j finish }
  | _, _ => none

def FunctionReader.statement (d : FunctionReader) (out : NodeReading d) (pos : SPos) : Option (NodeReading d) := do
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
    (f : SourceFn) : Option (CheckedBody I.cells b ps inputs f.name) := do
  let record ← recorded (recordBody b f)
  let r := record.val
  let boundary ← recorded (b.boundary? r.caller)
  let self := boundary.val
  let partAt ← recorded (ps.bodies.parts.lookup f.name).join
  let part := partAt.val
  let fn ← recorded (ps.bodies.parts.findIdx? (·.1 == f.name))
  let points := inputs r part self fn.val
  let flow := points.flow
  guard flow.analysis.converged
  let reader : FunctionReader := ⟨ps, b, o, I, prog, f, r, part, points⟩
  let positions := (part.points.map fun p => p.1.1).eraseDups
  let out ← positions.foldlM reader.statement { nodes := List.replicate part.body.nodes.length .other }
  let nodes := out.nodes
  let answers := out.answers
  let effects := out.effects
  let aliases := out.aliases
  let exchanges := out.exchanges
  let sites := out.sites
  let states ← recorded ((List.range nodes.length).mapM fun j => answers.find? (·.val.1 == j))
  let control ← ps.checkedControl r nodes fun j => (effects.lookup j).getD []
  let view := control.val.1
  let written := control.val.2
  return ⟨⟨{ view with aliases, exchanges := exchanges.reverse }, states.val.map (·.val.2), sites ++ written, flow.analysis⟩, by
    have same : r.fn = f := record_name record.property
    refine ⟨⟨control.property.1, ?_⟩, ?_⟩
    · obtain ⟨part,lookup,len,equal⟩ := control.property.2
      rw [same] at lookup
      refine ⟨part,lookup,len,?_⟩
      dsimp only
      rw [List.length_map,size_mapM states.property,List.length_range]
      exact equal.symm
    intro j s get
    have h := answerAt (n := nodes.length) (answers := answers) states.property get
    exact ⟨h.1, f, r, part, self, fn.val, rfl, record.property, boundary.property, fn.property, partAt.property, h.2⟩⟩

abbrev ResultAt (tc : TypeCells Ty) (b : Built) (ps : Points) (inputs : InputAt) :=
  Σ name : String, Option (CheckedBody tc b ps inputs name)

def readingsOf {tc b ps inputs} (xs : List (ResultAt tc b ps inputs)) :=
  xs.filterMap fun x => x.2.map fun f => (x.1, f.val)

private theorem lookupInput {tc b ps inputs} (name : String) (f : FunctionReading)
    (xs : List (ResultAt tc b ps inputs)) (h : (readingsOf xs).lookup name = some f) :
    ViewRead ps name f ∧ ∀ j s, f.states[j]? = some s → ReadAt tc b ps inputs name j s := by
  induction xs with
  | nil => cases h
  | cons pair xs ih =>
    rcases pair with ⟨n, _ | checked⟩
    · exact ih h
    · change ((n, checked.val) :: readingsOf xs).lookup name = some f at h
      simp only [List.lookup] at h
      split at h
      · rename_i same
        cases h
        have eq := eq_of_beq same
        subst n
        exact checked.property
      · exact ih h

/-- Number source bodies once. Supplied functions have boundaries and
no source nodes. The preliminary program is used for signatures only. -/
def readCallsChecked (b : Built) (o : Outer) (sites : List SourceSite) :
    Except (List ReadBodies.UnreadForm) CallReading := do
  let ps ← readPointsChecked b o sites
  let I := chapterInput b o ps.code.base.params
  let inputs := ps.inputs b o I
  let prog := functionsOf b o (fun _ => none)
  let results : List (ResultAt I.cells b ps inputs) := b.source.fns.map fun f => ⟨f.name, readFunction ps b o I inputs prog f⟩
  let bad := results.filterMap fun ⟨name, body⟩ =>
    if body.isSome then none else
      some ({ fn := name, site := (b.callable? name).map (·.site)
              form := .form "unread call body" } : ReadBodies.UnreadForm)
  if !bad.isEmpty then throw bad
  let readings := readingsOf results
  let functions := functionsOf b o fun name => (readings.lookup name).map FunctionReading.view
  return ⟨ps, functions, readings, I.cells, headerPlaces I functions⟩

theorem viewOrigin {b : Built} {o : Outer} {sites : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o sites = .ok c) {name : String} {f : FunctionReading}
    (get : c.readings.lookup name = some f) : ViewRead c.points name f := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact (lookupInput name f _ get).1

/-- There is a real input at every node in the returned view. -/
theorem viewNode {b : Built} {o : Outer} {sites : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o sites = .ok c) {name : String} {f : FunctionReading}
    (get : c.readings.lookup name = some f) {j : Nat} (lt : j < f.view.nodes.length) :
    ReadAt c.cells b c.points (c.points.inputs b o (chapterInput b o c.points.code.base.params))
      name j (c.nodeStates name j) := by
  obtain ⟨_,_,_,_,size⟩ := viewOrigin read get
  have lt' : j < f.states.length := size.symm ▸ lt
  unfold CallReading.nodeStates
  rw [get,Option.bind_some,List.getElem?_eq_getElem lt']
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact (lookupInput name f _ get).2 j _ (List.getElem?_eq_getElem lt')

theorem nodeOrigin {b : Built} {o : Outer} {sites : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o sites = .ok c) (name : String) (j : Nat) :
    NodeInput c.cells (c.nodeStates name j) ∧
      (∀ q, (c.nodeStates name j).pr q = false) ∨
    ReadAt c.cells b c.points (c.points.inputs b o (chapterInput b o c.points.code.base.params))
      name j (c.nodeStates name j) := by
  unfold CallReading.nodeStates
  cases eq : c.readings.lookup name with
  | none => exact .inl ⟨⟨rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  | some f =>
    simp only [Option.bind_some]
    cases get : f.states[j]? with
    | none => exact .inl ⟨⟨rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
    | some s =>
      unfold readCallsChecked at read
      cases ps : readPointsChecked b o sites with
      | error => rw [ps] at read; cases read
      | ok pts =>
        rw [ps] at read
        simp only [bind, Except.bind] at read
        split at read <;> cases read
        exact .inr ((lookupInput name f _ eq).2 j s get)

theorem nodeInput {b : Built} {o : Outer} {sites : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o sites = .ok c) (name : String) (j : Nat) :
    NodeInput c.cells (c.nodeStates name j) := by
  rcases nodeOrigin read name j with h | h
  · exact h.1
  · exact h.1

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

private theorem sourceBoundary {ps : Points} {b : Built} {o : Outer} {I : ChapterInput}
    {inputs : InputAt} {prog : Prog Ty RelClause} {f : SourceFn}
    (ok : (readFunction ps b o I inputs prog f).isSome = true) :
    ∃ c, b.callable? f.name = some c ∧ (Modules.definitionOf b.parts.raw c.inst.fn).isSome = true ∧
      (b.boundary? c).isSome = true := by
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp ok
  unfold readFunction at read
  obtain ⟨r,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨bd,_,_⟩ := Option.bind_eq_some_iff.mp read
  have recd := r.property
  have boundary := Option.isSome_iff_exists.mpr ⟨_,bd.property⟩
  unfold recordBody at recd
  obtain ⟨c,atName,recd⟩ := Option.bind_eq_some_iff.mp recd
  obtain ⟨⟨_,_,_⟩,defn,recd⟩ := Option.bind_eq_some_iff.mp recd
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp recd
  rw [← Option.some.inj eq] at boundary
  exact ⟨c,atName,Option.isSome_iff_exists.mpr ⟨_,defn⟩, boundary⟩

private theorem readingSome {tc b ps inputs name} {xs : List (ResultAt tc b ps inputs)}
    {f : CheckedBody tc b ps inputs name} (mem : ⟨name,some f⟩ ∈ xs) :
    ((readingsOf xs).lookup name).isSome = true := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · change (((name,f.val) :: readingsOf xs).lookup name).isSome = true
      simp
    · rcases pair with ⟨n, _ | checked⟩
      · exact ih tail
      · change (((n,checked.val) :: readingsOf xs).lookup name).isSome = true
        rw [List.lookup_cons]
        split
        · rfl
        · exact ih tail

theorem sourceView {b : Built} {o : Outer} {sites : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o sites = .ok c) {f : SourceFn} (mem : f ∈ b.source.fns) :
    (c.readings.lookup f.name).isSome = true ∧
    ∃ h, b.callable? f.name = some h ∧ (Modules.definitionOf b.parts.raw h.inst.fn).isSome = true ∧
      (b.boundary? h).isSome = true := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    · rename_i good
      cases read
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, List.filterMap_eq_nil_iff] at good
      have hit := good _ (List.mem_map_of_mem mem)
      dsimp only at hit
      split at hit
      · rename_i present
        refine ⟨?_,sourceBoundary present⟩
        obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp present
        apply readingSome (f := x)
        exact List.mem_map.mpr ⟨f,mem,by rw [hx]⟩
      · contradiction

end Kernel.ReadProgram
