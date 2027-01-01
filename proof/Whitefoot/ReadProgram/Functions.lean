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
    (use : CallUse) : Except String (NodeView Ty) := do
  let some target := callTarget r.built o r.caller.inst c | throw "target"
  let some callee := boundaryOf prog target | throw "boundary"
  let some site := callAt I.cells (concreteInstance r.caller.inst) target callee c
      use.places.read use.places.value | throw "arguments"
  let site := { site with starts := (spawnBinding? tree).isSome || (spawnStatement? tree).isSome }
  let some (tail, sole, direct) := r.transferShape i c | throw "transfer shape"
  if tail then
    let some tailFacts := tailAt I.cells I.partDepth flow.body use.state sole direct | throw "tail facts"
    return .tail site tailFacts
  return .call site (destinations ps pt stmt site)

/-- The settled reference analysis is available before reading call
effects. In particular a rejected borrow can leave no target for a
later call. Keep the actual node and function number of the analysis. -/
structure FunctionInput (ps : Points) where
  record : RecordBody
  part : ReadBodies.ReadBody Ty
  number : Nat
  points : PointInputs

def prepareFunction (ps : Points) (b : Built)
    (inputs : RecordBody → ReadBodies.ReadBody Ty → Boundary Ty RelClause → Nat → PointInputs)
    (f : SourceFn) : Option (FunctionInput ps) := do
  let r ← recordBody b f
  let self ← b.boundary? r.caller
  let part ← (ps.bodies.parts.lookup f.name).join
  let fn ← ps.bodies.parts.findIdx? (·.1 == f.name)
  let points := inputs r part self fn
  guard points.flow.analysis.converged
  return ⟨r, part, fn, points⟩

def FunctionInput.failures {ps : Points} (a : FunctionInput ps) :
    List (OwnRejection × Option SourcePt) :=
  a.points.flow.analysis.rejections.map fun issue => (issue, ps.sourcePoint a.number issue.node)

theorem FunctionInput.failure_origin {ps : Points} (a : FunctionInput ps) (issue : OwnRejection)
    (pt : Option SourcePt) :
    (issue, pt) ∈ a.failures ↔ issue ∈ a.points.flow.analysis.rejections ∧
      ps.sourcePoint a.number issue.node = pt := by
  simp only [failures, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨other, member, rfl, located⟩
    exact ⟨member, located⟩
  · rintro ⟨member, located⟩
    exact ⟨issue, member, rfl, located⟩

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

/-- A call's ordinal in the record selects the corresponding occurrence
in the shared numbering. Only its location and event offset come from
the ownership pass. A missing occurrence cannot erase a recorded call. -/
def readFunction (ps : Points) (b : Built) (o : Outer) (I : ChapterInput)
    (inputs : RecordBody → ReadBodies.ReadBody Ty → Boundary Ty RelClause → Nat → PointInputs) (prog : Prog Ty RelClause)
    (f : SourceFn) : Except ReadBodies.UnreadForm (CheckedBody I.cells b ps inputs f.name) := do
  let decl := (b.callable? f.name).map (·.site)
  let missing := fun (site : Option Modules.Site) (what : String) =>
    ({ fn := f.name, site, form := .form s!"unread call body: {what}" } : ReadBodies.UnreadForm)
  let some record := recorded (recordBody b f) |
    throw (missing decl "record")
  let r := record.val
  let some boundary := recorded (b.boundary? r.caller) |
    throw (missing decl "boundary")
  let self := boundary.val
  let some partAt := recorded (ps.bodies.parts.lookup f.name).join |
    throw (missing decl "body")
  let part := partAt.val
  let some fn := recorded (ps.bodies.parts.findIdx? (·.1 == f.name)) |
    throw (missing decl "function number")
  let points := inputs r part self fn.val
  let flow := points.flow
  unless flow.analysis.converged do throw (missing decl "reference convergence")
  -- A failed formation can leave a later operand without a holder. Retain
  -- the existing analysis alongside the stop, without deriving it again.
  let operandStop := fun site why =>
    match flow.analysis.rejections.head? with
    | none => missing site why
    | some issue => missing site s!"{why}, ownership {issue.rule} at node {issue.node}: {issue.payload}"
  let mut nodes := List.replicate part.body.nodes.length (NodeView.other : NodeView Ty)
  let mut effects : List (Nat × List PathAccess) := []
  let mut aliases : List (Nat × List (String × String)) := []
  let mut answers : List (AnswerAt I.cells points) := []
  let mut sites : List (Nat × Modules.Site) := []
  for pos in (part.points.map fun p => p.1.1).eraseDups do
    let some (i, stmt) := r.statement pos |
      throw (missing decl s!"statement {pos}")
    let here := some stmt.site
    let some tree := stmtAt f.body pos |
      throw (missing here "statement tree")
    let some calls := r.boundaryCalls i stmt |
      throw (missing here "call classification")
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
      let some (_, js) := ps.bodies.nodesOf pt |
        throw (missing here s!"nodes at phase {phase}")
      for j in js do
        let some node := part.body.nodes[j]? |
          throw (missing here s!"node {j}")
        let prior := node.evs.findIdx? fun
          | .call .. | .update .. | .start .. => true
          | _ => false
        let facts := points.facts j
        let some checked := nodeUse r I flow pos i j (prior.getD 0) facts.positions facts.captures (points.raw j) |
          throw (missing here s!"operand state at node {j}")
        let use := checked.val
        if !use.env.aliases.isEmpty then aliases := (j, use.env.aliases) :: aliases
        answers := ⟨(j, use.node), checked.property⟩ :: answers
        if phase == 0 && first.isNone then
          first := some j
          let some accesses := r.contributions use.places i stmt (!delayed) true |
            throw (operandStop here s!"effects at node {j}")
          effects := (j, accesses) :: effects
        if phase == 1 && pending then
          pending := false
          let some accesses := r.contributions use.places i stmt true false |
            throw (operandStop here s!"effects at node {j}")
          effects := (j, accesses) :: effects
        last := some j
        if prior.isSome then
          let c :: rest := remaining | throw (missing here s!"call occurrence at node {j}")
          remaining := rest
          let kind ← (r.callNode ps o prog I flow pt i stmt tree c use).mapError fun why =>
            operandStop (some c.site) s!"call {why} at node {j}"
          nodes := nodes.set j kind
          sites := (j, c.site) :: sites
        else
          sites := (j, stmt.site) :: sites
    unless remaining.isEmpty && !pending do throw (missing here "unplaced call or destination")
    let some j := last |
      throw (missing here "last node")
    let some finish := r.finishNode pos tree i stmt |
      throw (missing here "statement exit")
    match finish, nodes[j]? with
    | .other, _ | .ret _, some (.tail ..) => pure ()
    | _, some .other => nodes := nodes.set j finish
    | _, _ => throw (missing here "conflicting exit")
  let some states := recorded ((List.range nodes.length).mapM fun j => answers.find? (·.val.1 == j)) |
    throw (missing decl "node answers")
  let some control := ps.checkedControl r nodes (fun j => (effects.lookup j).getD []) |
    throw (missing decl "control flow")
  let view := control.val.1
  let written := control.val.2
  return ⟨⟨{ view with aliases }, states.val.map (·.val.2), sites ++ written, flow.analysis⟩, by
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
  Σ name : String, Except ReadBodies.UnreadForm (CheckedBody tc b ps inputs name)

def readingsOf {tc b ps inputs} (xs : List (ResultAt tc b ps inputs)) :=
  xs.filterMap fun x => x.2.toOption.map fun f => (x.1, f.val)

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
  let bad := results.filterMap fun x => match x.2 with
    | .error why => some why
    | .ok _ => none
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
    {checked : CheckedBody I.cells b ps inputs f.name}
    (ok : readFunction ps b o I inputs prog f = .ok checked) :
    ∃ c, b.callable? f.name = some c ∧ (Modules.definitionOf b.parts.raw c.inst.fn).isSome = true ∧
      (b.boundary? c).isSome = true := by
  unfold readFunction at ok
  dsimp only at ok
  split at ok
  · rename_i r _
    split at ok
    · rename_i bd _
      have recd := r.property
      have boundary := Option.isSome_iff_exists.mpr ⟨_,bd.property⟩
      unfold recordBody at recd
      obtain ⟨c,atName,recd⟩ := Option.bind_eq_some_iff.mp recd
      obtain ⟨⟨_,_,_⟩,defn,recd⟩ := Option.bind_eq_some_iff.mp recd
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp recd
      rw [← Option.some.inj eq] at boundary
      exact ⟨c,atName,Option.isSome_iff_exists.mpr ⟨_,defn⟩, boundary⟩
    · cases ok
  · cases ok

private theorem readingSome {tc b ps inputs name} {xs : List (ResultAt tc b ps inputs)}
    {f : CheckedBody tc b ps inputs name} (mem : ⟨name,.ok f⟩ ∈ xs) :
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
      · contradiction
      · rename_i x hx
        refine ⟨?_,sourceBoundary hx⟩
        apply readingSome (f := x)
        exact List.mem_map.mpr ⟨f,mem,by rw [hx]⟩

end Kernel.ReadProgram
