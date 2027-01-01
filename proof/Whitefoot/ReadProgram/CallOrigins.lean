module

public import Whitefoot.ArgumentOffsets
public import Whitefoot.ReadProgram.ReaderLinks
public import Whitefoot.TypeProof.Names

/-! # The source occurrence of a call in the final function view -/

@[expose] public section

namespace Kernel.ReadProgram

private theorem set_origin {xs : List (NodeView Ty)} {j k : Nat} {x n : NodeView Ty}
    (hit : (xs.set k x)[j]? = some n) : xs[j]? = some n ∨ (j = k ∧ n = x) := by
  obtain ⟨lt, atJ⟩ := List.getElem?_eq_some_iff.mp hit
  by_cases eq : j = k
  · subst k
    simp at atJ
    exact .inr ⟨rfl, atJ.symm⟩
  · exact .inl (List.getElem?_eq_some_iff.mpr ⟨by simpa using lt, by
      simpa [List.getElem_set, eq, Ne.symm eq] using atJ⟩)

/-- Only subnodes with call, update or start events consume a call. -/
def StatementReader.consumes (s : StatementReader) (p : Nat × Nat) : Bool :=
  ((s.prior p.2).join).isSome

def StatementReader.inserted (s : StatementReader) (p : Nat × Nat) (c : Modules.CallW)
    (node : NodeView Ty) : Prop :=
  ∃ prior use, s.prior p.2 = some (some prior) ∧ s.useAt p.2 prior = some use ∧
    s.reader.r.callNode s.reader.ps s.reader.o s.reader.prog s.reader.input s.reader.points.flow
      (s.point p.1) s.i s.stmt s.tree c use = some node

theorem StatementReader.visit_origin {s : StatementReader} {cur next : CallCursor s.reader}
    {p : Nat × Nat} (run : s.visit cur p = some next) :
    next.remaining = cur.remaining.drop (if s.consumes p then 1 else 0) ∧
    ∀ (j : Nat) node, next.out.nodes[j]? = some node →
      cur.out.nodes[j]? = some node ∨
      (j = p.2 ∧ ∃ c, cur.remaining[0]? = some c ∧ s.inserted p c node) := by
  obtain ⟨ph, k⟩ := p
  unfold visit at run
  obtain ⟨prior, hp, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨node, _, run⟩ := Option.bind_eq_some_iff.mp run
  try dsimp only at run
  split at run <;> try contradiction
  rename_i checked hu
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨effects, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases prior with
  | none =>
    cases run
    exact ⟨by simp [consumes, hp], fun _ _ h => .inl h⟩
  | some prior =>
    have used : s.useAt k prior = some checked.val := by
      unfold nodeUse at hu
      split at hu
      · contradiction
      · next u eq =>
        cases hu
        exact eq
    try dsimp only at run
    split at run
    · rename_i c rest rem
      obtain ⟨kind, made, run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      refine ⟨by simp [consumes, hp, rem], ?_⟩
      intro j node hit
      rcases set_origin (xs := cur.out.nodes) (k := k) (x := kind) hit with old | ⟨eq, rfl⟩
      · exact .inl old
      · exact .inr ⟨eq, c, by rw [rem]; rfl, prior, checked.val, hp, used, made⟩
    · cases run

/-- The call comes from the ordinal counted on this very prefix. In
particular, earlier plain return expressions contribute no call. -/
theorem StatementReader.visits_origin {s : StatementReader} {cur out : CallCursor s.reader}
    {js : List (Nat × Nat)} {j : Nat} {node : NodeView Ty}
    (run : js.foldlM s.visit cur = some out) (hit : out.out.nodes[j]? = some node) :
    cur.out.nodes[j]? = some node ∨
    ∃ before : List (Nat × Nat), ∃ ph after c, js = before ++ (ph, j) :: after ∧
      cur.remaining[(before.filter s.consumes).length]? = some c ∧ s.inserted (ph, j) c node := by
  induction js generalizing cur with
  | nil => cases run; exact .inl hit
  | cons p js ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨remaining, origin⟩ := visit_origin step
    rcases ih rest with earlier | ⟨before, ph, after, c, eq, atCall, made⟩
    · rcases origin j node earlier with old | ⟨rfl, c, atCall, made⟩
      · exact .inl old
      · exact .inr ⟨[], p.1, js, c, rfl, atCall, made⟩
    · refine .inr ⟨p :: before, ph, after, c, by rw [eq]; rfl, ?_, made⟩
      rw [remaining, List.getElem?_drop] at atCall
      cases used : s.consumes p <;> simpa [used, Nat.add_comm] using atCall

/-- The control graph numbers additional vertices for empty chains and
invariants. Its executable nodes are exactly those supplied by the reader. -/
theorem Points.control_nodes {ps : Points} {r : RecordBody} {nodes : List (NodeView Ty)}
    {effects : Nat → List PathAccess} {view : BodyView Ty} {written : List (Nat × Modules.Site)}
    (made : ps.control r nodes effects = some (view, written)) : view.nodes = nodes := by
  obtain ⟨result, made, value⟩ := Option.map_eq_some_iff.mp made
  unfold checkedControl at made
  -- Body and length, the five graph-building loops, starter edges,
  -- three distinguished vertices and the numbering check.
  iterate 11 obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
  try dsimp only at made
  split at made <;> try contradiction
  cases made
  cases value
  rfl

private theorem finish_no_call {r : RecordBody} {pos : SPos} {tree : Tree} {i : Nat}
    {stmt : Modules.StmtW} {last : NodeView Ty}
    (made : r.finishNode pos tree i stmt = some last) : last.callSite? = none := by
  unfold RecordBody.finishNode at made
  dsimp only at made
  split at made
  · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    cases made
    rfl
  · split at made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Option.bind_eq_some_iff.mp made
      cases made
      rfl
    · cases made
  · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    unfold matchNode at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    cases made
    rfl
  · cases made
    rfl

private theorem before_finish {d : FunctionReader} {out final : NodeReading d} {k j : Nat} {last node : NodeView Ty}
    {site : CallSite} (made : out.finish k last = some final) (noCall : last.callSite? = none)
    (hit : final.nodes[j]? = some node) (call : node.callSite? = some site) :
    out.nodes[j]? = some node := by
  unfold NodeReading.finish at made
  split at made <;> cases made <;> try exact hit
  all_goals
    rcases set_origin hit with old | ⟨_, eq⟩
    · exact old
    · rw [eq, noCall] at call
      contradiction

/-- The witnesses include the original statement, the boundary ordinal
among its calls and the event prefix at which that occurrence was read. -/
def FunctionReader.Origin (d : FunctionReader) (pos : SPos) (j : Nat) (node : NodeView Ty) : Prop :=
  ∃ s : StatementReader, ∃ calls : List Modules.CallW, ∃ before : List (Nat × Nat), ∃ ph after c,
    s.reader = d ∧ s.pos = pos ∧ d.r.statement pos = some (s.i, s.stmt) ∧
    stmtAt d.f.body pos = some s.tree ∧ d.r.boundaryCalls s.i s.stmt = some calls ∧
    d.subnodes pos = some (before ++ (ph, j) :: after) ∧
    calls[(before.filter s.consumes).length]? = some c ∧ s.inserted (ph, j) c node

theorem FunctionReader.statement_origin {d : FunctionReader} {pos : SPos} {out final : NodeReading d}
    {j : Nat} {node : NodeView Ty} {site : CallSite}
    (made : d.statement out pos = some final) (hit : final.nodes[j]? = some node)
    (call : node.callSite? = some site) :
    out.nodes[j]? = some node ∨ d.Origin pos j node := by
  unfold statement at made
  obtain ⟨⟨i, stmt⟩, recorded, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨tree, written, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨calls, selected, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨js, nodes, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨cur, visits, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, finish, made⟩ := Option.bind_eq_some_iff.mp made
  have earlier := before_finish made (finish_no_call finish) hit call
  rcases StatementReader.visits_origin visits earlier with old | ⟨pre, ph, post, c, eq, atCall, inserted⟩
  · exact .inl old
  · right
    subst js
    exact ⟨⟨d, pos, i, stmt, tree, _⟩, calls, pre, ph, post, c, rfl, rfl, recorded, written, selected,
      nodes, atCall, inserted⟩

theorem FunctionReader.statements_origin {d : FunctionReader} {positions : List SPos}
    {out final : NodeReading d} {j : Nat} {node : NodeView Ty} {site : CallSite}
    (made : positions.foldlM d.statement out = some final) (hit : final.nodes[j]? = some node)
    (call : node.callSite? = some site) :
    out.nodes[j]? = some node ∨ ∃ pos ∈ positions, d.Origin pos j node := by
  induction positions generalizing out with
  | nil => cases made; exact .inl hit
  | cons p ps ih =>
    rw [List.foldlM_cons] at made
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp made
    rcases ih rest with earlier | ⟨q, mem, origin⟩
    · rcases statement_origin step earlier call with old | origin
      · exact .inl old
      · exact .inr ⟨p, List.mem_cons_self, origin⟩
    · exact .inr ⟨q, List.mem_cons_of_mem _ mem, origin⟩

/-- All inputs are taken from this successful function reading, including
the convergence check and the results of the ownership pass. -/
theorem readFunction_origin {ps : Points} {b : Built} {o : Outer} {I : ChapterInput}
    {inputs : RecordBody → ReadBodies.ReadBody Ty → Boundary Ty RelClause → Nat → PointInputs}
    {prog : Prog Ty RelClause} {f : SourceFn} {body : FunctionReading}
    {j : Nat} {node : NodeView Ty} {site : CallSite}
    (reading : (readFunction ps b o I inputs prog f).map Subtype.val = some body)
    (hit : body.view.nodes[j]? = some node) (call : node.callSite? = some site) :
    ∃ r self part fn pos, recordBody b f = some r ∧ b.boundary? r.caller = some self ∧
      (ps.bodies.parts.lookup f.name).join = some part ∧
      ps.bodies.parts.findIdx? (·.1 == f.name) = some fn ∧
      (inputs r part self fn).flow.analysis = body.analysis ∧ body.analysis.converged = true ∧
      FunctionReader.Origin ⟨ps, b, o, I, prog, f, r, part, inputs r part self fn⟩ pos j node := by
  obtain ⟨result, read, rfl⟩ := Option.map_eq_some_iff.mp reading
  unfold readFunction at read
  obtain ⟨r, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨self, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨part, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨fn, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, checked, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨out, statements, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨ctrl, control, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  change ctrl.val.1.nodes[j]? = some node at hit
  have projected : ps.control r.val out.nodes (fun j => (out.effects.lookup j).getD []) =
      some (ctrl.val.1, ctrl.val.2) := Option.map_eq_some_iff.mpr ⟨ctrl, control, rfl⟩
  rw [Points.control_nodes projected] at hit
  rcases FunctionReader.statements_origin statements hit call with initial | ⟨pos, _, origin⟩
  · change (List.replicate part.val.body.nodes.length (NodeView.other : NodeView Ty))[j]? = some node at initial
    rw [List.getElem?_replicate] at initial
    split at initial <;> cases initial
    cases call
  · refine ⟨r.val, self.val, part.val, fn.val, pos, r.property, self.property, part.property, fn.property, rfl, ?_, origin⟩
    unfold guard at checked
    split at checked
    · assumption
    · contradiction

theorem boundary_cons (f : Fn Ty RelClause) (fs : Prog Ty RelClause) (name : String) :
    boundaryOf (f :: fs) name = if f.name == name then some f.boundary else boundaryOf fs name := by
  simp only [boundaryOf, Prog.fn?, List.find?_cons]
  cases (f.name == name) <;> rfl

/-- Installing the resolved bodies leaves every declaration lookup intact,
including first-match order and the supplied and host functions. -/
theorem installed_boundary (b : Built) (o : Outer) (bodies : String → Option (BodyView Ty)) (name : String) :
    boundaryOf (functionsOf b o bodies) name = boundaryOf (functionsOf b o (fun _ => none)) name := by
  unfold functionsOf
  generalize b.callables = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    by_cases bodied : c.bodied = true
    · cases b.boundary? c <;>
        simp only [bodied, ↓reduceIte, Option.map_none, Option.map_some,
          List.cons_append, boundary_cons, ih]
    · cases b.hostFn c <;>
        simp only [bodied, Bool.false_eq_true, ↓reduceIte, List.cons_append, boundary_cons, ih]

/-- A call of the completed reading, with its ordinal in the statement,
the phase and event at which it was made and the declaration it used. -/
theorem FunctionReader.Origin.call {d : FunctionReader} {pos : SPos} {j : Nat}
    {node : NodeView Ty} {site : CallSite} (origin : d.Origin pos j node)
    (atSite : node.callSite? = some site) :
    ∃ i stmt tree calls, ∃ pre : List (Nat × Nat), ∃ ph post c prior use callee,
      d.r.statement pos = some (i, stmt) ∧ stmtAt d.f.body pos = some tree ∧
      d.r.boundaryCalls i stmt = some calls ∧ d.subnodes pos = some (pre ++ (ph, j) :: post) ∧
      ∃ s : StatementReader, s.reader = d ∧ s.pos = pos ∧ s.i = i ∧ s.stmt = stmt ∧ s.tree = tree ∧
        calls[(pre.filter s.consumes).length]? = some c ∧
        s.prior j = some (some prior) ∧ s.useAt j prior = some use ∧
        callTarget d.r.built d.o d.r.caller.inst c = some site.callee ∧
        boundaryOf d.prog site.callee = some callee ∧ CallGroups use.places callee c site := by
  obtain ⟨s, calls, pre, ph, post, c, rfl, rfl, stmt, tree, selected, nodes, atCall,
    prior, use, event, used, inserted⟩ := origin
  obtain ⟨callee, target, boundary, groups⟩ := RecordBody.callNode_groups (StatementReader.fresh_offsets used) inserted atSite
  exact ⟨s.i, s.stmt, s.tree, calls, pre, ph, post, c, prior, use, callee, stmt, tree, selected,
    nodes, s, rfl, rfl, rfl, rfl, rfl, atCall, event, used, target, boundary, groups⟩

theorem reading_boundary {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked b o sites = .ok calls) (name : String) :
    boundaryOf calls.functions name = boundaryOf (functionsOf b o (fun _ => none)) name := by
  rw [(Declarations.callFunctions read).1]
  exact installed_boundary _ _ _ _

theorem RecordBody.statement_site {r : RecordBody} {pos : SPos} {i : Nat} {stmt : Modules.StmtW}
    {tree : Tree} (written : stmtAt r.fn.body pos = some tree)
    (selected : r.statement pos = some (i, stmt)) :
    r.scope.d.stmts[i]? = some stmt ∧ r.built.siteOf (ReadBodies.evaluatedNode tree) = some stmt.site := by
  unfold statement at selected
  rw [written] at selected
  obtain ⟨_, eq, selected⟩ := Option.bind_eq_some_iff.mp selected
  cases eq
  obtain ⟨site, found, selected⟩ := Option.bind_eq_some_iff.mp selected
  have test := List.find?_some selected
  have same : stmt.site = site := beq_iff_eq.mp test
  exact ⟨L3.indexed_iff.mp (List.mem_of_find?_eq_some selected), by rw [same]; exact found⟩

/-- The production reader supplies the ownership analysis, occurrence and
boundary. The caller need only identify a call in the returned view. -/
theorem production_origin {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    {name : String} {body : FunctionReading} {j : Nat} {node : NodeView Ty} {site : CallSite}
    (read : readCallsChecked b o sites = .ok calls) (mem : (name, body) ∈ calls.readings)
    (hit : body.view.nodes[j]? = some node) (atSite : node.callSite? = some site) :
    let ps := calls.points
    let I := chapterInput b o ps.code.base.params
    ∃ f ∈ b.source.fns, ∃ r self part fn pos,
      f.name = name ∧ recordBody b f = some r ∧ r.built = b ∧ r.fn = f ∧
      b.boundary? r.caller = some self ∧ (ps.bodies.parts.lookup f.name).join = some part ∧
      ps.bodies.parts.findIdx? (·.1 == f.name) = some fn ∧
      (ps.inputs b o I r part self fn).flow.analysis = body.analysis ∧ body.analysis.converged = true ∧
      FunctionReader.Origin ⟨ps, b, o, I, functionsOf b o (fun _ => none), f, r, part,
        ps.inputs b o I r part self fn⟩ pos j node ∧
      boundaryOf calls.functions site.callee =
        boundaryOf (functionsOf b o (fun _ => none)) site.callee := by
  obtain ⟨_, f, source, named, made⟩ := reading_origin read mem
  obtain ⟨r, self, part, fn, pos, record, boundary, found, index, analysis, converged, origin⟩ :=
    readFunction_origin made hit atSite
  refine ⟨f, source, r, self, part, fn, pos, named, record, ?_, ?_, boundary, found, index, analysis,
    converged, origin, reading_boundary read _⟩
  all_goals
    unfold recordBody at record
    obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
    obtain ⟨⟨_, _, _⟩, _, record⟩ := Option.bind_eq_some_iff.mp record
    obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
    cases record
    rfl

/-- Tie the event ordinal to the written call and, for a return, the
original result ordinal. Each count is made on the corresponding prefix. -/
theorem RecordBody.return_origin {r : RecordBody} {i : Nat} {stmt : Modules.StmtW}
    {calls : List Modules.CallW} {c : Modules.CallW} {n : Nat} {es : List Modules.ExprW}
    (selected : r.boundaryCalls i stmt = some calls) (hit : calls[n]? = some c)
    (ret : stmt.kind = .ret es) :
    ∃ item k : Nat, ∃ kinds, es[item]? = some (.call c) ∧
      k = ((es.take item).flatMap itemCalls).length ∧ stmt.calls[k]? = some c ∧
      stmt.calls.mapM (r.callKind i) = some kinds ∧ r.callKind i c = some .boundary ∧
      n = (((stmt.calls.zip kinds).take k).filterMap fun (call, kind) =>
        if kind == .boundary then some call else none).length := by
  obtain ⟨k, kinds, mapped, written, classified, ordinal⟩ := boundary_origin selected hit
  obtain ⟨item, atItem, counted⟩ := return_call_position ret written
  exact ⟨item, k, kinds, atItem, counted, written, mapped, classified, ordinal⟩

/-- The row resolver projects the selected function's installed name and
ordered parameter modes. In particular the specialization index, not the
spelling of the prelude function, identifies the boundary. -/
theorem row_target_origin {b : Built} {o : Outer} {sel : Selected} {caller : String}
    {offset : Nat} {target : CallTarget}
    (hit : (rowInputs b o sel).target caller offset = some target) :
    ∃ fn : Fn Ty RelClause, target.name = fn.name ∧
      target.params = fn.boundary.params.map (fun p => (p.name, p.mode)) ∧
      ((∃ i : Nat, ∃ app spec, (o.names b).lookup (caller, offset) = some (.supplied i) ∧
          o.apps[i]? = some (app, spec) ∧ app.id = fn.name ∧ spec.fn = fn ∧
          target = Prelude.suppliedTarget b.relationInput.cells app i fn) ∨
        ∃ ends, (o.names b).lookup (caller, offset) = some (.host fn ends) ∧
          target = Prelude.hostTarget b.relationInput.cells fn ends) := by
  unfold rowInputs Prelude.linkedParams at hit
  dsimp only at hit
  split at hit
  · rename_i i named
    obtain ⟨app, fn, ha, hf, eq, rfl⟩ := Prelude.targetAtIndex_origin hit
    rw [List.getElem?_map] at ha hf
    obtain ⟨⟨a, spec⟩, atIndex, same⟩ := Option.map_eq_some_iff.mp ha
    rw [atIndex] at hf
    change a = app at same
    subst app
    exact ⟨fn, rfl, rfl, .inl ⟨i, a, spec, named, atIndex, eq, Option.some.inj hf, rfl⟩⟩
  · rename_i fn ends named
    cases hit
    exact ⟨fn, rfl, rfl, .inr ⟨ends, named, rfl⟩⟩
  · rename_i app ends named
    have mem := ReadRecords.mem_of_lookup named
    unfold Outer.names at mem
    obtain ⟨c, _, key⟩ := List.mem_filterMap.mp mem
    unfold Outer.link at key
    split at key <;> obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp key <;> cases eq
  · cases hit

/-- The first linked occurrence at the key. Keep the original prefix even
when some earlier calls have no entry in the linked name table. -/
private theorem first_link {o : Outer} {b : Built} {xs : List OuterCall} {key : String × Nat}
    {name : Prelude.CallName} (hit : (xs.filterMap (o.link b)).lookup key = some name) :
    ∃ pre : List OuterCall, ∃ c post, xs = pre ++ c :: post ∧ (pre.filterMap (o.link b)).lookup key = none ∧
      o.link b c = some (key, name) := by
  induction xs with
  | nil => cases hit
  | cons c xs ih =>
    rw [List.filterMap_cons] at hit
    cases h : o.link b c with
    | none =>
      rw [h] at hit
      obtain ⟨pre, a, post, eq, absent, found⟩ := ih hit
      exact ⟨c :: pre, a, post, by rw [eq]; rfl, by rw [List.filterMap_cons, h]; exact absent, found⟩
    | some pair =>
      obtain ⟨k, v⟩ := pair
      rw [h] at hit
      change ((k, v) :: xs.filterMap (o.link b)).lookup key = some name at hit
      rw [List.lookup_cons] at hit
      cases same : key == k with
      | true =>
        rw [same] at hit
        have eq := beq_iff_eq.mp same
        cases eq
        cases hit
        exact ⟨[], c, xs, rfl, rfl, h⟩
      | false =>
        rw [same] at hit
        obtain ⟨pre, a, post, eq, absent, found⟩ := ih hit
        refine ⟨c :: pre, a, post, by rw [eq]; rfl, ?_, found⟩
        rw [List.filterMap_cons, h]
        change ((k, v) :: pre.filterMap (o.link b)).lookup key = none
        rw [List.lookup_cons, same]
        exact absent

/-- The application at the linked index has the identifier that selected
it, including when another call uses the same specialization. -/
theorem linked_call_origin {b : Built} {o : Outer} {sel : Selected} {caller : String}
    {offset : Nat} {target : CallTarget}
    (hit : (rowInputs b o sel).target caller offset = some target) :
    ∃ pre : List OuterCall, ∃ c post, o.calls = pre ++ c :: post ∧
      (pre.filterMap (o.link b)).lookup (caller, offset) = none ∧
      c.caller = caller ∧ c.offset = offset ∧
      target.name = (match c.called with | .inl a => a.1.id | .inr h => h.name) := by
  obtain ⟨fn, name, _, supplied | host⟩ := row_target_origin hit
  · obtain ⟨i, app, spec, named, atIndex, idEq, _, _⟩ := supplied
    obtain ⟨pre, c, post, eq, absent, linked⟩ := first_link (xs := o.calls) (o := o) (b := b) named
    refine ⟨pre, c, post, eq, absent, ?_⟩
    unfold Outer.link at linked
    cases kind : c.called with
    | inr h =>
      rw [kind] at linked
      obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp linked
      cases bad
    | inl a =>
      rw [kind] at linked
      obtain ⟨k, index, same⟩ := Option.map_eq_some_iff.mp linked
      obtain ⟨key, label⟩ := Prod.mk.inj same
      cases label
      obtain ⟨lt, test, _⟩ := List.findIdx?_eq_some_iff_getElem.mp index
      rw [List.getElem?_eq_getElem lt] at atIndex
      rw [Option.some.inj atIndex] at test
      exact ⟨(Prod.mk.inj key).1, (Prod.mk.inj key).2, name.trans (idEq.symm.trans (beq_iff_eq.mp test))⟩
  · obtain ⟨ends, named, _⟩ := host
    obtain ⟨pre, c, post, eq, absent, linked⟩ := first_link (xs := o.calls) (o := o) (b := b) named
    refine ⟨pre, c, post, eq, absent, ?_⟩
    unfold Outer.link at linked
    cases kind : c.called with
    | inl a =>
      rw [kind] at linked
      obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp linked
      cases bad
    | inr h =>
      rw [kind] at linked
      obtain ⟨g, installed, same⟩ := Option.map_eq_some_iff.mp linked
      obtain ⟨key, label⟩ := Prod.mk.inj same
      cases label
      unfold Built.hostFn at installed
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp installed
      exact ⟨(Prod.mk.inj key).1, (Prod.mk.inj key).2, name⟩

end Kernel.ReadProgram
