module

public import Whitefoot.ArgumentOffsets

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

theorem StatementReader.visit_origin {s : StatementReader} {cur next : CallCursor}
    {p : Nat × Nat} (run : s.visit cur p = some next) :
    next.remaining = cur.remaining.drop (if s.consumes p then 1 else 0) ∧
    ∀ (j : Nat) node, next.out.nodes[j]? = some node →
      cur.out.nodes[j]? = some node ∨
      (j = p.2 ∧ ∃ c, cur.remaining[0]? = some c ∧ s.inserted p c node) := by
  obtain ⟨ph, k⟩ := p
  unfold visit at run
  obtain ⟨prior, hp, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨use, hu, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨effects, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases prior with
  | none =>
    cases run
    exact ⟨by simp [consumes, hp], fun _ _ h => .inl h⟩
  | some prior =>
    dsimp only at run
    split at run
    · rename_i c rest rem
      obtain ⟨kind, made, run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      refine ⟨by simp [consumes, hp, rem], ?_⟩
      intro j node hit
      rcases set_origin (xs := cur.out.nodes) (k := k) (x := kind) hit with old | ⟨eq, rfl⟩
      · exact .inl old
      · exact .inr ⟨eq, c, by rw [rem]; rfl, prior, use, hp, hu, made⟩
    · cases run

/-- The call comes from the ordinal counted on this very prefix. In
particular, earlier plain return expressions contribute no call. -/
theorem StatementReader.visits_origin {s : StatementReader} {cur out : CallCursor}
    {js : List (Nat × Nat)} {j : Nat} {node : NodeView Ty}
    (run : js.foldlM s.visit cur = some out) (hit : out.out.nodes[j]? = some node) :
    cur.out.nodes[j]? = some node ∨
    ∃ (before : List (Nat × Nat)) ph after c, js = before ++ (ph, j) :: after ∧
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
  unfold control at made
  repeat' obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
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

private theorem before_finish {out final : NodeReading} {k j : Nat} {last node : NodeView Ty}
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
  ∃ (s : StatementReader) (calls : List Modules.CallW) (before : List (Nat × Nat)) ph after c,
    s.reader = d ∧ s.pos = pos ∧ d.r.statement pos = some (s.i, s.stmt) ∧
    stmtAt d.f.body pos = some s.tree ∧ d.r.boundaryCalls s.i s.stmt = some calls ∧
    d.subnodes pos = some (before ++ (ph, j) :: after) ∧
    calls[(before.filter s.consumes).length]? = some c ∧ s.inserted (ph, j) c node

theorem FunctionReader.statement_origin {d : FunctionReader} {pos : SPos} {out final : NodeReading}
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
    {out final : NodeReading} {j : Nat} {node : NodeView Ty} {site : CallSite}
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
    (read : readFunction ps b o I inputs prog f = some body)
    (hit : body.view.nodes[j]? = some node) (call : node.callSite? = some site) :
    ∃ r self part fn pos, recordBody b f = some r ∧ b.boundary? r.caller = some self ∧
      (ps.bodies.parts.lookup f.name).join = some part ∧
      ps.bodies.parts.findIdx? (·.1 == f.name) = some fn ∧
      (inputs r part self fn).flow.analysis = body.analysis ∧ body.analysis.converged = true ∧
      FunctionReader.Origin ⟨ps, b, o, I, prog, f, r, part, inputs r part self fn⟩ pos j node := by
  unfold readFunction at read
  obtain ⟨r, record, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨self, boundary, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨part, found, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨fn, index, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, checked, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨out, statements, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨view, written⟩, control, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  change view.nodes[j]? = some node at hit
  rw [Points.control_nodes control] at hit
  rcases FunctionReader.statements_origin statements hit call with initial | ⟨pos, _, origin⟩
  · change (List.replicate part.body.nodes.length (NodeView.other : NodeView Ty))[j]? = some node at initial
    rw [List.getElem?_replicate] at initial
    split at initial <;> cases initial
    cases call
  · refine ⟨r, self, part, fn, pos, record, boundary, found, index, rfl, ?_, origin⟩
    unfold guard at checked
    split at checked
    · assumption
    · contradiction

end Kernel.ReadProgram
