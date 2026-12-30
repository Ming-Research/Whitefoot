import Whitefoot.DescribeProof.Forms.ObjectEnd
import Whitefoot.DescribeProof.Forms.ResumedForms
import Whitefoot.DescribeProof.RootTypes.Rowed
import Whitefoot.DescribeProof.Forms.TakingLanding
import Whitefoot.DescribeProof.InPlaceBinding
import Whitefoot.DescribeProof.InPlaceMatch
import Whitefoot.DescribeProof.ObjectRows

/-!
# Operation calls on the original statement row

Use the actual phase and absence of a part move before using the source
statement unchanged. Propagation and return have their own exit routes.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

/-- Recover the statement of the calling edge independently of the local
phase used by stmtRow. Only the actual first row uses the original tree. -/
theorem opening_source {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {s0 stmt : Tree}
    {initial : State (R.setting src)} {inputs : SValuation → Prop}
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (here : Here R src m prior s f strand fn s0 initial inputs)
    (passes : PassesCall (R.symbolic src) (SPt.of f.point))
    (point : CallPoints.At R src f.point fn stmt rd fuel written) :
    (f.point.phase = 0 ∧ partMove? (scopeAt fn f.point.pos) s0.stmt = none ∧ stmt = s0.stmt) ∨
    (f.point.phase = afterPartMove ∧ ∃ move, partMove? (scopeAt fn f.point.pos) s0.stmt = some move ∧
      stmt = move.stmt ∧ (none, move) ∈ heldRows (R.params src) (R.source src) fn f.point.pos) := by
  obtain ⟨pi, info, unstaged⟩ := point.unlisted
  obtain ⟨same, scope⟩ : pi.stmt = s0.stmt ∧ pi.scope = scopeAt fn f.point.pos := by
    unfold posInfo at info
    rw [here.stands] at info
    obtain rfl := Option.some.inj info
    exact ⟨rfl, rfl⟩
  obtain ⟨_, _, _, read, _⟩ := point.row
  unfold statementRead at read
  simp only [info, Option.bind_eq_bind, Option.bind_some, unstaged, Option.pure_def] at read
  rw [scope, same] at read
  obtain ⟨ed, edge, c, called⟩ := operation_edge reads here passes
  rcases CallEdges.symEdges_sited here.stands edge (.inl (by rw [called]; exact Option.some_ne_none _)) with
    ⟨five, _⟩ | ⟨_, _, _, _, rowed, _⟩ | ⟨_, _, _, stage⟩
  · have phase := point.phase
    unfold afterPartMove at phase
    omega
  · rcases rowed with ⟨zero, moved, _⟩ | ⟨second, move, moved, _⟩
    · rw [moved] at read
      exact .inl ⟨zero, moved, (congrArg Prod.fst (Option.some.inj read)).symm⟩
    · rw [moved] at read
      exact .inr ⟨second, move, moved, (congrArg Prod.fst (Option.some.inj read)).symm,
        ListStage.second_held here accepts reads laws second moved⟩
  · rw [same, here.named, stage] at unstaged
    cases unstaged

/-- A give with no enclosing initializer would have no edge. -/
theorem give_destination {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {stmt : Tree}
    {initial : State (R.setting src)} {inputs : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src)
    (here : Here R src m prior s f strand fn stmt initial inputs)
    (phase : f.point.phase = 0) (moved : partMove? (scopeAt fn f.point.pos) stmt.stmt = none)
    (kind : stmt.stmt.prod = "give_stmt") :
    ∃ q x, enclosingInit fn.body f.point.pos = some (q, x) := by
  cases init : enclosingInit fn.body f.point.pos with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have listed : listStage? (R.params src) (R.source src) f.point.fn stmt.stmt f.point.phase = none := by
      simp [listStage?, kind]
    obtain ⟨_, same, read⟩ :=
      statement_row_exact (sp := R.stateParams src) here.caller here.fn_ here.stands listed moved
    have test : testKind? stmt.stmt = none := by simp [testKind?, valueForm?, kind]
    apply False.elim
    apply (here.listed accepts reads).1
    rw [read.edges, same]
    simp only [stmtEdges, phase, early0, test, kind, init, Option.getD_none, ↓reduceIte]

/-- Dispatch a successful first row that neither returns nor propagates.
The guard on the let form comes from opening_let_form, which rules out
a tuple delivery on the actual operation row. -/
theorem ordinary_opening {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {stmt e : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn stmt st inputs)
    (plain : made.Plain) (others : OthersKeep R src env made earlier)
    (expressions : ExpressionsTake R src env start made earlier) (writes : WritesTake R src env start made earlier)
    (phase : g.point.phase = 0) (moved : partMove? (scopeAt fn g.point.pos) stmt.stmt = none)
    (called : RowCall stmt.stmt e) (item : (rowExprs stmt.stmt).head? = some e)
    (form : stmt.stmt.prod = "let_stmt" → formOf stmt.stmt = none)
    (notReturn : stmt.stmt.prod ≠ "return_stmt") (passed : propagated? stmt.stmt = none)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    {ts : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R src made s g dc.callee ts u own r)
    (typed : (R.setting src).typed r dc.decl.resultTy = true)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  cases called with
  | tuple kind tuple _ =>
    rw [form kind] at tuple
    cases tuple
  | @value v _ kind value expr =>
    have tag := value
    unfold valueForm? at tag
    rw [ite_eq_left (by rw [kind]; rfl)] at tag
    have kinds : (v.prod == "value_if" || v.prod == "value_match") = true := List.find?_some tag
    rcases Bool.or_eq_true_iff.1 kinds with test | matched
    · refine test_returns h covered formed free known parts so reads ready arrives row here phase
        (.inr ⟨_, value, eq_of_beq test⟩) ?_ decl inside moved ordinary
      rw [value]
      exact expr
    · exact match_returns h covered formed free known parts so reads ready arrives row here plain others writes
        phase moved (.inr ⟨kind, form kind, _, value, eq_of_beq matched, expr⟩) item passed decl inside op typed ordinary
  | @bound rhs _ kind direct right expr =>
    have prod := RootTypes.found_prod right
    obtain ⟨k, x, o, shape, _⟩ := RootTypes.let_right (RootTypes.stmt_derived h.reads here.mem here.stands).self
      kind (List.mem_of_find?_eq_some right) (by rw [prod]; decide)
    rw [shape] at right
    exact binding_returns h covered formed free known parts so reads ready arrives row here phase
      (.ordinary (.leaf k) rhs x [.leaf o, rhs] kind (form kind) direct (by rw [shape] <;> rfl) right expr)
      passed item decl inside moved ordinary writes others
  | passed _ _ right expr =>
    unfold propagated? at passed
    rw [right, Option.bind_some, expr] at passed
    cases passed
  | tested kind expr =>
    rcases kind with test | matched | chained | invalid
    · exact test_returns h covered formed free known parts so reads ready arrives row here phase
        (.inl test) (by simpa [valueForm?, test] using expr) decl inside moved ordinary
    · exact match_returns h covered formed free known parts so reads ready arrives row here plain others writes
        phase moved (.inl ⟨matched, expr⟩) item passed decl inside op typed ordinary
    · exact test_returns_at h covered formed free known parts so reads ready arrives row here phase
        (.inl (.inr chained)) passed item (by simpa [valueForm?, chained] using expr) decl inside moved ordinary
    · simp [rowExprs, invalid] at item
  | assigned kind expr =>
    obtain ⟨ks, tree⟩ := RootTypes.node_of kind (by decide)
    obtain ⟨_, p, _, _, _, rfl⟩ := set_kids (grown_at h.reads here.mem here.stands _ _ tree)
    have target : stmt.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by
      rw [tree]
      simp [Tree.kids, Tree.prod]
    exact assignment_returns h covered formed free known parts so reads ready arrives row here phase kind
      target expr decl inside moved ordinary others expressions writes
  | given kind expr =>
    obtain ⟨q, x, init⟩ := give_destination h.accepts h.reads here phase moved kind
    exact binding_returns h covered formed free known parts so reads ready arrives row here phase
      (.give q x kind init expr) passed item decl inside moved ordinary writes others
  | alone kind kids =>
    exact discard_returns h covered formed free known parts so reads ready arrives row here phase
      kind kids decl inside moved ordinary others
  | returned kind _ => exact (notReturn kind).elim

/-- A rewritten let keeps the form of its source. Recover the original
expression before using the holding row's names. -/
theorem second_operation_kids {R : Reader} {src : SourceProgram}
    {fn : SourceFn} {pos : SPos} {s0 e : Tree} {move : PartMove}
    (reads : R.Reads src) (mem : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (moved : partMove? (scopeAt fn pos) s0.stmt = some move)
    (called : RowCall move.stmt e) (form : move.stmt.prod = "let_stmt" → formOf move.stmt = none) :
    ∃ x, RowKids x s0.stmt := by
  have prod := Formed.partMove_prod moved
  refine moved_row_kids (grown_at reads mem stands) ?_ moved
    (fun ret => ObjectRows.call_exprs called (prod.trans ret))
  intro kind
  have root := RootTypes.root_of (RootTypes.stmt_derived reads mem stands)
  obtain ⟨g, shape, prods, same⟩ := let_moved root moved kind
  have plain := form (prod.trans kind)
  rw [shape, form_moved prods same] at plain
  have whole : s0.stmt = .node "let_stmt" s0.stmt.kids := by
    obtain ⟨_, eq⟩ := RootTypes.node_of kind (by decide)
    rw [eq] <;> rfl
  rw [← whole] at plain
  exact plain

/-- Keep the operation's events separate from the remaining statement
events until the branch has identified its actual suffix. -/
def SecondSpent (made : Machine SourcePt) (s : StrandId) (g : Frame SourcePt)
    (move : PartMove) (own : List RowEvent) : Prop :=
  ∀ name ∈ move.names g.point.pos, ∀ suffix : List RowEvent, (∀ ev ∈ suffix, ¬ Binds ev) →
    Unselected (made.emit s ((own ++ suffix).map RowEvent.toEvKind)).trace (.binding g.readAct name.2)

/-- A quiet end of control preserves the exclusion established by the
whole row, including any displaced binding. Compare the roots still present when this binding leaves. -/
theorem second_history {R : Reader} {src : SourceProgram}
    {made next : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
    {g : Frame SourcePt} {move : PartMove} {events : List RowEvent}
    {first current : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    (ends : EndsQuiet made next s events)
    (before : RootsFrom first current) (bound : RefsLast first g.readAct next.trace b)
    (valid : ∀ root, (R.setting src).refValid b.history root = refValid next.trace root)
    (place : b.place = (R.reading src made earlier s g).place)
    {name : String × String} (member : name ∈ move.names g.point.pos)
    (off : Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct name.2)) :
    historyLeft current b b name.2 = true := by
  refine spent_history_left before bound valid ?_ (ends.unselected off)
  obtain ⟨⟨z, _⟩, _, rfl⟩ := List.mem_map.1 member
  rw [place]
  exact reading_place (binder_own z g.point.pos)

/-- Keep the exact operation and reading for the remaining return and
held-operand routes. Successful propagation uses the decoded payload. -/
theorem continuing_routes {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ host args waits dest writes next, ctl ≠ .host host args waits dest writes next)
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (plain : made.Plain) (others : OthersKeep R src env made earlier)
    (expressions : EveryDescribed ExpressionsTake) (writes : WritesTake R src env start made earlier)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point)) :
    OperationReturns R src m prior s f made earlier g store events ctl ∨
      ((∀ q, ctl = .goto q → q.caller = none) ∧
       ∃ stmt rd fuel written e dc targs u own r,
         CallPoints.At R src g.point fn stmt rd fuel written ∧
         RowCall stmt e ∧ (rowExprs stmt).head? = some e ∧
         declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
         dc.endsRow = false ∧ CalledInPlace R src made s g dc.callee targs u own r ∧
         (R.setting src).typed r dc.decl.resultTy = true ∧
         (stmt.prod = "let_stmt" → formOf stmt = none) ∧
         ((g.point.phase = afterPartMove ∧ ∃ move, partMove? (scopeAt fn g.point.pos) s0.stmt = some move ∧
             stmt = move.stmt ∧ (none, move) ∈ heldRows (R.params src) (R.source src) fn g.point.pos ∧
             (∃ x, RowKids x s0.stmt) ∧
             SecondSpent made s g move own) ∨
          (g.point.phase = 0 ∧ partMove? (scopeAt fn g.point.pos) s0.stmt = none ∧ stmt = s0.stmt ∧
            ((stmt.prod = "return_stmt" ∧ stmt.kids.filter (·.prod == "expr") = [e]) ∨
             (stmt.prod = "let_stmt" ∧ propagated? stmt = some e ∧
               ∃ failed, (R.params src).outcome (R.source src) r = .ok (false, failed)))))) := by
  rcases continuing_cases h covered formed free known parts expressions so reads ready arrives row
    noCall noJoin noHost here passes others with done |
    ⟨ordinary, stmt, rd, fuel, written, e, dc, targs, u, own, r, point, called, item, decl, inside, op, typed, form⟩
  · exact .inl done
  rcases opening_source h.accepts h.reads h.laws here passes point with ⟨phase, moved, rfl⟩ | second
  · by_cases ret : s0.stmt.prod = "return_stmt"
    · refine .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
        .inr ⟨phase, moved, rfl, .inl ⟨ret, ?_⟩⟩⟩
      obtain ⟨x, one⟩ := ObjectRows.call_exprs called ret
      have eq : x = e := by simpa [rowExprs, ret, one] using item
      exact eq ▸ one
    cases passed : propagated? s0.stmt with
    | none =>
      have take := expressions R w permits src env start received h free made earlier (soFar_before so row.before)
      exact .inl (ordinary_opening h covered formed free known parts so reads ready arrives row here plain others
        take writes phase moved called item form ret passed decl inside op typed ordinary)
    | some x =>
      have kind : s0.stmt.prod = "let_stmt" := by
        by_contra other
        have no := row_unpropagated h.reads here.mem here.stands other
        rw [RootTypes.rowStmt_none moved, passed] at no
        cases no
      have first := (propagation_shape (grown_at h.reads here.mem here.stands) kind (form kind) passed).2.1
      obtain rfl := Option.some.inj (first.symm.trans item)
      obtain ⟨_, _, _, _, _, outcome⟩ := propagation_outcome h.reads here.mem
        (here.listed h.accepts h.reads).2.2 here.stands kind passed decl typed
      rcases outcome with ⟨_, _, value, _, _, decoded⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, decoded⟩
      · exact .inl (success_returns h covered formed free known parts so reads ready arrives row here plain
          others writes phase kind (form kind) passed moved decl inside op typed decoded ordinary passes)
      · exact .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
          .inr ⟨phase, moved, rfl, .inr ⟨kind, passed, _, decoded⟩⟩⟩
  · obtain ⟨phase, move, moved, rfl, held⟩ := second
    obtain ⟨x, kids⟩ := second_operation_kids h.reads here.mem here.stands moved called form
    refine .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
      .inl ⟨phase, move, moved, rfl, held, ⟨x, kids⟩, ?_⟩⟩
    intro name member suffix quiet
    have recording := ExitHistory.recording (h.runsAt free (newest_reached (soFar_before so row.before).execution)).source
    exact second_operation_spent h here (by rw [phase]; exact RootTypes.second_unstaged _ _ _ _)
      op moved kids member recording quiet

end Kernel.DescribeProof.InPlaceCalls
