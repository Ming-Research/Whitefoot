module

public import Whitefoot.DescribeProof.Expressions.AtomShapes
public import Whitefoot.DescribeProof.Forms.BoundRoots
public import Whitefoot.DescribeProof.Forms.ListArrival
public import Whitefoot.DescribeProof.Forms.Returning.Group
public import Whitefoot.DescribeProof.Forms.Returning.HeldLeave
public import Whitefoot.DescribeProof.Forms.Returning.ListRows
public import Whitefoot.DescribeProof.Forms.Returning.Propagating
public import Whitefoot.DescribeProof.Forms.Returning.Several
public import Whitefoot.DescribeProof.Forms.SecondStatement
public import Whitefoot.DescribeProof.HeldReferents

/-!
# Returning from the second row of a statement that moved a part (#2124)

The second row and its edges are those of the statement at phase 0 over the
held values, and the point's edges then let the held bindings leave
(`Here.second_row`). No valid reference goes into a held binding after the row
(`Here.held_spent`), so a return of such values goes on, or ends the
activation, as one of the values the source wrote does
(`Here.second_return`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

/-- The bindings that hold what a part move saved. -/
def heldNames (move : PartMove) (pos : SPos) : List String := (move.names pos).map (·.2)

theorem held_name {move : PartMove} {pos : SPos} {x : String} (mem : x ∈ heldNames move pos) :
    ∃ z ∈ move.held, x = binderName z.1 pos := by
  unfold heldNames PartMove.names at mem
  rw [List.map_map] at mem
  obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
  exact ⟨z, there, eq.symm⟩

/-- None of them is one that only acts have. -/
theorem held_plain {move : PartMove} (numbered : Numbered move.held) {pos : SPos} {x : String}
    (mem : x ∈ heldNames move pos) : ¬ ActsOnly x := by
  obtain ⟨z, there, rfl⟩ := held_name mem
  have head := numbered.head there
  have first : (binderName z.1 pos).toList.head? = some '#' := by
    rw [binder_chars, List.head?_append, head]
    rfl
  have other : ∀ (word : String) (q : SPos), word.toList.head? = some '%' →
      binderName z.1 pos ≠ binderName word q := by
    intro word q is eq
    rw [eq, binder_chars, List.head?_append, is] at first
    exact absurd (Option.some.inj first) (by decide)
  rintro ⟨q, eq | eq | eq⟩
  · exact other _ q (by decide +kernel) eq
  · exact other _ q (by decide +kernel) eq
  · exact other _ q (by decide +kernel) eq

section Edges

variable {σ : StateSetting}

/-- An edge of the first row over the held values, at the point `p` of the
second row, with the acts `leaves` after its own. An edge to the join a transfer
waits for keeps the held bindings, which the transfer's row reads. -/
def letLeave (p : SourcePt) (leaves : List (Act σ)) (e : SymEdge σ) : SymEdge σ :=
  match e.call with
  | some c => { e with src := p, call := some { c with after := c.after ++ leaves } }
  | none => { e with src := p, acts := e.acts ++ if e.dst.phase == 16 then [] else leaves }

theorem letLeave_plain {p : SourcePt} {leaves : List (Act σ)} {e : SymEdge σ} (none_ : e.call = none)
    (away : e.dst.phase ≠ 16) :
    letLeave p leaves e = { e with src := p, acts := e.acts ++ leaves } := by
  unfold letLeave
  rw [none_]
  dsimp only
  rw [ite_eq_right fun is => away (eq_of_beq is)]

/-- Without a call, the edge has the acts of the first one before its own. -/
theorem letLeave_acts (p : SourcePt) (leaves : List (Act σ)) {e : SymEdge σ} (none_ : e.call = none) :
    ∃ more, letLeave p leaves e = { e with src := p, acts := e.acts ++ more } := by
  unfold letLeave
  rw [none_]
  exact ⟨_, rfl⟩

end Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- What the acts of the second row read. -/
def secondReads (R : Reader) (src : SourceProgram) (fn : SourceFn) (pt : SourcePt) (move : PartMove) :
    ActReads (R.setting src) :=
  { actReads (R.params src) (R.stateParams src) (R.source src) fn pt with
    names := move.names pt.pos ++ scopeAt fn pt.pos
    exprTy := fun e => (R.stateParams src).exprTy fn pt.pos (move.written e) }

/-- A reachable second row belongs to a statement-wide move. A staged
return can reach its collection row but cannot resume at this phase. -/
theorem Here.second_unstaged (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove) :
    stagedList? (R.params src) (R.source src) fn.name s0.stmt = none := by
  rw [h.named] at none_
  exact CallEdges.ordinary_at_row (s := move.stmt) h.stands none_ (.inr ⟨second, move, moves, rfl⟩)
    (h.listed accepts reads).1

/-- The edges of the second row are the statement's over the held values, the
held bindings' roots leaving on each. -/
theorem Here.second_edges (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove) :
    symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ move.stmt
        (secondReads R src fn f.point move) (s0.stmt.tokens.length * 4 + 8)).map
          (letLeave f.point ((heldNames move f.point.pos).map Act.leave)) := by
  have start_ : ({ f.point with phase := 0 } : SourcePt) = ⟨fn.name, f.point.pos, 0, none⟩ := by
    show (⟨f.point.fn, f.point.pos, 0, f.point.caller⟩ : SourcePt) = _
    rw [h.named, h.caller]
  have stage : listStage? (R.params src) (R.source src) fn.name s0.stmt f.point.phase = none := by
    rw [← h.named]
    exact none_
  have edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ move.stmt
        (secondReads R src fn f.point move) (s0.stmt.tokens.length * 4 + 8)).map
          (letLeave f.point ((move.names f.point.pos).map fun (_, r) => .leave r)) := by
    unfold symEdgesOf
    rw [h.stands]
    dsimp only
    rw [stage]
    dsimp only
    rw [statementMove?, h.second_unstaged accepts reads none_ moves second]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, moves]
    rw [ite_eq_right (by rw [second]; decide), ite_eq_left (by rw [second]; rfl), start_]
    refine List.map_congr_left fun e _ => ?_
    unfold letLeave
    cases e.call with
    | some c => rfl
    | none =>
      dsimp only
      by_cases joined : (e.dst.phase == 16) = true
      · simp only [ite_eq_left joined, List.map_nil]
      · first
          | (simp only [ite_eq_right joined]; done)
          | (simp only [ite_eq_right joined]; rfl)
  have named : ((move.names f.point.pos).map fun (_, r) => (Act.leave r : Act (R.setting src))) =
      (heldNames move f.point.pos).map Act.leave := by
    unfold heldNames
    rw [List.map_map]
    rfl
  rw [named] at edges
  exact edges

/-- **The second row is read as the statement at phase 0 over the held values**,
and each edge of it is one of the point's once the held bindings leave. -/
theorem Here.second_row (h : Here R src m prior s f strand fn s0 st0 inputs)
    (role : (R.code src).preparationNames f.point = none)
    (premises : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove) :
    ∃ (pi : PosInfo) (fuel : Nat), pi.stmt = move.stmt ∧ 2 ≤ fuel ∧
      (∀ act, sourceRowOf (R.params src) (R.source src) posInfo f.point act =
        stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 0, none⟩ act fn pi) ∧
      AtRow R src env start m prior s f st0 strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi
        (secondReads R src fn f.point move) fuel move.written ∧
      ∀ e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ pi.stmt
          (secondReads R src fn f.point move) fuel, e.call = none → e.dst.phase ≠ 16 →
        ∃ e' ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, e'.call = none ∧
          e'.exit = e.exit ∧ e'.acts = e.acts ++ (heldNames move f.point.pos).map Act.leave ∧ e'.dst = e.dst := by
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info h.stands
  have first : f.point.phase ≠ 0 := by
    rw [second]
    decide
  have stage : listStage? (R.params src) (R.source src) fn.name s0.stmt f.point.phase = none := by
    rw [← h.named]
    exact none_
  have ordinary := h.second_unstaged premises.accepts premises.reads none_ moves second
  have chosen : statementMove? (R.params src) (R.source src) f.point.fn (scopeAt fn f.point.pos) s0.stmt = some move := by
    simp [statementMove?, h.named, ordinary, moves]
  have edges := h.second_edges premises.accepts premises.reads none_ moves second
  obtain ⟨some_, listed, _⟩ := h.listed premises.accepts premises.reads
  refine ⟨{ pi with stmt := move.stmt, scope := move.names f.point.pos ++ pi.scope }, s0.stmt.tokens.length * 4 + 8, rfl, by omega,
    fun act => ?_, {
      ordinary := role
      ready := h.ready
      at_ := h.at_
      fn_ := h.fn_
      plain := h.reach_plain
      named := rfl
      pos := rfl
      released := fun pt gone _ mem => premises.reads.places.releases.leaving pt f.readAct gone mem
      bindings := fun q ph => leaving_own (params_own premises.reads h.mem) _ _ q ph
      scope := by
        show move.names f.point.pos ++ pi.scope = move.names f.point.pos ++ scopeAt fn f.point.pos
        rw [scope]
      fuels
      next
      laws := premises.laws
      wellFormed := h.wellFormed
      formed := fun acts after mem => by
        have all := h.formed _ mem
        rw [actsFormed_append, Bool.and_eq_true] at all
        exact all.1
      listed := fun e mem => ?_
      some_ := fun none_ => ?_
      expressions
      writes
      opening := fun _ => .inr ⟨second, move,
        ListStage.second_held h premises.accepts premises.reads premises.laws second moves,
        (h.listed premises.accepts premises.reads).2.2, rfl, rfl⟩
      reads := ?_ }, fun e mem call away => ?_⟩
  · unfold sourceRowOf sourceRowWith
    simp only [h.caller, h.fn_, info, stmt, scope, none_, chosen, first, ↓reduceIte]
    rw [ite_eq_left second, h.named]
  · -- The point's edge has the acts of this one first.
    have mem' : letLeave f.point ((heldNames move f.point.pos).map Act.leave) e ∈
        symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
      rw [edges]
      exact List.mem_map_of_mem mem
    obtain ⟨acts, begins, there⟩ := listed _ mem'
    refine ⟨acts, ?_, there⟩
    cases call : e.call with
    | some c =>
      unfold letLeave at begins
      rw [call] at begins
      exact begins
    | none =>
      obtain ⟨more, edge⟩ := letLeave_acts f.point ((heldNames move f.point.pos).map Act.leave) call
      rw [edge] at begins
      dsimp only at begins
      refine ⟨fun xs ys eq plain => begins.1 xs (ys ++ more) ?_ plain,
        fun passed => ?_⟩
      · rw [eq, List.append_assoc]
      · obtain ⟨after, eq⟩ := begins.2 passed
        exact ⟨_, eq.trans (List.append_assoc _ _ _)⟩
  · refine some_ ?_
    rw [edges, none_]
    rfl
  · unfold rowReads
    rw [h.stands, SPt.of_plain h.caller, save_index h.stands stage]
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨move, ?_, rfl⟩))
    unfold heldMoves
    rw [h.stands]
    simp [stage, statementMove?, ordinary, moves]
  · refine ⟨letLeave f.point ((heldNames move f.point.pos).map Act.leave) e, ?_, ?_⟩
    · rw [edges]
      exact List.mem_map_of_mem mem
    · rw [letLeave_plain call away]
      exact ⟨call, rfl, rfl, rfl⟩

/-- Once a row over the held values ends, no valid reference goes into a held
binding. -/
theorem Here.held_spent (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) {t : Store} {events : List RowEvent}
    {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c) :
    ∀ x ∈ heldNames move f.point.pos, Unselected (m.afterRow s t events).trace (.binding f.readAct x) := by
  intro x mem
  obtain ⟨name, held, rfl⟩ := List.mem_map.1 mem
  rw [after_trace]
  exact HeldReferents.names_unselected premises free reach h.ready h.at_ ran moves name held

/-- The statement has one scope at its two rows. -/
theorem second_scope {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt") :
    pointScopeBy posInfo fn pos 0 = pointScopeBy posInfo fn pos afterPartMove :=
  (level_scope_of (p := 0) stands plain rfl (by decide) (by decide)).trans
    (level_scope_of (p := afterPartMove) stands plain rfl (by decide) (by decide)).symm

section Stays

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {name : String}
  {pos : SPos} {stmt e : Tree} {rd : ActReads σ} {fuel : Nat}

/-- The edges of a value a return has go to no transfer. -/
theorem returning_stays {phase : Nat} {caller : Option SiteCaller} {exit : Option SymExit} {acts : List (Act σ)}
    {k : Nat} (stands : stmtAt fn.body pos = some s0) (away : phase ≠ 16) :
    ∀ ed ∈ returningEdges prm source fn ⟨name, pos, phase, caller⟩ stmt exit acts k, ed.dst.phase ≠ 16 := by
  have to_ : ∀ {p : Nat} {made : List (Act σ)}, p ≠ 16 →
      ∀ ed ∈ mkEdge fn ⟨name, pos, phase, caller⟩ [] k (some ((pos, p), [])) made none [], ed.dst.phase ≠ 16 := by
    intro p made other ed mem
    unfold mkEdge at mem
    dsimp only at mem
    rw [Option.map_some, stays_here stands] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact other
  intro ed mem
  unfold returningEdges at mem
  split at mem
  · exact to_ (by decide) ed mem
  · split at mem
    · exact to_ (by decide) ed mem
    · split at mem
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        exact away
      · exact to_ (by decide) ed mem

/-- No edge of a return that calls nothing goes to a transfer. -/
theorem return_stays (stands : stmtAt fn.body pos = some s0) (kind : stmt.prod = "return_stmt")
    (plain : ∀ e, stmt.kids.filter (·.prod == "expr") = [e] → tailArgs prm source fn e = none ∧
      declaredCall? prm sp source fn.name e = none ∧ objectOf prm source e = none) :
    ∀ ed ∈ stmtEdges prm sp source fn ⟨name, pos, 0, none⟩ stmt rd fuel, ed.dst.phase ≠ 16 := by
  by_cases single : ∃ e, stmt.kids.filter (·.prod == "expr") = [e]
  · obtain ⟨e, one⟩ := single
    obtain ⟨tail, declared, object⟩ := plain e one
    cases gives : exprActs prm sp source rd σ.truth fuel s!"{pos}.{0} {"value"}" e with
    | none =>
      rw [one_none kind one tail declared object gives]
      exact fun _ mem => absurd mem List.not_mem_nil
    | some found =>
      obtain ⟨info, edges⟩ := one_edges (name := name) (caller := none) kind one declared object gives
      rw [edges]
      exact returning_stays stands (by decide)
  · have several : ∀ e, stmt.kids.filter (·.prod == "expr") ≠ [e] := fun e is => single ⟨e, is⟩
    cases gives : ((stmt.kids.filter (·.prod == "expr")).zipIdx.mapM fun (e, i) =>
        exprActs prm sp source rd σ.truth fuel s!"{pos}.{0} {s!"value {i}"}" e) with
    | none =>
      rw [several_none kind rfl several gives]
      exact fun _ mem => absurd mem List.not_mem_nil
    | some parts =>
      rw [several_edges (name := name) (caller := none) kind rfl several gives]
      exact returning_stays stands (by decide)

/-- No edge of a propagation that calls nothing goes to a transfer. -/
theorem propagating_stays (stands : stmtAt fn.body pos = some s0) (kind : stmt.prod = "let_stmt")
    (form : formOf stmt = none) (noValue : valueForm? stmt = none) (passed : propagated? stmt = some e) {x : String}
    (binds : bindsAfter stmt = [x]) (declared : declaredCall? prm sp source fn.name e = none) :
    ∀ ed ∈ stmtEdges prm sp source fn ⟨name, pos, 0, none⟩ stmt rd fuel, ed.dst.phase ≠ 16 := by
  cases gives : exprActs prm sp source rd σ.truth fuel s!"{pos}.{0} {"value"}" e with
  | none =>
    have test : testKind? stmt = none := by simp [testKind?, noValue, kind]
    have empty : stmtEdges prm sp source fn ⟨name, pos, 0, none⟩ stmt rd fuel = [] := by
      simp only [stmtEdges, early0, test, kind, form, passed, declared, gives, Option.getD_none, Option.any_none,
        Bool.false_eq_true, ↓reduceIte]
    rw [empty]
    exact fun _ mem => absurd mem List.not_mem_nil
  | some found =>
    rw [propagating_edges kind form noValue passed binds declared gives]
    intro ed mem
    rcases List.mem_append.1 mem with mem | mem
    · unfold mkEdge at mem
      cases next : followingWith fn.body pos with
      | none =>
        rw [next] at mem
        exact absurd mem List.not_mem_nil
      | some a =>
        obtain ⟨⟨q, p⟩, past⟩ := a
        rw [next] at mem
        dsimp only at mem
        rw [Option.map_some, stays stands (.inl next)] at mem
        obtain rfl := List.mem_singleton.1 mem
        have came := following_came next
        show p ≠ 16
        rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega
    · exact returning_stays stands (by decide) ed mem

end Stays

/-- A return or a propagation takes its second row's step where the statement
over the held values does, from what `Returns` gives. -/
theorem Here.second_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (stays : ∀ (stmt : Tree) (fuel : Nat), stmt = move.stmt →
      ∀ e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ stmt
        (secondReads R src fn f.point move) fuel, e.dst.phase ≠ 16)
    (jumps : PlainJump R src m f strand)
    (takes : ∀ (pi : PosInfo) (fuel : Nat), pi.stmt = move.stmt →
      Returns R src m prior s f st0 inputs strand fn pi (secondReads R src fn f.point move) fuel fn.name f.point.pos 0
        s0 →
      AtRow R src env start m prior s f st0 strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi
        (secondReads R src fn f.point move) fuel move.written →
      Begun R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi []
        (R.reading src m prior s f) inputs →
      Does strand.reach (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ pi.stmt
          (secondReads R src fn f.point move) fuel))
        (R.SiteReached src) (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
          ⟨fn.name, f.point.pos, 0, none⟩ f.readAct fn pi) m.store []) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have away : DescribeProof.Formed.prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0 := fun _ => by
    rw [second]
    decide
  refine ⟨away, ?_⟩
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  rcases h.source_or_blocked ordinary jumps with ⟨role, source⟩ | blocked
  case inr => exact blocked _ _
  obtain ⟨pi, fuel, stmt, _, rowEq, row, image⟩ := h.second_row role premises expressions writes none_ moves second
  have image := fun e mem call => image e mem call (stays pi.stmt fuel stmt e mem)
  have plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with k | ⟨k, _⟩ <;> rw [k] <;> decide
  have statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt := (RootTypes.rowStmt_some moves).trans stmt.symm
  have after := (Scope.row_binds premises.reads h.mem h.stands).after
  rw [statement] at after
  have point : f.point = ⟨fn.name, f.point.pos, afterPartMove, none⟩ :=
    RootTypes.source_same h.named rfl second h.caller
  have numbered : Numbered move.held :=
    (partMove_restored moves fun e he => row_written (root_of (stmt_derived premises.reads h.mem h.stands)) he).1
  have bound : ∀ x ∈ heldNames move f.point.pos, referentBinding x = none := fun x mem => by
    obtain ⟨z, _, rfl⟩ := held_name mem
    exact binder_own _ _
  have ret := h.returns_at premises free ex point (by decide) (by decide) (by decide) (by decide)
    (second_scope h.stands plain) kind (.inl statement) after
    (ends_held h premises free (newest_reached ex) others away image bound fun _ _ _ ran => h.held_spent premises free (newest_reached ex) moves ran)
  have begun : Begun R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi []
      (R.reading src m prior s f) inputs := by
    refine ⟨h.along, ?_⟩
    have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) premises.validity
    rw [source, rowEq f.act, ← h.own] at stood
    exact stood
  have ran := takes pi fuel stmt ret row begun
  have code : Code.rowAt (R.code src) f.point f.act = stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
      ⟨fn.name, f.point.pos, 0, none⟩ f.readAct fn pi := by
    rw [source, rowEq f.act, ← h.own]
  refine ⟨fun t events c ok _ => ?_, fun why stuck owner => ran.2 why (by rw [← code]; exact stuck) owner⟩
  have ok' := ok
  rw [code] at ok'
  exact (ran.1 t events c ok').imp
    (fun went => went_held h premises went image bound (fun x mem => held_plain numbered mem) (h.held_spent premises free (newest_reached ex) moves ok)) id

/-- The expressions of a return over the held values, and those the source
wrote for them. -/
theorem second_exprs {s : Tree} {scope : List (String × String)} (moves : partMove? scope s = some move)
    (all : ∀ e ∈ rowExprs s, DescribeProof.RootTypes.Written e) (kind : s.prod = "return_stmt") {es : List Tree}
    (listed : move.stmt.kids.filter (·.prod == "expr") = es) :
    es.map move.written = s.kids.filter (·.prod == "expr") := by
  obtain ⟨_, es', stmt, back, exprs⟩ := partMove_restored moves all
  have rows : rowExprs s = s.kids.filter (·.prod == "expr") := by simp [rowExprs, kind]
  rw [rows] at back
  have count : es'.length = (s.kids.filter (·.prod == "expr")).length := by rw [← back, List.length_map]
  have same : es = es' := by
    rw [← listed, stmt]
    show (withRowExprs s es').kids.filter (·.prod == "expr") = es'
    rw [SourceStarts.return_refill kind]
    exact refill_filter _ _ count fun e mem => by simpa using exprs e mem
  rw [same]
  exact back

/-- An expression over the held values borrows no place where the one the source
wrote for it does not. -/
theorem second_plain (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) {pos : SPos} {move : PartMove}
    (atoms : HeldAtoms move.held) {e : Tree} (is : e.prod = "expr") (inside : (pos, move.written e) ∈ typedExprs fn)
    (value : borrowedOutright (move.written e) = none) : borrowedOutright e = none := by
  cases e with
  | leaf => rfl
  | node prod kids =>
    obtain rfl : prod = "expr" := is
    cases h : borrowedOutright (.node "expr" kids) with
    | none => rfl
    | some p =>
      have shape := h
      unfold borrowedOutright at shape
      split at shape
      · next o q hk =>
        have hk : kids = [.node "atom" [.node "borrow_expr" [o, q]]] := hk
        subst hk
        exact h.symm.trans (outright_back (a := .node "atom" [.node "borrow_expr" [o, q]]) reads hf atoms inside value)
      · cases shape

/-- What a second row holds stands for the atoms of the source. -/
theorem Here.held_atoms (h : Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (ordinary : stagedList? (R.params src) (R.source src) fn.name s0.stmt = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) : HeldAtoms move.held := by
  have mem : move ∈ heldMoves (R.params src) (R.source src) fn f.point.pos f.point.phase := by
    unfold heldMoves
    rw [h.stands]
    dsimp only
    rw [h.named] at none_
    simp [none_, statementMove?, ordinary, moves]
  have held := held_reads (body_derived reads h.mem) h.stands mem
  exact fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩

/-- **A return of values that a part move held**, none of which is given by a
call. -/
theorem Here.second_return (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt")
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .returning)
    (calls : ∀ e, move.stmt.kids.filter (·.prod == "expr") = [e] → callOf (R.params src) (R.source src) e = none ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (tails : ∀ e, move.stmt.kids.filter (·.prod == "expr") = [e] →
      tailArgs (R.params src) (R.source src) fn e = none)
    (values : ∀ e ∈ s0.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none)
    (jumps : PlainJump R src m f strand) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have written := second_exprs moves
    (fun e he => row_written (root_of (stmt_derived premises.reads h.mem h.stands)) he) kind rfl
  have ret : move.stmt.prod = "return_stmt" := (partMove_prod moves).trans kind
  have inside : ∀ e ∈ move.stmt.kids.filter (·.prod == "expr"), (f.point.pos, move.written e) ∈ typedExprs fn := by
    intro e mem
    refine h.return_typed premises.accepts premises.reads kind ?_
    rw [← written]
    exact List.mem_map_of_mem mem
  have atoms := h.held_atoms premises.reads none_ (h.second_unstaged premises.accepts premises.reads none_ moves second) moves
  have plain : ∀ e ∈ move.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none := by
    intro e mem
    refine second_plain premises.reads h.mem atoms (by simpa using (List.mem_filter.1 mem).2) (inside e mem)
      (values _ ?_)
    rw [← written]
    exact List.mem_map_of_mem mem
  refine h.second_step premises free ex others expressions writes none_ moves second (.inl kind)
    (fun tree fuel is => by
      rw [is]
      refine return_stays h.stands ret fun e only => ⟨tails e only, (calls e only).2, ?_⟩
      exact ((returning_opening opening).1 e (by simp [rowExprs, ret, only])).1) jumps
    fun pi fuel stmt returns row begun => ?_
  have origins : ∀ e ∈ move.stmt.kids.filter (·.prod == "expr"),
      RowOrigin R src f fn (secondReads R src fn f.point move) f.point.pos move.written e := by
    intro e he
    obtain ⟨mem, tag⟩ := List.mem_filter.mp he
    exact row.childOrigin rfl (by rw [stmt, ret]; decide) (by rw [stmt]; exact mem) (.inl (eq_of_beq tag))
  by_cases single : (move.stmt.kids.filter (·.prod == "expr")).length = 1
  · obtain ⟨e, only⟩ := List.length_eq_one_iff.1 single
    refine one_takes returns row (by rw [stmt]; exact ret) (e := e) (by rw [stmt]; exact only)
      (inside e (by rw [only]; exact List.mem_singleton.2 rfl))
      (origins e (by rw [only]; exact List.mem_singleton.2 rfl)) (tails e only) (calls e only).1 (calls e only).2 ?_
      (plain e (by rw [only]; exact List.mem_singleton.2 rfl)) begun
    refine ((returning_opening opening).1 e ?_).1
    simp [rowExprs, ret, only]
  · refine several_takes returns row (by rw [stmt]; exact ret) (es := move.stmt.kids.filter (·.prod == "expr"))
      (by rw [stmt]) (fun e is => single (by rw [is]; rfl)) inside origins plain (fun count d decl => ?_)
      (h.stored_results premises free (newest_reached ex)) begun
    have fields := return_fields premises.reads.types premises.reads.places h.mem
      (h.listed premises.accepts premises.reads).2.2 h.stands kind written.symm
      (by rw [List.length_map]; exact single) count decl
    rintro ⟨e, r⟩ pair
    refine fields (move.written e, r) ?_
    rw [List.zip_map_left]
    exact List.mem_map.2 ⟨(e, r), pair, rfl⟩

end Kernel.FormsProof
