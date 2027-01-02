module

public import Whitefoot.DescribeProof.Forms.Returning.DirectOutcome
public import Whitefoot.DescribeProof.Forms.Returning.SecondRow

/-!
# A propagation over held values (#2124)

A propagation that moves a part out of an owner evaluates its expression in its
second row, over the values the first row held. The row binds a success's
payload or returns the failure as the propagation of phase 0 does
(`propagates`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- The propagation the source wrote passes on the expression that the second
row evaluates over the held values. -/
theorem Here.second_passed (h : Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) {e : Tree}
    (passed : propagated? move.stmt = some e) :
    s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true ∧
      propagated? s0.stmt = some (move.written e) ∧ RowKids (move.written e) s0.stmt := by
  have statement := rowStmt_some moves
  obtain ⟨kind, has⟩ := row_propagation reads h.mem h.stands
    (by rw [statement]; exact Option.isSome_iff_exists.2 ⟨e, passed⟩)
  have root := root_of (stmt_derived reads h.mem h.stands)
  obtain ⟨r, hr, prod⟩ := List.any_eq_true.1 has
  have prod := beq_iff_eq.1 prod
  obtain ⟨k, x, o, shape, low, shaped, _⟩ := name_after root kind hr (by rw [prod]; decide)
  have apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" := by
    intro _ y mem
    rw [shape] at mem
    simp only [Tree.kids, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact (by decide : ("" : String) ≠ "place")
    · exact (by decide : ("" : String) ≠ "place")
    · exact (by decide : ("" : String) ≠ "place")
    · rw [prod]
      decide
  have back := second_back root (h.held_atoms reads none_ (by simp [stagedList?, kind]) moves) moves apart
  obtain ⟨rhs, found, expr⟩ := Option.bind_eq_some_iff.1 passed
  have right := back.find found
  have inner := back.inner (by rw [found_prod found]; decide) (by rw [found_prod found]; decide) expr
  have prop : propagated? s0.stmt = some (move.written e) := Option.bind_eq_some_iff.2 ⟨_, right, inner⟩
  refine ⟨kind, has, prop, ?_⟩
  have paren : x.text ≠ "(" := fun eq => by
    have p := readable_text paren_formed (by decide +kernel) shaped eq
    rw [low] at p
    cases p
  refine row_kids (statement_grown reads h.mem h.stands) (fun _ => by simp [shape, formOf, low, paren]) ?_
    fun ret => absurd (kind.symm.trans ret) (by decide)
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  have expr0 : ks.find? (·.prod == "expr") = some (move.written e) := by
    simpa [propagated?, shape, Tree.kids, Tree.prod] using prop
  simpa [shape, rowExprs, Tree.kids, Tree.prod, letRights] using expr0

/-- **A propagation of a value that a part move held**, which no call gives. -/
theorem Here.second_outcome (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .returning)
    {e : Tree} (passed : propagated? move.stmt = some e)
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have reach := newest_reached ex
  obtain ⟨kind0, has, prop, _⟩ := h.second_passed premises.reads none_ moves passed
  obtain ⟨k, x, o, rhs, shape, right, expr, form, noValue, binds, exprs, fresh⟩ :=
    propagation_shape premises.reads h.mem h.stands (rowStmt_some moves) passed
  have object := ((returning_opening opening).1 e (by rw [exprs]; exact List.mem_cons_self)).1
  have kids : move.stmt.kids = [.leaf k, .leaf x, .leaf o, rhs] := by rw [shape]; rfl
  have kind : move.stmt.prod = "let_stmt" := by rw [shape]; rfl
  obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
  have plain : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "ordinary_let_rhs") = none := by
    rw [eq]
    rfl
  have found : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "propagate_let_rhs") = some rhs := by
    rw [eq]
    rfl
  have binds0 : bindsAfter s0 = [x.text] := by
    rw [← (Scope.row_binds premises.reads h.mem h.stands).after, rowStmt_some moves, binds]
  obtain ⟨rhs0, right0, expr0⟩ := Option.bind_eq_some_iff.1 prop
  have root := root_of (stmt_derived premises.reads h.mem h.stands)
  have own := (right_own root kind0 (List.mem_of_find?_eq_some right0) (by rw [found_prod right0]; decide)).kid root
    (List.mem_of_find?_eq_some expr0) (by rw [found_prod expr0]; decide)
  have here := (h.listed premises.accepts premises.reads).2.2
  have inside := own_expr premises.reads h.mem here h.stands (by rw [kind0]; decide)
    (by rw [kind0]; decide) own (found_prod expr0)
  obtain ⟨_, _, map⟩ := RootTypes.map_read premises.reads h.mem
  obtain ⟨_, typed, _⟩ := map.binding here h.stands (b := binderName x.text f.point.pos)
    (ty := ((R.stateParams src).exprTy fn f.point.pos (move.written e)).bind fun t =>
      pathTy (R.setting src) t [.payload "Ok" "value"]) (by
        unfold introduced
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
        simp [kind0, prop, binds0])
  obtain ⟨ty, type, _⟩ := Option.bind_eq_some_iff.1 typed
  refine h.second_step premises free ex others expressions writes none_ moves second (.inr ⟨kind0, has⟩)
    (fun tree fuel is => by rw [is]; exact propagating_stays h.stands kind form noValue passed binds declared)
    jumps fun pi fuel stmt ret row begun => ?_
  rw [← stmt] at kind form noValue kids binds fresh
  exact propagates ret row kind form noValue kids plain found expr binds inside
    (row.sideOrigin rfl kind (rhs := rhs) (by rw [kids]; simp) (.inr (.inl right)) expr) call declared object (ty := ty) type
    (premises.reads.places.outcomes fn h.mem (f.point.pos, s0)
      (List.mem_filterMap.2 ⟨f.point.pos, here, by rw [h.stands]; rfl⟩) _ _ prop type)
    (h.outcome_spared others (reached_plain premises free reach))
    (machine_before premises.reads h.mem ⟨"%outcome", by decide, f.point.pos, rfl⟩) fresh begun

end Kernel.FormsProof
