module

public import Whitefoot.DescribeProof.Forms.Returning.LateRows
public import Whitefoot.DescribeProof.Forms.Returning.Points

/-!
# Returning from a statement row (#2124)

The row and the symbolic edges use the same statement after substitution
of held operands. At the opening, each expression is still the original
one at its source position.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}

theorem Here.returning_statement (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt ∨
      f.point.phase = 17 ∧ (stagedList? (R.params src) (R.source src) fn.name s0.stmt).isSome = true ∧ pi.stmt = s0.stmt)
    {p : Nat} (phase : f.point.phase = p) (low : p = 0 ∨ p = 1 ∨ p = 17)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (jumps : PlainJump R src m f strand)
    (takes : Code.rowAt (R.code src) f.point f.act =
        sourceRowOf (R.params src) (R.source src) posInfo f.point f.act →
      Returns R src m prior s f st0 inputs strand fn pi rd fuel fn.name f.point.pos p s0 →
      AtRow R src env start m prior s f st0 strand fn ⟨fn.name, f.point.pos, p, none⟩ pi rd fuel written →
      Begun R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, p, none⟩ pi []
        (R.reading src m prior s f) inputs →
      Does strand.reach (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, p, none⟩ pi.stmt rd fuel))
        (R.SiteReached src) (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
          ⟨fn.name, f.point.pos, p, none⟩ f.readAct fn pi) m.store []) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  refine ⟨?_, ?_⟩
  · intro is
    rcases kind with k | ⟨k, _⟩ <;> simp [prodAt, h.stands, k] at is
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [phase]
    rcases low with rfl | rfl | rfl <;> decide
  rcases h.source_or_blocked ordinary jumps with ⟨role, source⟩ | blocked
  case inr => exact blocked _ _
  have row := h.atRow role premises.static expressions writes read
  have begun := h.begun premises.validity source read
  have point : f.point = ⟨fn.name, f.point.pos, p, none⟩ :=
    RootTypes.source_same h.named rfl phase h.caller
  have after : bindsAfter pi.stmt = bindsAfter s0 := by
    rcases statement with eq | ⟨_, _, eq⟩
    · rw [← eq]
      exact (Scope.row_binds premises.reads h.mem h.stands).after
    · rw [eq]
      exact (Scope.SameBinds.original (RootTypes.stmt_same (RootTypes.stmt_bare_at premises.reads h.mem h.stands))).after
  rw [phase] at statement
  have ret := h.returns premises free ex (rd := rd) (fuel := fuel) point low kind statement after
    (read.edges.trans (by rw [point]))
  rw [point] at row begun
  have ran := takes source ret row begun
  rw [source, read.row, read.edges, ← h.own, point]
  exact ⟨fun _ _ _ ok _ => ran.1 _ _ _ ok, ran.2⟩

theorem Here.single_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt)
    (phase : f.point.phase = 0)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name pi.stmt = .returning)
    (kind : pi.stmt.prod = "return_stmt") {e : Tree} (one : pi.stmt.kids.filter (·.prod == "expr") = [e])
    (tail : tailArgs (R.params src) (R.source src) fn e = none)
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (values : ∀ e ∈ s0.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have original := read.kind.symm.trans kind
  refine h.returning_statement premises free ex expressions writes read (.inl statement) phase (.inl rfl)
    (.inl original) jumps fun _ ret row begun => one_takes ret row kind one ?_
      (by rw [(read.whole phase).2]; exact .plain) tail call declared ?_
      (values e (by rw [← (read.whole phase).1, one]; exact List.mem_singleton.2 rfl)) begun
  · obtain ⟨same, eq⟩ := read.whole phase
    rw [eq, id_eq]
    apply h.return_typed premises.accepts premises.reads original
    rw [← same, one]
    exact List.mem_singleton.2 rfl
  · refine ((returning_opening opening).1 e ?_).1
    simp [rowExprs, kind, one]

end Kernel.FormsProof
