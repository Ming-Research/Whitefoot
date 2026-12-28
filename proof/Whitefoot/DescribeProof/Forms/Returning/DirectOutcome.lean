import Whitefoot.DescribeProof.Forms.Returning.ResumedOutcome

/-!
# Propagation without a call (#2124)

The type of the expression is the input to the payload projection of the
new binding. Use that type for both variants before the binding is made.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.direct_outcome (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt)
    (phase : f.point.phase = 0) (first : rd = actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) pi.stmt = .returning)
    {e : Tree} (passed : propagated? pi.stmt = some e)
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) e = none)
    (spares : ∀ acts b out, OnEdge R src f st0 acts → Rootless acts →
      Along R src m prior s f st0 inputs acts b out →
      ∀ next acc, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next b.store acc →
        Spares (st0.applyAll acts) f.readAct b (outcomeName f.point.pos))
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have original := row_propagation premises.reads h.mem h.stands
    (by rw [statement]; exact Option.isSome_iff_exists.2 ⟨e, passed⟩)
  have kind := read.kind.trans original.1
  obtain ⟨k, x, o, rhs, shape, right, expr, form, noValue, binds, exprs, fresh⟩ :=
    propagation_shape premises.reads h.mem h.stands statement passed
  have kids : pi.stmt.kids = [.leaf k, .leaf x, .leaf o, rhs] := by rw [shape]; rfl
  have ordinary : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "ordinary_let_rhs") = none := by
    obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
    rw [eq]
    rfl
  have found : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "propagate_let_rhs") = some rhs := by
    obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
    rw [eq]
    rfl
  obtain ⟨same, written_eq⟩ := read.whole phase
  have prop : propagated? s0.stmt = some e := by rw [← same]; exact passed
  have binds0 : bindsAfter s0 = [x.text] := by
    rw [← (Scope.row_binds premises.reads h.mem h.stands).after, statement, binds]
  have mem : rhs ∈ s0.stmt.kids := by rw [← same, kids]; simp
  have root := root_of (stmt_derived premises.reads h.mem h.stands)
  have own := (right_own root original.1 mem (by rw [right]; decide)).kid root
    (List.mem_of_find?_eq_some expr) (by rw [found_prod expr]; decide)
  have here := (h.listed premises.accepts premises.reads).2.2
  have inside := own_expr premises.reads h.mem here h.stands (by rw [original.1]; decide)
    (by rw [original.1]; decide) own (found_prod expr)
  obtain ⟨_, _, map⟩ := RootTypes.map_read premises.reads h.mem
  obtain ⟨_, typed, _⟩ := map.binding here h.stands (b := binderName x.text f.point.pos)
    (ty := ((R.stateParams src).exprTy fn f.point.pos e).bind fun t =>
      pathTy (R.setting src) t [.payload "Ok" "value"]) (by
        unfold introduced
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
        simp [original.1, prop, binds0])
  obtain ⟨ty, type, _⟩ := Option.bind_eq_some_iff.1 typed
  have object := ((returning_opening opening).1 e (by rw [exprs]; exact List.mem_cons_self)).1
  refine h.ordinary_step premises free ex expressions writes read statement phase (.inl rfl)
    (.inr original) jumps fun _ ret row begun => ?_
  exact propagates ret row kind form noValue kids ordinary found expr binds
    (by rw [written_eq]; exact inside) call declared object (ty := ty) (by rw [first]; exact type)
    (premises.reads.places.outcomes fn h.mem (f.point.pos, s0)
      (List.mem_filterMap.2 ⟨f.point.pos, here, by rw [h.stands]; rfl⟩) _ _ prop type)
    spares (machine_before premises.reads h.mem ⟨"%outcome", by decide, f.point.pos, rfl⟩) fresh begun

end Kernel.FormsProof
