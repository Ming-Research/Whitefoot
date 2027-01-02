module

public import Whitefoot.DescribeProof.Forms.Returning.SecondOutcome

/-!
# A return or a propagation of a call (#2124)

Where the one expression of a return or of a propagation is a call, each edge
of the row has that call (`expression_calls`), so the code has a continuation
from the row's point (`Here.passes`) and the step asks nothing
of the row's end. A call of a function with no declaration has no edge, which
an accepted source does not leave at a point it reaches.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt : SourcePt} {s e : Tree} {rd : ActReads σ} {fuel : Nat}

/-- Each of the edges has a call, and there are none without a declaration of
the function that `e` calls. -/
def AllCall (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (name : String) (e : Tree)
    (es : List (SymEdge σ)) : Prop :=
  (∀ ed ∈ es, ed.call ≠ none) ∧ (es ≠ [] → ∃ dc, declaredCall? prm sp src name e = some dc)

private theorem no_acts (calls : ¬ (callOf prm src e = none ∧ declaredCall? prm sp src f.name e = none))
    (declared : declaredCall? prm sp src f.name e = none) (tag : String) :
    exprActs prm sp src rd σ.truth fuel tag e = none := by
  cases gives : exprActs prm sp src rd σ.truth fuel tag e with
  | none => rfl
  | some r => exact (calls ⟨no_call gives, declared⟩).elim

set_option maxHeartbeats 4000000 in
/-- At phase 0, each edge of a return of one expression, or of a propagation,
has the call that the expression is. -/
theorem expression_calls (zero : pt.phase = 0)
    (form : s.prod = "return_stmt" ∧ s.kids.filter (·.prod == "expr") = [e] ∧ objectOf prm src e = none ∧
        declaredTail? prm sp src f e = none ∨
      s.prod = "let_stmt" ∧ formOf s = none ∧ valueForm? s = none ∧ propagated? s = some e)
    (calls : ¬ (callOf prm src e = none ∧ declaredCall? prm sp src f.name e = none)) :
    AllCall prm sp src f.name e (stmtEdges prm sp src f pt s rd fuel) := by
  cases declared : declaredCall? prm sp src f.name e with
  | none =>
    have never := no_acts (rd := rd) (fuel := fuel) calls declared
    have empty : stmtEdges prm sp src f pt s rd fuel = [] := by
      rcases form with ⟨kind, one, object, transfer⟩ | ⟨kind, shape, noValue, passed⟩
      · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
        simp only [stmtEdges, early0, zero, test, kind, one, transfer, declared, object, never, Option.getD_none, ↓reduceIte]
      · have test : testKind? s = none := by simp [testKind?, noValue, kind]
        simp only [stmtEdges, early0, zero, test, kind, shape, passed, declared, never, Option.getD_none,
          Option.any_none, Bool.false_eq_true, ↓reduceIte]
    rw [empty]
    exact ⟨fun _ mem => absurd mem List.not_mem_nil, fun some_ => absurd rfl some_⟩
  | some dc =>
    refine ⟨?_, fun _ => ⟨dc, declared⟩⟩
    unfold stmtEdges
    extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
      armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
      exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
      form' i moved fields apart values
    have hCall : ∀ k q after, ∀ ed ∈ callEdge k q dc after, ed.call ≠ none := by
      intro k q after ed mem
      simp only [callEdge, callEdgeWith] at mem
      split at mem
      · unfold mkEdge at mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        exact Option.some_ne_none _
      · cases mem
    have hReturn : ∀ k after, ∀ ed ∈ returningCall k dc after, ed.call ≠ none := by
      intro k after ed mem
      simp only [returningCall] at mem
      by_cases none_ : (dc.endsRow || returned.isEmpty) = true
      · rw [ite_eq_left none_] at mem
        split at mem
        · simp only [ending] at mem
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
          exact Option.some_ne_none _
        · cases mem
      · rw [ite_eq_right none_] at mem
        obtain ⟨⟨q, rest⟩, _, mem⟩ := List.mem_flatMap.1 mem
        exact hCall _ _ _ ed mem
    have whole : formOf s = none → apart = none := fun shape => by simp only [apart, shape]
    clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
      startEdge edge apart site listed discarding alone
    rcases form with ⟨kind, one, _, transfer⟩ | ⟨kind, shape, noValue, passed⟩
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      simp only [early0, zero, test, kind, one, transfer, declared, Option.getD_none, ↓reduceIte]
      split
      · exact hCall _ _ _
      · exact hReturn _ _
    · have test : testKind? s = none := by simp [testKind?, noValue, kind]
      simp only [early0, zero, test, kind, whole shape, shape, passed, declared, Option.getD_none, Option.any_none,
        Bool.false_eq_true, ↓reduceIte]
      split
      · exact hCall _ _ _
      · exact fun ed mem => (List.mem_append.1 mem).elim (hCall _ _ _ ed) (hReturn _ _ ed)

end Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- Where each edge of a point has a call, the code has a continuation there. -/
theorem Here.passes (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (called : ∀ ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, ed.call ≠ none) :
    PassesCall (R.symbolic src) (SPt.of f.point) := by
  obtain ⟨g, hg, named, _, _, e0, he0, at0⟩ := point_edge accepts reads h.caller h.state
  obtain rfl : g = fn := same_of_nodup_map reads.functionKeys g hg fn h.mem (named.symm.trans h.named)
  have mem := (edge_from he0).1
  rw [at0] at mem
  have passes := EntryCalls.edge_continues accepts reads hg he0 (called e0 mem)
  rw [at0] at passes
  exact passes

/-- A return or a propagation whose expression is a call takes its step once
the row's stops reach an operation. -/
theorem Here.call_step (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) {e : Tree} (kind : s0.stmt.prod ≠ "atomic_stmt")
    (called : AllCall (R.params src) (R.stateParams src) (R.source src) fn.name e
      (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
    (stops : PassesCall (R.symbolic src) (SPt.of f.point) →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have passes := h.passes accepts reads called.1
  exact ⟨fun is => (kind (by simpa [prodAt, h.stands] using is)).elim,
    fun _ _ _ _ no => (no passes).elim, stops passes⟩

/-- The first row of a return or a propagation of a call. -/
theorem Here.first_call (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt) (zero : f.point.phase = 0)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name pi.stmt = .returning)
    {e : Tree} (form : pi.stmt.prod = "return_stmt" ∧ pi.stmt.kids.filter (·.prod == "expr") = [e] ∨
      propagated? pi.stmt = some e)
    (calls : ¬ (callOf (R.params src) (R.source src) e = none ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none))
    (stops : PassesCall (R.symbolic src) (SPt.of f.point) →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  rcases form with ⟨kind, one⟩ | passed
  · refine h.call_step accepts reads (e := e) (by rw [← read.kind, kind]; decide) ?_ stops
    rw [read.edges]
    exact expression_calls zero
      (.inl ⟨kind, one, ((returning_opening opening).1 e (by simp [rowExprs, kind, one])).1, no_transfer calls⟩) calls
  · obtain ⟨k, x, o, rhs, tree, _, _, form, noValue, _⟩ :=
      propagation_shape reads h.mem h.stands statement passed
    have kind : pi.stmt.prod = "let_stmt" := by rw [tree]; rfl
    refine h.call_step accepts reads (e := e) (by rw [← read.kind, kind]; decide) ?_ stops
    rw [read.edges]
    exact expression_calls zero (.inr ⟨kind, form, noValue, passed⟩) calls

/-- The second row of a return or a propagation of a call. -/
theorem Here.second_call (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) {move : PartMove}
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .returning)
    {e : Tree} (form : move.stmt.prod = "return_stmt" ∧ move.stmt.kids.filter (·.prod == "expr") = [e] ∨
      propagated? move.stmt = some e)
    (calls : ¬ (callOf (R.params src) (R.source src) e = none ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none))
    (stops : PassesCall (R.symbolic src) (SPt.of f.point) →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have same : move.stmt.prod = s0.stmt.prod := partMove_prod moves
  have all : ∀ {es : List (SymEdge (R.setting src))} {leaves : List (Act (R.setting src))},
      AllCall (R.params src) (R.stateParams src) (R.source src) fn.name e es →
      AllCall (R.params src) (R.stateParams src) (R.source src) fn.name e (es.map (letLeave f.point leaves)) := by
    intro es leaves whole
    refine ⟨fun ed mem => ?_, fun some_ => whole.2 fun nil => some_ (by rw [nil]; rfl)⟩
    obtain ⟨ed0, mem0, rfl⟩ := List.mem_map.1 mem
    unfold letLeave
    split
    · exact Option.some_ne_none _
    · next none_ => exact absurd none_ (whole.1 ed0 mem0)
  rcases form with ⟨kind, one⟩ | passed
  · refine h.call_step accepts reads (e := e) (by rw [← same, kind]; decide) ?_ stops
    rw [h.second_edges accepts reads none_ moves second]
    exact all (expression_calls rfl
      (.inl ⟨kind, one, ((returning_opening opening).1 e (by simp [rowExprs, kind, one])).1, no_transfer calls⟩) calls)
  · obtain ⟨k, x, o, rhs, tree, _, _, form, noValue, _⟩ :=
      propagation_shape reads h.mem h.stands (rowStmt_some moves) passed
    have kind : move.stmt.prod = "let_stmt" := by rw [tree]; rfl
    refine h.call_step accepts reads (e := e) (by rw [← same, kind]; decide) ?_ stops
    rw [h.second_edges accepts reads none_ moves second]
    exact all (expression_calls rfl (.inr ⟨kind, form, noValue, passed⟩) calls)

end Kernel.FormsProof
