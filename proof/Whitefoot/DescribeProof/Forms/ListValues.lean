module

public import Whitefoot.DescribeProof.Forms.ListJump
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.Forms.SpentRows

/-!
# Ordinary expressions in a staged return (#2122)

The expression names its result by the stage, even if its operands
were held on an earlier row. The expression spends the saved values while their
bindings stay in scope through collection.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed

-- The expression naming and call lemmas follow #2124's Direct and Stages.
section Named

open DescribeProof.Formed

variable {σ : StateSetting}

/-- The acts of an atom give its value the name they are asked to. -/
private theorem atom_named (rd : ActReads σ) (name : String) : ∀ (fuel : Nat) (a : Tree),
    Gives (atomActs rd name fuel a) fun x => x.2 = name
  | 0, _ => by
    unfold atomActs
    exact gives_none
  | fuel + 1, a => by
    unfold atomActs
    split
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      · exact gives_none
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      · split
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some rfl
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_,_⟩ _ => ?_
            exact gives_bind (gives_any _) fun ⟨_,_⟩ _ => gives_some rfl
          · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      split
      · split
        · exact gives_some rfl
        · exact gives_none
      · exact gives_none
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none

/-- So do the acts of an expression. -/
private theorem expr_named {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : x = name := by
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => x.2 = name from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some rfl
  · exact atom_named rd name fuel _
  · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
  · split
    · split
      · exact gives_none
      · refine gives_bind (gives_any _) fun _ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none
  · exact gives_none

end Named

/-- An expression that evaluates calls no function of the source. -/
theorem no_call {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) : callOf prm src e = none := by
  unfold callOf
  split
  · rename_i ck kids
    split
    · rfl
    · split
      · rename_i callee resolved
        exfalso
        unfold exprActs at gives
        exact absurd gives (by simp [kids, resolved])
      · rfl
  · rfl

variable {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop}

variable {fn : SourceFn} {s0 e value stmt : Tree} {es : List Tree} {i : Nat}
  {second : Bool} {written : Tree → Tree} {gone : List String}
variable {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

theorem ordinary_row {rd : ActReads (R.setting program)}
    (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (undeclared : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value = none)
    (object : objectOf (R.params program) (R.source program) value = none)
    (inside : (f.point.pos, written value) ∈ typedExprs fn)
    (name : (listedValues (R.params program) (R.stateParams program) (R.source program) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? =
      some (stageName f.point "value")) :
    Continues R program env m prior s f strand ∧
      WritesValue R program env m s f strand i es.length (rd.exprTy value) ∧
      ∀ t evs ctl, execRow strand.reach (Code.rowAt (R.code program) f.point f.act) m.store [] = .ok t evs ctl →
        ∀ z ∈ gone, (R.reading program m prior s f).place z = some (.binding f.readAct z) ∧
          referentBinding z = none ∧ Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct z) := by
  obtain ⟨is, from_⟩ := stage_phase stageAt
  have phase := from_
  unfold leavePhase at phase
  rcases here.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨ordinary, row⟩ | blocked
  rotate_left
  · refine ⟨blocked _ _, ?_, ?_⟩
    all_goals intro t events ctl ran
    all_goals exact ((blocked (fun _ _ _ => False) False).ok ran).elim
  obtain ⟨pi, info, stmtEq, scope, fuels, _⟩ := position_info here.stands
  have atReads := here.atReads ordinary premises expressions writes (form.reads here.stands here.named here.caller stageAt item)
  let fuel := s0.stmt.tokens.length * 4 + 8
  let base := actReads (R.params program) (R.stateParams program) (R.source program) fn f.point
  have stages : symEdgesOf (R.params program) (R.stateParams program) (R.source program) fn f.point =
      listEdges (R.params program) (R.stateParams program) (R.source program) fn f.point base fuel es i second := by
    unfold symEdgesOf
    simp only [here.stands, ← here.named, stageAt]
    rfl
  have nonempty := (here.listed premises.accepts premises.reads).1
  rw [stages] at nonempty
  obtain ⟨edge, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have closed := Opening.opens_closed (Opening.listEdges_shut _ _ _ _ _ _ _ _ edge mem)
  have member := mem
  rw [← stages] at member
  have edgeAt (acts : List (Act (R.setting program))) := stage_edge (acts := acts) (σ := R.setting program) (ph := afterListed es.length i) here.caller here.stands info
    (by rw [stmtEq]; exact is) (by rw [stmtEq]; exact statement_grown premises.reads here.mem here.stands) from_
    (by unfold afterListed leavePhase; split <;> omega)
  have made : ∃ acts x,
      exprActs (R.params program) (R.stateParams program) (R.source program) rd (R.setting program).truth fuel
        (stageName f.point "value") value = some (acts, x) ∧
      edge.acts = acts ++ ([] : List String).map .leave ∧
      edge.dst = { f.point with phase := afterListed es.length i } ∧ edge.call = none ∧ edge.exit = none := by
    unfold listEdges at mem
    dsimp only [base] at mem
    cases form with
    | direct none_ =>
      simp only [item, listedItem, none_, undeclared, object] at mem
      split at mem
      · next gives =>
        rw [edgeAt] at mem
        obtain rfl := List.mem_singleton.1 mem
        exact ⟨_, _, gives, (List.append_nil _).symm, rfl, rfl, rfl⟩
      · cases mem
    | held move moves later =>
      simp only [item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, undeclared, object] at mem
      split at mem
      · next gives =>
        rw [edgeAt] at mem
        obtain rfl := List.mem_singleton.1 mem
        exact ⟨_, _, gives, (List.append_nil _).symm, rfl, rfl, rfl⟩
      · cases mem
  obtain ⟨acts, x, gives, eq, dst, noCall, noExit⟩ := made
  obtain rfl := expr_named gives
  have call := no_call gives
  have instance_ := no_instance gives f.point.fn none
  have steps : Code.rowAt (R.code program) f.point f.act =
      withExpr (R.params program) (R.source program) f.readAct rd.names fuel value fun h =>
        .write (listSlot f.readAct i) h (.finish (.goto { f.point with phase := afterListed es.length i })) := by
    rw [row, ← here.own]
    unfold sourceRowOf sourceRowWith
    simp only [here.caller, here.fn_, info, stmtEq, stageAt]
    unfold listRow
    rw [show pi.scope = base.names from scope]
    dsimp only [base]
    cases form with
    | direct none_ =>
      simp only [item, listedItem, none_, call, instance_, object, fuels, fuel, here.caller]
    | held move moves later =>
      simp only [item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, call, instance_, object, fuels, fuel, here.caller]
  have origin := (form.source here premises.reads stageAt item).origin atReads.reads
  have result := value_takes (gone := []) premises free reach others here atReads stageAt item name inside origin gives steps
    (by intro _ _ _ _ z mem; cases mem) member eq dst noCall noExit closed
  refine ⟨result.1, result.2, ?_⟩
  intro t events ctl ran z mem
  cases form with
  | direct => cases mem
  | held move moves later =>
    unfold ListedItem.names at mem
    rw [List.map_map] at mem
    obtain ⟨⟨y, tree⟩, there, rfl⟩ := List.mem_map.1 mem
    obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) stageAt
    have listed := List.mem_of_getElem? item
    rw [← exprs] at listed
    have W := DescribeProof.RootTypes.row_written
      (DescribeProof.RootTypes.root_of (DescribeProof.RootTypes.stmt_derived premises.reads here.mem here.stands))
      (show e ∈ rowExprs s0.stmt by simp only [rowExprs, ret]; exact listed)
    obtain ⟨used, noExchange⟩ := second_value moves (.returns _ (by simp [W.prod])) W gives
    refine ⟨reading_place (binder_own _ _), binder_own _ _, ?_⟩
    let current := listedItem (scopeAt fn f.point.pos) i e
    have lookup : (current.names f.point.pos move ++ scopeAt fn f.point.pos).lookup y =
        some (binderName (listedKey i y) f.point.pos) :=
      listed_lookup (move := move) (scope := scopeAt fn f.point.pos) (z := (y, tree)) current f.point.pos there
    exact spent_expression premises free reach here.ready here.at_ here.reach_plain
      (value := (rowExprs move.stmt).headD e) (fuel := fuel)
      (k := fun h => .write (listSlot f.readAct i) h (.finish (.goto { f.point with phase := afterListed es.length i })))
      lookup (used _ there) noExchange (fun v => quiet_owned_write _ _ (quiet_finish _))
      (fun _ => closes_write here.reach_plain (.inr ⟨_, rfl, fun _ => rfl, rfl⟩)) steps ran

open DescribeProof.RootTypes

/-- Replacing a call's operands does not change whether it makes a handle. -/
private theorem no_original_object {prm : RowParams} {src : Source} {ops : List Tree}
    (none_ : objectOf prm src (withOperands e ops) = none) : objectOf prm src e = none := by
  unfold objectOf
  split
  · next ck kids =>
    have replaced : (withOperands e ops).kids = [.node "call" (ck.map (withArguments ops))] := by
      unfold withOperands
      rw [kids]
      rfl
    unfold objectOf at none_
    simp only [replaced, call_leaf, call_resolved] at none_
    split
    · rfl
    · next plain =>
      rw [ite_eq_right plain] at none_
      split
      · next resolved => rw [resolved] at none_; cases none_
      · rfl
  · rfl

/-- Read the type at the expression in the source, and the result
name at the point that actually evaluates it. -/
theorem ordinary_source {rd : ActReads (R.setting program)}
    (here : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (undeclared : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name e = none)
    (object : objectOf (R.params program) (R.source program) value = none) :
    rd.exprTy value = (R.stateParams program).exprTy fn f.point.pos e ∧
    (f.point.pos, written value) ∈ typedExprs fn ∧
    (listedValues (R.params program) (R.stateParams program) (R.source program) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? =
      some (stageName f.point "value") := by
  obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) stageAt
  have mem := List.mem_of_getElem? item
  rw [← exprs] at mem
  have inside : e ∈ rowExprs s0.stmt := by simp only [rowExprs, ret]; exact mem
  have root := root_of (stmt_derived reads here.mem here.stands)
  have W := row_written root inside
  have own : Own s0.stmt e := (Own.self (t := s0.stmt) (by rw [ret]; decide)).kid root
    (List.mem_filter.1 mem).1 (by rw [W.prod]; decide)
  obtain ⟨named, free⟩ := row_named inside
  have typed := Listed.typed_at (here.listed accepts reads).2.2 here.stands
    (e := e) (by rw [Listed.no_guard named (no_when root.derived free)]; exact Listed.trees_expr own W.prod)
  have name := value_name here accepts reads laws stageAt item form
  suffices written value = e ∧ objectOf (R.params program) (R.source program) e = none by
    rw [this.1]
    rw [undeclared, this.2] at name
    refine ⟨?_, typed, name⟩
    have eq := this.1
    cases form with
    | direct => rfl
    | held => exact congrArg ((R.stateParams program).exprTy fn f.point.pos) eq
  cases form with
  | direct => exact ⟨rfl, object⟩
  | held move moves later =>
    have kids : RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [W.prod])
    obtain ⟨ops, shape, _, back, _⟩ := moved_written moves kids.rows W
    have moved : RowKids (withOperands e ops) move.stmt := by
      rw [shape]
      refine kids.moved W.prod fun c eq => ?_
      rw [eq]
      exact withOperands_one c ops
    rw [moved.rows] at object ⊢
    exact ⟨back, no_original_object (ops := ops) object⟩

/-- A malformed object arity would leave the point without an edge. -/
theorem object_arity {rd : ActReads (R.setting program)} {op : ObjectOp} {args : List Tree}
    (here : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (object : objectOf (R.params program) (R.source program) value = some (op, args)) :
    ∃ a, args = [a] := by
  have nonempty := (here.listed accepts reads).1
  have edges : symEdgesOf (R.params program) (R.stateParams program) (R.source program) fn f.point =
      listEdges (R.params program) (R.stateParams program) (R.source program) fn f.point
        (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
        (s0.stmt.tokens.length * 4 + 8) es i second := by
    unfold symEdgesOf
    simp only [here.stands, ← here.named, stageAt]
    rfl
  rw [edges] at nonempty
  have undeclared := object_undeclared object (R.stateParams program) fn.name
  cases args with
  | nil =>
    cases form with
    | direct none_ => simp [listEdges, item, listedItem, none_, undeclared, object] at nonempty
    | held move moves later => exact (nonempty (by simp only [listEdges, item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, undeclared, object])).elim
  | cons a tail =>
    cases tail with
    | nil => exact ⟨a, rfl⟩
    | cons b rest =>
      cases form with
      | direct none_ => simp [listEdges, item, listedItem, none_, undeclared, object] at nonempty
      | held move moves later => exact (nonempty (by simp only [listEdges, item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, undeclared, object])).elim

/-- A direct stage outside calls has no held bindings to retire. -/
theorem direct_noncall_row
    (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (undeclared : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name e = none)
    (plain : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none) :
    Continues R program env m prior s f strand := by
  let base := actReads (R.params program) (R.stateParams program) (R.source program) fn f.point
  have form : ValueRow base f.point.pos s0.stmt e i second s0.stmt base id e [] := .direct plain
  cases object : objectOf (R.params program) (R.source program) e with
  | some pair =>
    obtain ⟨op, args⟩ := pair
    obtain ⟨a, rfl⟩ := object_arity here premises.accepts premises.reads stageAt item form object
    exact (object_row premises free reach within others here expressions writes jumps stageAt item form object).1
  | none =>
    obtain ⟨_, inside, name⟩ := ordinary_source here premises.accepts premises.reads premises.laws stageAt item form undeclared object
    exact (ordinary_row premises free reach others here expressions writes jumps stageAt item form undeclared object inside name).1

/-- A direct ordinary item delivers the value at its original type. -/
theorem value_filled
    (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (undeclared : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name e = none)
    (plain : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none)
    (object : objectOf (R.params program) (R.source program) e = none) :
    WritesValue R program env m s f strand i es.length ((R.stateParams program).exprTy fn f.point.pos e) := by
  intro t events ctl ran m1 st1 step found
  have jumps : PlainJump R program m f strand :=
    fun _ _ _ jump => here.ordinary_step premises free reach
      ((stepBy_started (R.started program start received) env m s).trans step) jump
  let base := actReads (R.params program) (R.stateParams program) (R.source program) fn f.point
  have form : ValueRow base f.point.pos s0.stmt e i second s0.stmt base id e [] := .direct plain
  obtain ⟨_, inside, name⟩ := ordinary_source here premises.accepts premises.reads premises.laws stageAt item form undeclared object
  exact (ordinary_row premises free reach others here expressions writes jumps stageAt item form undeclared object inside name).2.1 t events ctl ran m1 st1 step found

end Kernel.FormsProof.ListStage
