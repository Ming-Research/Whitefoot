module

public import Whitefoot.DescribeProof.Expressions.HeldOrigins
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.ListArrival
public import Whitefoot.DescribeProof.Forms.SecondStatement
public import Whitefoot.DescribeProof.Forms.HeldSlots
public import Whitefoot.DescribeProof.Forms.ListArguments

/-!
# The source of an object argument in a returned list (#2122)

Treat one expression as the single expression of a return for the
operand rewrite. Its type and that of its argument still come from
the original return at the same position.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.RootTypes StateProof

variable {σ : StateSetting} {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 e value stmt : Tree} {es : List Tree} {i : Nat}
  {second : Bool} {rd : ActReads σ} {written : Tree → Tree} {gone : List String} {op : ObjectOp}

/-- The singleton return used by the operand rewrite. -/
private theorem singleton_row (W : RootTypes.Written e) :
    RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [W.prod])

/-- The second row finds each held value under its name. -/
theorem listed_lookup {move : PartMove} {scope : List (String × String)} (item : ListedItem) (pos : SPos)
    {z : String × Tree} (mem : z ∈ move.held) :
    (item.names pos move ++ scope).lookup z.1 = some (binderName (listedKey item.index z.1) pos) := by
  unfold ListedItem.names
  generalize move.held = held at mem ⊢
  induction held with
  | nil => cases mem
  | cons h held ih =>
    obtain ⟨x, a⟩ := h
    rw [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases same : z.1 = x
    · rw [same, beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.2 same]
      exact ih ((List.mem_cons.1 mem).resolve_left fun eq => same (congrArg Prod.fst eq))

theorem ValueRow.source_call
    (form : ValueRow (actReads prm sp src fn pt) pt.pos s0.stmt e i second stmt rd written value gone)
    (W : RootTypes.Written e) {ck' : List Tree} (call : value.kids = [.node "call" ck']) :
    ∃ ck t, Restated prm src written (.node "return_stmt" [e]) t e value ck ck' ∧
      rd.exprTy value = sp.exprTy fn pt.pos e ∧
      ∀ y ∈ gone, ∃ x, y = binderName (listedKey i x) pt.pos ∧ rd.names.lookup x = some y ∧
        (∃ a ∈ argumentsOf ck, (movedPart? a).isSome = true) ∧
        (moveOf x ∈ argumentsOf ck' ∨
          (∃ b ∈ argumentsOf ck', Borrowing b) ∧ ∃ a ∈ argumentsOf ck, Borrowing a) := by
  have kids := singleton_row W
  cases form with
  | direct =>
    exact ⟨ck', _, restated_own prm src kids W (by rw [kids.rows]; exact List.mem_cons_self) call,
      rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | held move moves later =>
    have mem : (rowExprs move.stmt).headD e ∈ rowExprs move.stmt := by
      obtain ⟨ops, shape, _⟩ := moved_written moves kids.rows W
      have moved : RowKids (withOperands e ops) move.stmt := by
        rw [shape]
        refine kids.moved W.prod fun c eq => ?_
        rw [eq]
        exact withOperands_one c ops
      rw [moved.rows]
      exact List.mem_cons_self
    obtain ⟨ck, same, part, held⟩ := restated_moved prm src moves kids W mem call
    refine ⟨ck, _, same, ?_, fun y there => ?_⟩
    · change sp.exprTy fn pt.pos (move.written _) = _
      rw [same.back]
    · rw [ListedItem.names, List.map_map] at there
      obtain ⟨z, inside, rfl⟩ := List.mem_map.1 there
      exact ⟨z.1, rfl, listed_lookup (listedItem (actReads prm sp src fn pt).names i e) pt.pos inside, part, held z inside⟩

/-- An operation on an object enters no function. -/
theorem object_only {as : List Tree} (object : objectOf prm src e = some (op, as)) (caller : String) :
    callOf prm src e = none ∧ instanceOf? prm src caller none e = none := by
  unfold objectOf at object
  split at object
  · next ck kids =>
    split at object
    · cases object
    · next plain =>
      split at object
      · next resolved =>
        unfold callOf instanceOf?
        rw [kids]
        simp only [ite_eq_right plain, resolved]
        split <;> exact ⟨True.intro, rfl⟩
      · cases object
  · cases object

theorem object_undeclared {as : List Tree} (object : objectOf prm src e = some (op, as))
    (sp : SourceStateParams σ) (caller : String) : declaredCall? prm sp src caller e = none := by
  obtain ⟨call, instance_⟩ := object_only object caller
  unfold declaredCall?
  rw [call, instance_]
  unfold objectOf at object
  split at object
  · next ck kids =>
    split at object
    · cases object
    · next plain =>
      split at object
      · next resolved => simp only [kids, ite_eq_right plain, resolved]
      · cases object
  · cases object

private theorem object_call {as : List Tree} (object : objectOf prm src e = some (op, as)) :
    ∃ ck, e.kids = [.node "call" ck] ∧ as = argumentsOf ck := by
  unfold objectOf at object
  split at object
  · next ck kids =>
    split at object
    · cases object
    · split at object
      · cases object
        exact ⟨ck, kids, rfl⟩
      · cases object
  · cases object

/-- The source's call makes the object that the statement read makes. -/
private theorem original_object {s t e' : Tree} {ck ck' : List Tree} (same : Restated prm src written s t e e' ck ck')
    (object : objectOf prm src e' = some (op, argumentsOf ck')) : objectOf prm src e = some (op, argumentsOf ck) := by
  rw [same.call] at object
  rw [same.source]
  unfold objectOf at object ⊢
  simp only [Tree.kids, same.leaf, same.resolved] at object ⊢
  split at object
  · cases object
  · next plain =>
    rw [ite_eq_right plain]
    split at object
    · cases object
      rfl
    · cases object

/-- A type each handle is of ranges over no integers and has no variants. -/
private theorem handle_typed {σ : StateSetting} (laws : StateLaws σ) {ty : σ.Ty} (typed : ∀ o, σ.typed (.handle o) ty = true)
    (o : ObjId) : typedHeld σ (.owned (.handle o)) ty = true := by
  have plain : inTypeRange σ (.owned (.handle o)) ty = true := by
    unfold inTypeRange
    split
    · next lo hi range =>
      obtain ⟨_, _, _, is, _⟩ := laws.ranges _ _ _ _ (typed o) range
      cases is
    · next variants =>
      obtain ⟨_, _, _, is, _⟩ := laws.variants _ _ _ (typed o) variants
      cases is
    · rfl
  unfold typedHeld
  rw [plain, Bool.true_and]
  exact typed o

variable {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop}

/-- A held expression belongs to the rewrite of this result at its evaluation phase. -/
theorem ValueRow.source {rd : ActReads (R.setting program)}
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (h : Here R program m prior s f strand fn s0 st0 inputs) (reads : R.Reads program)
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e) :
    HeldOrigin.FromRow (R.params program) (R.source program) fn f.point stmt written value := by
  cases form with
  | direct => exact .inl rfl
  | held move moves later =>
    obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) at_
    have inside : e ∈ rowExprs s0.stmt := by
      simp only [rowExprs, ret, exprs]
      exact List.mem_of_getElem? item
    have W := row_written (root_of (stmt_derived reads h.mem h.stands)) inside
    have kids := singleton_row W
    obtain ⟨ops, shape, _⟩ := moved_written moves kids.rows W
    have moved : RowKids (withOperands e ops) move.stmt := by
      rw [shape]
      refine kids.moved W.prod fun c eq => ?_
      rw [eq]
      exact withOperands_one c ops
    rw [h.named, later] at at_
    refine HeldOrigin.staged h.caller h.stands at_ item moves ?_
    rw [moved.rows]
    rfl

/-- A one-argument object operation that holds a part cannot also have
a borrowing argument. Every held binding is consumed by that argument. -/
theorem object_types (h : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e) {rd : ActReads (R.setting program)}
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone) {a : Tree}
    (object : objectOf (R.params program) (R.source program) value = some (op, [a])) :
    (∃ ak, a = .node "atom" ak) ∧ (f.point.pos, written (atomExpr a)) ∈ typedExprs fn ∧
    rd.exprTy value = (R.stateParams program).exprTy fn f.point.pos e ∧
    (∀ ty, rd.exprTy value = some ty → ∀ o, typedHeld (R.setting program) (.owned (.handle o)) ty = true) ∧
    (listedValues (R.params program) (R.stateParams program) (R.source program) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? =
      some (stageName f.point "object") ∧
    ∀ y ∈ gone, ∃ x, y = binderName (listedKey i x) f.point.pos ∧ rd.names.lookup x = some y ∧ a = moveOf x := by
  obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) at_
  have inside : e ∈ rowExprs s0.stmt := by
    simp only [rowExprs, ret, exprs]
    exact List.mem_of_getElem? item
  obtain ⟨named, other⟩ := row_named inside
  have W := row_written (root_of (stmt_derived reads h.mem h.stands)) inside
  obtain ⟨ck', call, one⟩ := object_call object
  have obj := object
  rw [one] at obj
  obtain ⟨ck, t, same, types, left⟩ := form.source_call W call
  have made := original_object same obj
  obtain ⟨typed, operands⟩ := FormsProof.object_argument reads h.mem (h.listed accepts reads).2.2 h.stands
    named other inside made
  have args := same.args
  rw [← one, List.map_singleton] at args
  refine ⟨node_of (same.atoms a (by rw [← one]; exact List.mem_cons_self)) (by decide), ?_, types, ?_, ?_, ?_⟩
  · rw [same.exprs]
    exact (operands _ (by rw [← args]; exact List.mem_cons_self)).2
  · intro ty is
    rw [types] at is
    rw [← args] at made
    exact handle_typed laws (reads.types.objects fn h.mem _ typed op _ ty made is).1
  · have name := value_name h accepts reads laws at_ item form
    rw [object_undeclared made _ _, made] at name
    exact name
  · intro y gone_
    obtain ⟨x, eq, found, ⟨p, part, moved⟩, what⟩ := left y gone_
    refine ⟨x, eq, found, ?_⟩
    rcases what with moves | ⟨_, b, borrows, borrow⟩
    · rw [← one] at moves
      exact (List.mem_singleton.1 moves).symm
    · rw [← args] at part borrows
      rw [List.mem_singleton.1 part] at moved
      rw [List.mem_singleton.1 borrows] at borrow
      obtain ⟨amp, q, kids⟩ := borrow
      simp [movedPart?, kids] at moved

private theorem quiet_object {r : StrandReach} (op : ObjectOp) (slot : Place) (dst : SourcePt) (v : Held) :
    Quiet r (op.apply v slot dst) := by
  cases op with
  | create _ _ =>
    cases v with
    | owned _ => exact quiet_finish _
    | ref _ _ => exact quiet_outside _
    | range _ _ _ => exact quiet_outside _
  | share =>
    cases v with
    | owned _ => exact quiet_outside _
    | range _ _ _ => exact quiet_outside _
    | ref q _ =>
      show Quiet r (Row.read q _)
      refine quiet_operands.read (l := fun _ => .outside "") q fun v => ?_
      split
      · exact quiet_finish _
      · exact quiet_outside _

variable {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- Recover the argument acts and the type of the handle from the
nonempty edge list. The machine and the edge use the same next phase. -/
theorem object_row {rd : ActReads (R.setting program)} {op : ObjectOp} {a : Tree}
    (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (object : objectOf (R.params program) (R.source program) value = some (op, [a])) :
    Continues R program env m prior s f strand ∧
      Fills R program env m s f strand i es.length ((R.stateParams program).exprTy fn f.point.pos e) ∧
      ∀ t evs ctl, execRow strand.reach (Code.rowAt (R.code program) f.point f.act) m.store [] = .ok t evs ctl →
        ∀ z ∈ gone, Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct z) := by
  obtain ⟨⟨ak, rfl⟩, inside, original, typed, name, held⟩ := object_types here premises.accepts premises.reads premises.laws
    stageAt item form object
  obtain ⟨call, instance_⟩ := object_only object f.point.fn
  have undeclared := object_undeclared object (R.stateParams program) fn.name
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
  have steps : Code.rowAt (R.code program) f.point f.act =
      withAtom (R.params program) (R.source program) f.readAct rd.names fuel (.node "atom" ak)
        fun h => op.apply h (listSlot f.readAct i) { f.point with phase := afterListed es.length i } := by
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
  have made : ∃ acts y ty,
      atomActs rd (stageName f.point "argument") fuel (.node "atom" ak) = some (acts, y) ∧
      rd.exprTy value = some ty ∧
      edge.acts = (acts ++ [.own (stageName f.point "object") ty]) ++ ([] : List String).map .leave ∧
      edge.dst = { f.point with phase := afterListed es.length i } ∧ edge.call = none ∧ edge.exit = none := by
    unfold listEdges at mem
    dsimp only [base] at mem
    cases form with
    | direct none_ =>
      simp only [item, listedItem, none_, undeclared, object] at mem
      split at mem
      · next gives ty =>
        rw [edgeAt] at mem
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst edge
        exact ⟨_, _, _, gives, ty, (List.append_nil _).symm, rfl, rfl, rfl⟩
      · cases mem
    | held move moves later =>
      simp only [item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, undeclared, object] at mem
      split at mem
      · next gives ty =>
        rw [edgeAt] at mem
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst edge
        exact ⟨_, _, _, gives, ty, (List.append_nil _).symm, rfl, rfl, rfl⟩
      · cases mem
  obtain ⟨acts, y, ty, gives, typeEq, eq, dst, noCall, noExit⟩ := made
  rw [← original, typeEq]
  obtain ⟨ck, call, args⟩ := object_call object
  have arg : Tree.node "atom" ak ∈ operandsOf value := by
    rw [operandsOf, call]
    change Tree.node "atom" ak ∈ argumentsOf ck
    rw [← args]
    exact List.mem_cons_self
  have origin := ((form.source here premises.reads stageAt item).argument arg).origin atReads.reads
  have result := object_takes (gone := []) premises free reach within others here atReads stageAt item name inside origin gives steps
    (typed ty typeEq) (by intro z mem; cases mem) (by intro _ _ _ _ z mem; cases mem) member eq dst noCall noExit closed
  refine ⟨result.1, result.2, ?_⟩
  · intro t events ctl ran z mem
    obtain ⟨x, _, found, moves⟩ := held z mem
    rw [steps, moves] at ran
    have quiet := spends_move here.reach_plain found (quiet_object op (listSlot f.readAct i)
      { f.point with phase := afterListed es.length i }) (prm := R.params program) (src := R.source program)
      (act := f.readAct) (fuel := fuel)
    obtain ⟨pre, v, more, rfl, silent⟩ := quiet _ _ _ _ _ ran
    exact unselected_emit (ExitHistory.recording (premises.runsAt free reach).owned.1) rfl rfl rfl rfl silent

/-- Delivery to the original item's slot, before any subsequent row. -/
theorem object_filled {rd : ActReads (R.setting program)} {op : ObjectOp} {a : Tree}
    (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (so : DescribedSoFar (R := R) program env start received m prior)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (object : objectOf (R.params program) (R.source program) value = some (op, [a])) :
    Fills R program env m s f strand i es.length ((R.stateParams program).exprTy fn f.point.pos e) := by
  intro t events ctl ran m1 st1 step found
  have reach := newest_reached so.execution
  have jumps : PlainJump R program m f strand :=
    fun _ _ _ jump => here.ordinary_step premises free reach
      ((stepBy_started (R.started program start received) env m s).trans step) jump
  exact (object_row premises free reach (Arrivals.stores_within (premises.lands free so.execution) so.execution)
    others here expressions writes jumps stageAt item form object).2.1 t events ctl ran m1 st1 step found

end Kernel.FormsProof.ListStage
