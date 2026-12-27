import Whitefoot.DescribeProof.Forms.ListArguments
import Whitefoot.DescribeProof.Forms.PartMoves
import Whitefoot.DescribeProof.Forms.Opening

/-!
# Reading the value row of a result list (part L8, #2122)

A stage reads either the expression itself or its rewrite over held
operands. In the latter case the same rewrite determines the operand
types, the machine scope and the bindings that leave on the edge.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {σ : StateSetting} {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 e value stmt : Tree} {es : List Tree} {i : Nat}
  {second : Bool} {rd : ActReads σ} {written : Tree → Tree} {gone : List String}

/-- Use the same separation of position, phase and tag as `listEdges`. -/
def stageName (pt : SourcePt) (tag : String) := s!"{pt.pos}.{pt.phase} {tag}"

/-- The two ways a stage reaches its value. A stage holding operands
on its first row is handled by `stage_first`. -/
inductive ValueRow (base : ActReads σ) (pos : SPos) (s e : Tree) (second : Bool) :
    Tree → ActReads σ → (Tree → Tree) → Tree → List String → Prop where
  | direct (none_ : partMove? base.names (.node "return_stmt" [e]) = none) :
      ValueRow base pos s e second s base id e []
  | held (move : PartMove) (moves : partMove? base.names (.node "return_stmt" [e]) = some move)
      (later : second = true) :
      ValueRow base pos s e second move.stmt
        { base with names := move.names pos ++ base.names, exprTy := fun t => base.exprTy (move.written t) }
        move.written ((rowExprs move.stmt).headD e) ((move.names pos).map (·.2))

theorem ValueRow.reads
    (form : ValueRow (actReads prm sp src fn pt) pt.pos s0.stmt e second stmt rd written value gone)
    (stands : stmtAt fn.body pt.pos = some s0) (named : pt.fn = fn.name) (caller : pt.caller = none)
    (stageAt : listStage? prm src pt.fn s0.stmt pt.phase = some (es, i, second)) (item : es[i]? = some e) :
    (stmt, rd, s0.stmt.tokens.length * 4 + 8, pt.pos, written) ∈ rowReads prm sp src fn pt := by
  cases form with
  | direct => exact base_reads stands
  | held move moves later =>
    have moves' : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = some move := moves
    rw [named] at stageAt
    have held := RootTypes.stage_held stands stageAt
    rw [item, Option.bind_some, moves'] at held
    unfold rowReads
    rw [stands]
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    apply List.mem_map.2
    exact ⟨move, by rw [SPt.of_plain caller, held]; exact List.mem_cons_self, rfl⟩

variable {R : Reader} {program : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop}

/-- Recover the argument acts and the type of the handle from the
nonempty edge list. The machine and the edge use the same next phase. -/
theorem object_row {rd : ActReads (R.setting program)} {op : ObjectOp} {ak : List Tree}
    (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e second stmt rd written value gone)
    (call : callOf (R.params program) (R.source program) value = none)
    (instance_ : instanceOf? (R.params program) (R.source program) f.point.fn none value = none)
    (object : objectOf (R.params program) (R.source program) value = some (op, [.node "atom" ak]))
    (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn)
    (name : (listedValues (R.params program) (R.source program) f.point.pos (scopeAt fn f.point.pos) es)[i]? =
      some (stageName f.point "object"))
    (typed : ∀ ty, rd.exprTy value = some ty → ∀ obj, typedHeld (R.setting program) (.owned (.handle obj)) ty = true)
    (left : ∀ z ∈ gone, (R.reading program m prior s f).place z = some (.binding f.readAct z) ∧ st0.formal? z = none)
    (spent : ∀ t evs ctl, execRow strand.reach (Code.rowAt (R.code program) f.point f.act) m.store [] = .ok t evs ctl →
      ∀ z ∈ gone, Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct z)) :
    Continues R program env m prior s f strand := by
  obtain ⟨is, from_⟩ := stage_phase stageAt
  have phase := from_
  unfold leavePhase at phase
  rcases here.row (by unfold runLeavePhase; omega) jumps with row | blocked
  rotate_left
  · exact blocked _ _
  obtain ⟨pi, info, stmtEq, scope, fuels, _⟩ := position_info here.stands
  have atReads := here.atReads premises expressions writes (form.reads here.stands here.named here.caller stageAt item)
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
      simp only [item, none_, call, instance_, object, fuels, fuel, here.caller]
    | held move moves later =>
      simp only [item, moves, later, ↓reduceIte, call, instance_, object, fuels, fuel, here.caller]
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
      edge.acts = (acts ++ [.own (stageName f.point "object") ty]) ++ gone.map .leave ∧
      edge.dst = { f.point with phase := afterListed es.length i } ∧ edge.call = none ∧ edge.exit = none := by
    unfold listEdges at mem
    dsimp only [base] at mem
    cases form with
    | direct none_ =>
      simp only [item, none_, object] at mem
      split at mem
      · next gives ty =>
        rw [edgeAt] at mem
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst edge
        exact ⟨_, _, _, gives, ty, rfl, rfl, rfl, rfl⟩
      · cases mem
    | held move moves later =>
      simp only [item, moves, later, ↓reduceIte, object] at mem
      split at mem
      · next gives ty =>
        rw [edgeAt] at mem
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst edge
        refine ⟨_, _, _, gives, ty, ?_, rfl, rfl, rfl⟩
        rw [List.map_map]
        rfl
      · cases mem
  obtain ⟨acts, y, ty, gives, typeEq, eq, dst, noCall, noExit⟩ := made
  exact object_takes premises free reach others here atReads stageAt item name inside gives steps
    (typed ty typeEq) left spent member eq dst noCall noExit closed

end Kernel.FormsProof.ListStage
