module

public import Whitefoot.DescribeProof.RootTypes.Rows
public import Whitefoot.DescribeProof.Forms.PartMoves
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# Reading the value row of a result list (part L8, #2122)

A stage reads either the expression itself or its rewrite over held
operands. In the latter case the same rewrite determines the operand
types, the machine scope and the bindings that leave on the edge.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {σ : StateSetting} {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 e value stmt : Tree} {es : List Tree} {i : Nat}
  {second : Bool} {rd : ActReads σ} {written : Tree → Tree} {gone : List String}

/-- Use the same separation of position, phase and tag as `listEdges`. -/
def stageName (pt : SourcePt) (tag : String) := s!"{pt.pos}.{pt.phase} {tag}"

/-- The two ways a stage reaches its value. A stage holding operands
on its first row is handled by `stage_first`. -/
inductive ValueRow (base : ActReads σ) (pos : SPos) (s e : Tree) (i : Nat) (second : Bool) :
    Tree → ActReads σ → (Tree → Tree) → Tree → List String → Prop where
  | direct (none_ : partMove? base.names (.node "return_stmt" [e]) = none) :
      ValueRow base pos s e i second s base id e []
  | held (move : PartMove) (moves : partMove? base.names (.node "return_stmt" [e]) = some move)
      (later : second = true) :
      ValueRow base pos s e i second move.stmt
        { base with names := (listedItem base.names i e).names pos move ++ base.names, exprTy := fun t => base.exprTy (move.written t) }
        move.written ((rowExprs move.stmt).headD e) (((listedItem base.names i e).names pos move).map (·.2))

theorem ValueRow.reads
    (form : ValueRow (actReads prm sp src fn pt) pt.pos s0.stmt e i second stmt rd written value gone)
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
    have index : saveIndex prm src fn pt.pos (SPt.of pt).phase = some i := by
      rw [SPt.of_plain caller]
      exact RootTypes.save_index stands stageAt
    rw [index]
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    apply List.mem_map.2
    exact ⟨move, by rw [SPt.of_plain caller, held]; exact List.mem_cons_self, rfl⟩

/-- A call returns to the next stage. Held names leave when it returns,
after the argument acts. The declaration fixes the result type. -/
theorem ValueRow.call_edge {pi : PosInfo} {dc : DeclaredCall σ} {fuel : Nat} {edge : SymEdge σ}
    (form : ValueRow (actReads prm sp src fn pt) pt.pos s0.stmt e i second stmt rd written value gone)
    (stands : stmtAt fn.body pt.pos = some s0) (caller : pt.caller = none)
    (info : posInfo fn pt.pos = some pi) (is : pi.stmt.prod = "return_stmt") (grown : Grown pi.stmt)
    (stage : listStage? prm src pt.fn s0.stmt pt.phase = some (es, i, second)) (item : es[i]? = some e)
    (decl : declaredCall? prm sp src fn.name value = some dc)
    (mem : edge ∈ listEdges prm sp src fn pt (actReads prm sp src fn pt) fuel es i second) :
    ∃ acts ci, callInfoOf rd fuel dc (stageName pt) (stageName pt "result") (stageName pt "call") =
        some (acts, ci) ∧ ci.result = stageName pt "result" ∧ ci.resultTy = dc.decl.resultTy ∧
      edge.acts = acts ∧ edge.dst = { pt with phase := afterListed es.length i } ∧
      edge.call = some { info := ci, after := gone.map .leave, applies := dc.applies } ∧ edge.exit = none := by
  have atEdge (acts : List (Act σ)) := stage_edge_with (acts := acts) (ph := afterListed es.length i)
    caller stands info is grown (stage_phase stage).2 (by unfold afterListed leavePhase; split <;> omega)
  unfold listEdges at mem
  cases form with
  | direct none_ =>
    simp only [item, listedItem, none_, decl] at mem
    split at mem
    · next made =>
      rw [atEdge] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨_, _, made, (RootTypes.info_result made).1, (RootTypes.info_result made).2, rfl, rfl, rfl, rfl⟩
    · cases mem
  | held move moves later =>
    simp only [item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, decl] at mem
    split at mem
    · next made =>
      rw [atEdge] at mem
      obtain rfl := List.mem_singleton.1 mem
      refine ⟨_, _, made, (RootTypes.info_result made).1, (RootTypes.info_result made).2, rfl, rfl, ?_, rfl⟩
      rw [List.map_map]
      rfl
    · cases mem

end Kernel.FormsProof.ListStage
