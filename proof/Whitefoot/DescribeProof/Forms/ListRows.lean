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

end Kernel.FormsProof.ListStage
