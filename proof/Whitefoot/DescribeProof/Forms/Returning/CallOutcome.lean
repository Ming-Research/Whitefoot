module

public import Whitefoot.DescribeProof.Forms.Returning.CallReturn
public import Whitefoot.DescribeProof.Forms.Returning.OutcomeNames
public import Whitefoot.DescribeProof.Forms.Returning.OutcomeType
public import Whitefoot.DescribeProof.Forms.Returning.Propagating
public import Whitefoot.DescribeProof.Forms.Returning.TypedOperation

/-!
# Propagating an operation in the calling row (#2124)

The result has the declared type before the row branches. The source
reading therefore decodes it, including when the row held operands first.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

private theorem settled_quiet {r : StrandReach} {u : Store} {own : List RowEvent} {v : Owned}
    {ty : (R.setting src).Ty} {result : Option (R.setting src).Ty}
    (read : OutcomeRead (R.setting src) (R.params src) (R.source src) ty result v)
    (pos : SPos) (act : ActId) (stmt : Tree) (x : String) (next : Option Arrival) :
    ReturnSuffix.Quiet r (settling (R.params src) (R.source src) fn ⟨fn.name, pos, 0, none⟩ act stmt x next
      (.owned v)) u own := by
  obtain ⟨vs, tag, parts, _, _, cases_⟩ := read
  rcases cases_ with ⟨_, _, _, _, _, ok⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, failed⟩
  · simp only [settling, propagateCont, ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact ReturnSuffix.written (fun _ _ => ReturnSuffix.leaving _ _ _ _ _ _ _ _) _ _
  · simp only [settling, propagateCont, failed]
    exact ReturnSuffix.returning _ _ _ _ _ _ _

theorem Here.propagation_stops (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (now : R.Described src env start (m :: prior))
    (away : f.point.phase ≠ 5) {e : Tree}
    (passed : propagated? (RootTypes.rowStmt fn f.point.pos s0) = some e)
    (passes : PassesCall (R.symbolic src) (SPt.of f.point))
    (why : String) (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  refine CallTaken.call_stops_with argumentBorrowsPresent H now h.ready h.at_ passes away
    h.state h.walked.stands ?_ ran owner
  intro g tree rd fuel written before info y dc ck nm result site at_ alone listed call declared kids resolved applies read
  obtain rfl := Option.some.inj (h.fn_.symm.trans at_.found)
  obtain ⟨pi, stmt, scope, stmtRead, row⟩ := CallTaken.row_stmt H h.ready h.at_ at_ alone
    (at_.unguarded_call call (by rw [← at_.name]; exact declared) (by simp [DeclaredCall.endsRow, applies]))
  subst tree
  have statement := h.call_tree at_
    (at_.unguarded_call call (by rw [← at_.name]; exact declared) (by simp [DeclaredCall.endsRow, applies]))
  have prop := passed
  rw [statement] at prop
  obtain ⟨k, x, o, rhs, shape, right, expr, form, noValue, _, exprs, _⟩ :=
    propagation_shape H.base.reads h.mem h.stands statement prop
  have kind : pi.stmt.prod = "let_stmt" := by rw [shape]; rfl
  have parts : pi.stmt.kids = [.leaf k, .leaf x, .leaf o, rhs] := by rw [shape]; rfl
  have ordinary : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "ordinary_let_rhs") = none := by
    obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
    rw [eq]
    rfl
  have found : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "propagate_let_rhs") = some rhs := by
    obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
    rw [eq]
    rfl
  have same := EntryCalls.rowCall_same at_.one (.passed kind noValue (by rw [parts]; exact found) expr) call
  subst y
  have outcome := h.called_outcome H.base.accepts H.base.reads H.base.laws (by rw [statement]; exact kind) passed
    (dc := dc) (by rw [← h.named]; exact declared)
  rw [propagating_row kind form noValue parts ordinary found expr (by simp [callOf, kids, resolved])
    (by simp [objectOf, kids, resolved]) (by simp [instanceOf?, kids, resolved]), scope] at row
  refine CallTaken.typed_operation_stops argumentBorrowsPresent H now h.ready h.at_ h.mem h.fn_ at_.listed h.state
    h.walked.stands listed stmtRead (by rw [exprs]; rfl) (at_.inside e ck call kids)
    (at_.rowOrigin e ck call kids) declared (by simp [DeclaredCall.endsRow, applies]) kids resolved read
    (CallTaken.at_phase at_ (.call call (.operation kids resolved declared applies))) row h.wellFormed
    (h.formed _ (EntryRows.listed_transfer H.base.reads listed h.state)) ?_ ran owner
  exact fun v _ _ typed => settled_quiet (fn := fn) (outcome v typed) _ _ _ _ _

end Kernel.FormsProof
