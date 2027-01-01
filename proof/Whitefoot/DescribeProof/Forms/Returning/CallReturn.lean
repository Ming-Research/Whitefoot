module

public import Whitefoot.DescribeProof.RootTypes.Rowed
public import Whitefoot.DescribeProof.Forms.Returning.Group
public import Whitefoot.DescribeProof.Forms.Returning.Single
public import Whitefoot.DescribeProof.Forms.Returning.Suffix

/-!
# A call in a single return expression (#2124)

The statement reading used for the argument walk chooses the same rewritten
tree as the return edge. An operation executed here has only the return
control and the result writes left after its operands and computation.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.call_tree (h : Here R src m prior s f strand fn s0 st0 inputs)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (at_ : CallPoints.At R src f.point fn tree rd fuel written) (other : f.point.phase ≠ guardCallPhase) :
    RootTypes.rowStmt fn f.point.pos s0 = tree := by
  obtain ⟨pi, pos, stage⟩ := at_.unlisted
  obtain ⟨pi', pos', stmt, scope, _⟩ := position_info h.stands
  obtain rfl := Option.some.inj (pos.symm.trans pos')
  obtain ⟨q, _, _, read, _⟩ := at_.row other
  rw [statementRead_plain pos fun two => absurd two other] at read
  simp only [Option.bind_eq_bind, Option.bind_some, stage, Option.pure_def] at read
  rw [stmt, scope] at read
  cases move : partMove? (scopeAt fn f.point.pos) s0.stmt with
  | none =>
    rw [RootTypes.rowStmt_none move]
    simp only [move] at read
    exact congrArg Prod.fst (Option.some.inj read)
  | some pm =>
    rw [RootTypes.rowStmt_some move]
    simp only [move] at read
    exact congrArg Prod.fst (Option.some.inj read)

theorem Here.return_call_stops (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (now : R.Described src env start (m :: prior))
    (away : f.point.phase ≠ 5) {e : Tree}
    (kind : (RootTypes.rowStmt fn f.point.pos s0).prod = "return_stmt")
    (one : (RootTypes.rowStmt fn f.point.pos s0).kids.filter (·.prod == "expr") = [e])
    (passes : PassesCall (R.symbolic src) (SPt.of f.point))
    (why : String) (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  refine CallTaken.call_stops_with argumentBorrowsPresent H now h.ready h.at_ passes away
    h.state h.walked.stands ?_ ran owner
  intro g tree rd fuel written before info y dc ck nm result site at_ alone listed call declared kids resolved applies read
  obtain rfl := Option.some.inj (h.fn_.symm.trans at_.found)
  rw [h.call_tree at_ (at_.unguarded_call call (by rw [← at_.name]; exact declared) (by simp [DeclaredCall.endsRow, applies]))] at kind one
  have same := EntryCalls.rowCall_same at_.one (.returned kind one) call
  subst y
  obtain ⟨pi, stmt, scope, stmtRead, row⟩ := CallTaken.row_stmt H h.ready h.at_ at_ alone
    (at_.unguarded_call call (by rw [← at_.name]; exact declared) (by simp [DeclaredCall.endsRow, applies]))
  subst tree
  have tail : tailArgs (R.params src) (R.source src) fn e = none := by simp [tailArgs, kids, resolved]
  rw [one_row kind one tail (by simp [callOf, kids, resolved]) (by simp [objectOf, kids, resolved])
    (by simp [instanceOf?, kids, resolved]), scope] at row
  refine CallTaken.operation_stops argumentBorrowsPresent H now h.ready h.at_ h.mem h.fn_ at_.listed h.state
    h.walked.stands listed stmtRead (by simp [rowExprs, kind, one]) (at_.inside e ck call kids)
    (at_.rowOrigin e ck call kids) declared (by simp [DeclaredCall.endsRow, applies]) kids resolved read
    (CallTaken.at_phase at_ (.call call (.operation kids resolved declared applies))) row ?_ ran owner
  intro r u own _ stop
  exact ((ReturnSuffix.returning (r := strand.reach) (u := u) (acc := own) (R.params src) (R.source src) fn
    ⟨fn.name, f.point.pos, 0, none⟩ f.readAct pi.stmt [.owned r]).2 why stop owner).elim

end Kernel.FormsProof
