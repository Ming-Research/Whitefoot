import Whitefoot.DescribeProof.InPlaceCondition

/-!
# Propagation after holding operands

The local success edge binds the payload. Its outcome temporary leaves
before the scope names and the operands held for the second row.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial : State (R.setting src)} {inputs domain args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {move : PartMove} {ed e : SymEdge (R.setting src)}
  {c actual : SymCall (R.setting src)} {before : List (Act (R.setting src))}

theorem second_success_receives {x : String} {expr : Tree} {scope : List (String × String)} {fuel : Nat}
    {callee : String} {ts : List String} {u : Store} {own : List RowEvent} {r value : Owned}
    (op : CalledInPlace R src made s g callee ts u own r)
    (spent : SecondSpent made s g move own)
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, scope, fuel))
    (item : (rowExprs move.stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel expr
        (settling (R.params src) (R.source src) fn (opening g.point) g.readAct move.stmt x
          (followingWith fn.body g.point.pos)))
    (steps : c.after = succeeding g.point.pos 0 x c.info.result)
    (read : OutcomeRead (R.setting src) (R.params src) (R.source src) c.info.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params src).outcome (R.source src) r = .ok (true, value))
    (plain : made.Plain)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body g.point.pos) before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    : Receives R src m prior s f made earlier g e actual initial a args := by
  refine second_receives h free known ex ready arrives row here kept writes mem lift live call at_ empty ?_
  intro ev result targs called b S vs origin entry typed held _
  obtain ⟨_, _, _, same⟩ := called.same op
  subst result
  have off := spent.after_operation here.at_ row.row here.fn_ statement item shape op
    (quiet_settling _ _ _ _ _ _ _ _ _)
  obtain ⟨info, taken, arg⟩ := second_arguments_before_leaves
    (first := successPrefix g.point.pos 0 x c.info.result) (extra := [outcomeName g.point.pos])
    mem lift call at_ (steps.trans (succeeding_split _ _ _ _)) (success_within _ _ _)
  have outcome : OutcomeRead (R.setting src) (R.params src) (R.source src) actual.info.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r := by rw [info]; exact read
  rw [← info] at arg
  refine ⟨off, successPrefix g.point.pos 0 x actual.info.result, [outcomeName g.point.pos],
    success_within _ _ _, success_closed _ _ _, ?_⟩
  rw [steps, ← info]
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_
    statement item shape called
  have ran := row.row
  rw [exec] at ran
  have notResume : ((opening g.point).phase == 1) = false := rfl
  simp only [settling, propagateCont, decoded, notResume, Bool.false_eq_true, ↓reduceIte] at ran stood
  exact (operation_success (ph := 0) (x := x) h known plain here kept writes outcome decoded arg
    (WaysKept.call_operands h.reads at_.into).operands typed held origin stood).1 _ _ _ ran

end Kernel.DescribeProof.InPlaceCalls
